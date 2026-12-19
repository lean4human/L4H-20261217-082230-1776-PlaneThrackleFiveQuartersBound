import Target
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace ThrackleGeneralPosition

abbrev Point := ℝ × ℝ

def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

def rotate (u : Point) : Point := (-u.2, u.1)

def concurrentDet (a b c u v w : Point) : ℝ :=
  cross u v * cross w (b - c) +
    cross v w * cross u (b - a)

private theorem cross_rotate_pos (u : Point) (nonzero : u ≠ 0) : 0 < cross u (rotate u) := by
  change 0 < u.1 * u.1 - u.2 * (-u.2)
  by_contra! h
  have hx : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  have hy : u.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  exact nonzero (Prod.ext hx hy)

private theorem rotate_ne_zero (u : Point) (nonzero : u ≠ 0) : rotate u ≠ 0 := by
  intro h
  have p := cross_rotate_pos u nonzero
  rw [h] at p
  simp [cross] at p

private theorem cross_self (u : Point) : cross u u = 0 := by
  simp [cross, mul_comm]

private theorem cross_rotate_left (u : Point) : cross (rotate u) u = -cross u (rotate u) := by
  simp [cross]
  ring

private theorem determinant_cycle (a b c u v w : Point) :
    concurrentDet a b c u v w = concurrentDet b c a v w u := by
  simp [concurrentDet, cross, Prod.fst_sub, Prod.snd_sub]
  ring

/-- For two distinct final anchors, directions can make the first and
second lines nonparallel and the third line avoid their meeting. -/
theorem exists_nonzero_concurrentDet_of_second_ne_third (a b c : Point) (distinct : b ≠ c) :
    ∃ u v w : Point, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ concurrentDet a b c u v w ≠ 0 := by
  let u : Point := if b = a then (1, 0) else b - a
  let v := rotate u
  let w := rotate (b - c)
  have hu : u ≠ 0 := by
    by_cases equal : b = a
    · simp [u, equal, Prod.ext_iff]
    · simpa [u, equal] using sub_ne_zero.mpr equal
  have passes : cross u (b - a) = 0 := by
    by_cases equal : b = a
    · simp [u, equal, cross]
    · simpa [u, equal] using cross_self (b - a)
  have bcNonzero : b - c ≠ 0 := sub_ne_zero.mpr distinct
  refine ⟨u, v, w, hu, rotate_ne_zero u hu, rotate_ne_zero (b - c) bcNonzero, ?_⟩
  rw [concurrentDet, passes, mul_zero, add_zero]
  have left : cross u v ≠ 0 := (cross_rotate_pos u hu).ne'
  have right : cross w (b - c) ≠ 0 := by
    change cross (rotate (b - c)) (b - c) ≠ 0
    rw [cross_rotate_left]
    exact neg_ne_zero.mpr (cross_rotate_pos (b - c) bcNonzero).ne'
  exact mul_ne_zero left right

/-- Three anchors admit nonzero directions with a nonvanishing concurrency
determinant whenever the anchors are not all the same. -/
theorem exists_nonzero_concurrentDet_of_distinct_anchors (a b c : Point)
    (distinct : ¬ (a = b ∧ b = c)) :
    ∃ u v w : Point, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ concurrentDet a b c u v w ≠ 0 := by
  by_cases h : b = c
  · have ca : c ≠ a := by
      intro equal
      exact distinct ⟨equal.symm.trans h.symm, h⟩
    obtain ⟨v, w, u, hv, hw, hu, different⟩ :=
      exists_nonzero_concurrentDet_of_second_ne_third b c a ca
    exact ⟨u, v, w, hu, hv, hw, (determinant_cycle a b c u v w).symm ▸ different⟩
  · exact exists_nonzero_concurrentDet_of_second_ne_third a b c h

/-- When all anchors coincide, every choice of directions has zero
concurrency determinant. -/
theorem concurrentDet_same_anchor (a u v w : Point) :
    concurrentDet a a a u v w = 0 := by
  simp [concurrentDet, cross]


theorem concurrentDet_eq_matrix_det (a b c u v w : Point) :
    concurrentDet a b c u v w =
      Matrix.det !![-u.2, u.1, cross u (b - a);
                   -v.2, v.1, 0;
                   -w.2, w.1, cross w (b - c)] := by
  simp [Matrix.det_fin_three, concurrentDet, cross]
  ring

/-- A common point of the three supporting lines forces the determinant to vanish. -/
theorem concurrentDet_eq_zero_of_common_point (a b c u v w z : Point)
    (hu : cross u (z - a) = 0) (hv : cross v (z - b) = 0)
    (hw : cross w (z - c) = 0) : concurrentDet a b c u v w = 0 := by
  have identity :
      concurrentDet a b c u v w =
        cross v w * cross u (z - a) - cross u w * cross v (z - b) +
          cross u v * cross w (z - c) := by
    simp [concurrentDet, cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [identity, hu, hv, hw]
  ring

end ThrackleGeneralPosition

#print axioms ThrackleGeneralPosition.exists_nonzero_concurrentDet_of_distinct_anchors
#print axioms ThrackleGeneralPosition.concurrentDet_same_anchor
#print axioms ThrackleGeneralPosition.concurrentDet_eq_zero_of_common_point
