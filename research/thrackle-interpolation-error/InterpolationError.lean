import Target
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

open Set
open scoped NNReal

namespace ThrackleInterpolation

theorem lipschitzOnWith_Icc_glue {E : Type*} [PseudoMetricSpace E]
    {F : ℝ → E} {a b c : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (left : LipschitzOnWith K F (Icc a b)) (right : LipschitzOnWith K F (Icc b c)) :
    LipschitzOnWith K F (Icc a c) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at left right ⊢
  have ordered (x y : ℝ) (hx : x ∈ Icc a c) (hy : y ∈ Icc a c) (hxy : x ≤ y) :
      dist (F x) (F y) ≤ K * dist x y := by
    by_cases hleft : y ≤ b
    · exact left x ⟨hx.1, hxy.trans hleft⟩ y ⟨hy.1, hleft⟩
    by_cases hright : b ≤ x
    · exact right x ⟨hright, hx.2⟩ y ⟨hright.trans hxy, hy.2⟩
    have xle : x ≤ b := le_of_not_ge hright
    have yle : b ≤ y := le_of_not_ge hleft
    calc
      dist (F x) (F y) ≤ dist (F x) (F b) + dist (F b) (F y) := dist_triangle _ _ _
      _ ≤ K * dist x b + K * dist b y :=
        add_le_add (left x ⟨hx.1, xle⟩ b ⟨hab, le_rfl⟩)
          (right b ⟨le_rfl, hbc⟩ y ⟨yle, hy.2⟩)
      _ = K * dist x y := by
        rw [← mul_add, Real.dist_eq, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr xle), abs_of_nonpos (sub_nonpos.mpr yle),
          abs_of_nonpos (sub_nonpos.mpr hxy)]
        ring
  intro x hx y hy
  rcases le_total x y with h | h
  · exact ordered x y hx hy h
  · simpa only [dist_comm] using ordered y x hy hx h

theorem lipschitzOnWith_of_mesh {E : Type*} [PseudoMetricSpace E]
    {F : ℝ → E} {K : ℝ≥0} (t : ℕ → ℝ) (monotone : Monotone t)
    (n : ℕ) (cell : ∀ i < n, LipschitzOnWith K F (Icc (t i) (t (i + 1)))) :
    LipschitzOnWith K F (Icc (t 0) (t n)) := by
  induction n with
  | zero =>
    rw [Icc_self, lipschitzOnWith_iff_dist_le_mul]
    simp
  | succ n ih =>
    exact lipschitzOnWith_Icc_glue (monotone (Nat.zero_le n)) (monotone (Nat.le_succ n))
      (ih (fun i hi => cell i (Nat.lt_succ_of_lt hi))) (cell n (Nat.lt_succ_self n))

/-- Chord interpolation of a Lipschitz function preserves its Lipschitz bound on the cell. -/
theorem lipschitzOnWith_chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    (hf : LipschitzOnWith K f (Icc a b)) :
    LipschitzOnWith K (fun x => f a + ((x-a)/(b-a)) • (f b - f a)) (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf ⊢
  have width : 0 < b - a := sub_pos.mpr hab
  have endpointHint := hf b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩
  rw [dist_eq_norm, Real.dist_eq, abs_of_pos width] at endpointHint
  intro x _ y _
  have difference :
      (f a + ((x-a)/(b-a)) • (f b - f a)) - (f a + ((y-a)/(b-a)) • (f b - f a)) =
        ((x-y)/(b-a)) • (f b - f a) := by
    calc
      _ = ((x-a)/(b-a)) • (f b - f a) - ((y-a)/(b-a)) • (f b - f a) := by abel
      _ = _ := by
        rw [← sub_smul, show (x-a)/(b-a) - (y-a)/(b-a) = (x-y)/(b-a) by ring]
  rw [dist_eq_norm, difference, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos width,
    Real.dist_eq]
  calc
    _ ≤ (|x - y| / (b - a)) * (K * (b - a)) :=
      mul_le_mul_of_nonneg_left endpointHint (div_nonneg (abs_nonneg _) width.le)
    _ = K * |x - y| := by field_simp

theorem lipschitzOnWith_chord_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {K : ℝ≥0} (v : E) (hab : a < b)
    (hf : LipschitzOnWith K (fun x => f x - x • v) (Icc a b)) :
    LipschitzOnWith K
      (fun x => f a + ((x-a)/(b-a)) • (f b - f a) - x • v) (Icc a b) := by
  have eq (x : ℝ) :
      f a - a • v + ((x-a)/(b-a)) • ((f b - b • v) - (f a - a • v)) =
        f a + ((x-a)/(b-a)) • (f b - f a) - x • v := by
    have scale : ((x-a)/(b-a)) * (b-a) = x-a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    rw [show (f b - b • v) - (f a - a • v) = (f b - f a) - (b-a) • v by
        rw [sub_smul]
        abel,
      smul_sub, smul_smul, scale, sub_smul]
    abel
  have h := lipschitzOnWith_chord hab hf
  convert h using 1
  exact funext (fun x => (eq x).symm)

theorem lipschitzOnWith_chord_displacement {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {K : ℝ≥0} (v : E) (hab : a < b)
    (hf : LipschitzOnWith K (fun x => f x - x • v) (Icc a b)) :
    LipschitzOnWith (K + K)
      (fun x => f a + ((x-a)/(b-a)) • (f b - f a) - f x) (Icc a b) := by
  have first := lipschitzOnWith_chord_error v hab hf
  rw [lipschitzOnWith_iff_dist_le_mul] at first hf ⊢
  intro x hx y hy
  specialize first x hx y hy
  specialize hf x hx y hy
  simp only [dist_eq_norm] at first hf ⊢
  have eq :
      f a + ((x-a)/(b-a)) • (f b - f a) - f x -
          (f a + ((y-a)/(b-a)) • (f b - f a) - f y) =
      (f a + ((x-a)/(b-a)) • (f b - f a) - x • v -
          (f a + ((y-a)/(b-a)) • (f b - f a) - y • v)) -
      ((f x - x • v) - (f y - y • v)) := by abel
  rw [eq, NNReal.coe_add, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add first hf)

theorem interpolation_displacement_small_on_fine_mesh {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (smooth : ∀ x, DifferentiableAt ℝ f x)
    (derivativeContinuous : Continuous (deriv f)) {K : ℝ≥0} (positive : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (t : ℕ → ℝ) (n : ℕ), Monotone t → t 0 = 0 → t n = 1 →
      (∀ i < n, t i < t (i+1) ∧ t (i+1) - t i < δ) →
      ∀ g : ℝ → E,
        (∀ i < n, ∀ x ∈ Icc (t i) (t (i+1)),
          g x = f (t i) + ((x-t i)/(t (i+1)-t i)) • (f (t (i+1)) - f (t i))) →
        LipschitzOnWith (K + K) (fun x => g x - f x) (Icc 0 1) := by
  have uniform : UniformContinuousOn (deriv f) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous derivativeContinuous.continuousOn
  obtain ⟨δ, posδ, oscillation⟩ := Metric.uniformContinuousOn_iff.mp uniform K
    (NNReal.coe_pos.mpr positive)
  refine ⟨δ, posδ, ?_⟩
  intro t n monotone first last fine g interpolate
  have allCells : ∀ i < n, LipschitzOnWith (K + K) (fun x => g x - f x)
      (Icc (t i) (t (i + 1))) := by
    intro i hi
    have tp : t i ∈ Icc (0 : ℝ) 1 := by
      rw [← first, ← last]
      exact ⟨monotone (Nat.zero_le _), monotone hi.le⟩
    have lips : LipschitzOnWith K (fun x => f x - x • deriv f (t i))
        (Icc (t i) (t (i + 1))) := by
      apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun x => deriv f x - deriv f (t i))
      · intro x _
        have line : HasDerivAt (fun y : ℝ => y • deriv f (t i)) (deriv f (t i)) x := by
          simpa only [id_eq, one_smul] using (hasDerivAt_id x).smul_const (deriv f (t i))
        exact ((smooth x).hasDerivAt.sub line).hasDerivWithinAt
      · intro x hx
        apply NNReal.coe_le_coe.mp
        change ‖deriv f x - deriv f (t i)‖ ≤ (K : ℝ)
        rw [← dist_eq_norm]
        have hx' : x ∈ Icc (0 : ℝ) 1 :=
          ⟨tp.1.trans hx.1, hx.2.trans ((monotone hi).trans_eq last)⟩
        apply (oscillation x hx' (t i) tp ?_).le
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub_right hx.2 _).trans_lt (fine i hi).2
    have chord := lipschitzOnWith_chord_displacement (deriv f (t i)) (fine i hi).1 lips
    rw [lipschitzOnWith_iff_dist_le_mul] at chord ⊢
    intro x hx y hy
    simpa only [interpolate i hi x hx, interpolate i hi y hy] using chord x hx y hy
  simpa only [first, last] using lipschitzOnWith_of_mesh t monotone n allCells


theorem exists_chord_interpolant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℕ → ℝ) (n : ℕ) (positive : 0 < n) (monotone : Monotone t)
    (strict : ∀ i < n, t i < t (i+1)) :
    ∃ g : ℝ → E, ∀ i < n, ∀ x ∈ Icc (t i) (t (i+1)),
      g x = f (t i) + ((x-t i)/(t (i+1)-t i)) • (f (t (i+1)) - f (t i)) := by
  classical
  let F (i : ℕ) (x : ℝ) :=
    f (t i) + ((x-t i)/(t (i+1)-t i)) • (f (t (i+1)) - f (t i))
  have atLeft (i : ℕ) : F i (t i) = f (t i) := by simp [F]
  have atRight (i : ℕ) (hi : i < n) : F i (t (i+1)) = f (t (i+1)) := by
    simp [F, sub_ne_zero.mpr (strict i hi).ne']
  have agree (i j : ℕ) (hi : i < n) (hj : j < n) (x : ℝ)
      (hxi : x ∈ Icc (t i) (t (i+1))) (hxj : x ∈ Icc (t j) (t (j+1))) :
      F i x = F j x := by
    have ordered (u v : ℕ) (hu : u < n) (huv : u < v)
        (hxu : x ∈ Icc (t u) (t (u+1))) (hxv : x ∈ Icc (t v) (t (v+1))) :
        F u x = F v x := by
      have interval : t (u+1) ≤ t v := monotone huv
      have hx : x = t (u+1) := hxu.2.antisymm (interval.trans hxv.1)
      have hy : x = t v := (hxu.2.trans interval).antisymm hxv.1
      calc
        F u x = f x := by rw [hx, atRight u hu]
        _ = F v x := by rw [hy, atLeft]
    rcases lt_trichotomy i j with less | eq | more
    · exact ordered i j hi less hxi hxj
    · subst j
      rfl
    · exact (ordered j i hj more hxj hxi).symm
  have covered (x : ℝ) (hx : x ∈ Icc (t 0) (t n)) :
      ∃ i < n, x ∈ Icc (t i) (t (i+1)) := by
    clear strict agree atLeft atRight
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases xBelow : x ≤ t n
      · cases n with
        | zero => exact ⟨0, by decide, hx⟩
        | succ n =>
          obtain ⟨i, hi, hxi⟩ := ih (by omega) ⟨hx.1, xBelow⟩
          exact ⟨i, by omega, hxi⟩
      · exact ⟨n, Nat.lt_succ_self n, ⟨le_of_not_ge xBelow, hx.2⟩⟩
  let g (x : ℝ) := if hx : x ∈ Icc (t 0) (t n) then F (covered x hx).choose x else f x
  refine ⟨g, fun i hi x hx => ?_⟩
  have hx' : x ∈ Icc (t 0) (t n) :=
    ⟨(monotone (Nat.zero_le i)).trans hx.1, hx.2.trans (monotone hi)⟩
  rw [show g x = F (covered x hx').choose x by simp only [g, dite_eq_left hx']]
  exact agree _ i (covered x hx').choose_spec.1 hi x (covered x hx').choose_spec.2 hx


theorem exists_fine_mesh_interpolant_small_displacement {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (smooth : ∀ x, DifferentiableAt ℝ f x)
    (derivativeContinuous : Continuous (deriv f)) {K : ℝ≥0} (positive : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t : ℕ → ℝ) (n : ℕ), Monotone t → t 0 = 0 → t n = 1 →
        (∀ i < n, t i < t (i+1) ∧ t (i+1) - t i < δ) →
        ∃ g : ℝ → E,
          (∀ i ≤ n, g (t i) = f (t i)) ∧
          LipschitzOnWith (K + K) (fun x => g x - f x) (Icc 0 1) ∧
          ∀ x ∈ Icc (0 : ℝ) 1, dist (g x) (f x) ≤ (K : ℝ) + K := by
  obtain ⟨δ, posδ, stable⟩ :=
    interpolation_displacement_small_on_fine_mesh smooth derivativeContinuous positive
  refine ⟨δ, posδ, fun t n mono first last fine => ?_⟩
  have posN : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, first] at last
    exact zero_ne_one last
  obtain ⟨g, equations⟩ :=
    exists_chord_interpolant f t n posN mono (fun i hi => (fine i hi).1)
  have knots (i : ℕ) (hi : i ≤ n) : g (t i) = f (t i) := by
    by_cases ilt : i < n
    · rw [equations i ilt (t i) ⟨le_rfl, mono (Nat.le_succ i)⟩]
      simp
    · obtain rfl : i = n := hi.antisymm (le_of_not_gt ilt)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero posN.ne'
      have hj : j < j+1 := Nat.lt_succ_self j
      rw [equations j hj (t (j+1)) ⟨mono hj.le, le_rfl⟩]
      simp [sub_ne_zero.mpr (fine j hj).1.ne']
  have lip := stable t n mono first last fine g equations
  have g0 : g 0 = f 0 := first ▸ knots 0 (Nat.zero_le n)
  refine ⟨g, knots, lip, fun x hx => ?_⟩
  have h := (lipschitzOnWith_iff_dist_le_mul.mp lip) x hx 0 (by simp)
  rw [g0, sub_self, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg hx.1,
    NNReal.coe_add] at h
  rw [dist_eq_norm]
  exact h.trans (mul_le_of_le_one_right (by positivity) hx.2)

theorem drawing_edge_has_fine_mesh_interpolant
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (drawing : drawing30 p a b c) (edge : Fin m) {K : ℝ≥0} (positive : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t : ℕ → ℝ) (k : ℕ), Monotone t → t 0 = 0 → t k = 1 →
        (∀ i < k, t i < t (i+1) ∧ t (i+1) - t i < δ) →
        ∃ g : ℝ → P30,
          (∀ i ≤ k, g (t i) = c edge (t i)) ∧
          LipschitzOnWith (K + K) (fun x => g x - c edge x) (Icc 0 1) ∧
          ∀ x ∈ Icc (0 : ℝ) 1, dist (g x) (c edge x) ≤ (K : ℝ) + K := by
  have smooth := (drawing.2.2.2.1 edge).2.2.1
  exact exists_fine_mesh_interpolant_small_displacement
    (fun x => (smooth.differentiable (by simp)) x)
    (smooth.continuous_deriv (by simp)) positive

end ThrackleInterpolation

#print axioms ThrackleInterpolation.interpolation_displacement_small_on_fine_mesh
#print axioms ThrackleInterpolation.exists_chord_interpolant
#print axioms ThrackleInterpolation.exists_fine_mesh_interpolant_small_displacement
#print axioms ThrackleInterpolation.drawing_edge_has_fine_mesh_interpolant
