# Fine-mesh interpolation for the edges of a thrackle

For every edge of an admitted smooth drawing and every $\kappa>0$, Lean constructs the polygonal interpolant on any partition of $[0,1]$ with sufficiently small mesh. The interpolant agrees with the original curve at every knot. Their difference is $2\kappa$-Lipschitz on $[0,1]$ and its uniform norm is at most $2\kappa$.

Uniform continuity of the original derivative gives a mesh size such that its oscillation on any cell is at most $\kappa$. On that cell subtract the linear map with slope equal to the derivative at the left endpoint. The remainder is $\kappa$-Lipschitz by the mean-value inequality. Its chord interpolant has the same bound. Subtracting the two remainders yields the cell bound $2\kappa$. The bounds add across cells. The interpolant and the original curve agree at zero, so the same constant bounds the displacement norm.

For a finite family of edges, take the minimum of their mesh sizes. Include every original crossing parameter and endpoint in the respective partition. Refining a regular partition with these extra knots retains the maximum cell-length bound. The verified displacement estimates meet the hypotheses of the earlier pairwise-contact and arc stability results for sufficiently small $\kappa$. The polygonal surgery and the passage to the drawing pattern and cellular embedding remain open in Lean. [Stability proofs](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/issues/3) · [Filković, §2.1](https://arxiv.org/html/2612.01414v1#S2.SS1)

The chord and gluing lemmas are reused from the bipartite thrackle draft. Compile the frozen `lean/targets/proposition/Target.lean` as `Target.olean` on the Lean search path. Lean 4.35.0 checked `InterpolationError.lean` at trust level zero with warnings treated as errors using Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Developed in Codex with GPT-6 and shared under CC BY 4.0. [Bipartite draft](https://github.com/lean4human/L4H-20261217-082230-1777-BipartitePlaneThrackleFiveQuartersBound/pull/4) · [Frozen target](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/blob/a5a2d436de032663ee8afa0a8777ad93be2ac305/lean/targets/proposition/Target.lean)

## A witness for the three-line determinant

Each segment in the general-position argument has a movable endpoint.
Hold the other endpoints as anchors. Unless all three anchors coincide,
Lean constructs directions making the determinant of the three
supporting lines nonzero. The determinant of the homogeneous line
equations is written in coordinates centered at the second anchor.
A common point would give a vector with last coordinate one in the
matrix kernel, so nonzero determinant rules out concurrence.

Cyclically order the anchors so the second and third differ. Choose
the first direction through the second anchor and choose a
perpendicular second direction. Choose the third direction
perpendicular to the vector joining its anchor to the second. The
determinant then factors into two nonzero planar determinants. When
all three anchors coincide, the determinant vanishes for every choice
of directions. This is the separate case of segments incident to
the same fixed point.

This supplies the witness used to show that the corresponding
polynomial condition is nontrivial. It builds on the general-position
argument in the discussion. The global drawing and pattern checks
remain separate proof obligations.
[General-position argument](https://github.com/lean4human/L4H-20261217-082230-1776-PlaneThrackleFiveQuartersBound/pull/4#issuecomment-7858237276)

Compile Target.lean first, then check LineWitnesses.lean in the pinned
Lean 4.35.0 environment with trust level zero and warnings as errors.
The original formalization is shared under CC BY 4.0.
