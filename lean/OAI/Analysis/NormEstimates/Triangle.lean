module

public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Norm bound helpers

For a norm bound `‖x‖ ≤ …` or error bound `‖x - z‖ ≤ …`:

* via: reduce to the sum of bounds via a given intermediate `y`
* link: concatenate two bounds
* chain: concatenate and compare with target.

For example, in a goal `‖x - z‖ ≤ c` one can use `apply err_via y`
then add estimates for the two summands to a solver call. If they
must be made explicit, one can use `err_chain hx hz (by …)`.

Also helpers for operator estimates (cf. Mathlib's `ContinuousLinearMap.le_of_opNorm_le`,
`le_opNorm_of_le`, `le_of_opNorm_le_of_le`, `unit_le_opNorm`).
-/

namespace OAI.Analysis

public section

namespace NormEstimates

section
variable {E : Type*} [SeminormedAddGroup E]
  {x y z : E} {a b c : ℝ}

theorem norm_via (y) (h : ‖x - y‖ + ‖y‖ ≤ c) : ‖x‖ ≤ c :=
  (norm_le_norm_sub_add x y).trans h

theorem err_via (y) (h : ‖x - y‖ + ‖y - z‖ ≤ c) : ‖x - z‖ ≤ c :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans h

theorem norm_link (h : ‖x - y‖ ≤ a) (g : ‖y‖ ≤ b) : ‖x‖ ≤ a + b :=
  norm_via y (add_le_add h g)

theorem err_link (h : ‖x - y‖ ≤ a) (g : ‖y - z‖ ≤ b) : ‖x - z‖ ≤ a + b :=
  err_via y (add_le_add h g)

theorem norm_chain (h : ‖x - y‖ ≤ a) (g : ‖y‖ ≤ b) (le : a + b ≤ c) : ‖x‖ ≤ c :=
  (norm_link h g).trans le

theorem err_chain (h : ‖x - y‖ ≤ a) (g : ‖y - z‖ ≤ b) (le : a + b ≤ c) : ‖x - z‖ ≤ c :=
  (err_link h g).trans le

end

/-! ## Operator norm -/

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {L : E →L[𝕜] F}

theorem opNorm_le_one_iff : ‖L‖ ≤ 1 ↔ ∀ x, ‖L x‖ ≤ ‖x‖ := by
  simp only [ContinuousLinearMap.opNorm_le_iff zero_le_one, one_mul]

theorem shrinks_norm (h : ‖L‖ ≤ 1) (x : E) : ‖L x‖ ≤ ‖x‖ :=
  opNorm_le_one_iff.mp h x

variable (𝕜 F) in
theorem norm_clm_apply_le (x : E) : ‖ContinuousLinearMap.apply 𝕜 F x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun M =>
    (M.le_opNorm x).trans_eq (mul_comm _ _)

variable {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {A : F →L[𝕜] G} {a b : ℝ}

theorem comp_bound (h : ‖A‖ ≤ a) (g : ‖L‖ ≤ b) : ‖A.comp L‖ ≤ a * b :=
  (A.opNorm_comp_le L).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

theorem comp_bound_left (h : ‖A‖ ≤ a) (g : ‖L‖ ≤ 1) : ‖A.comp L‖ ≤ a :=
  (comp_bound h g).trans_eq (mul_one _)

theorem comp_bound_right (h : ‖A‖ ≤ 1) (g : ‖L‖ ≤ b) : ‖A.comp L‖ ≤ b :=
  (comp_bound h g).trans_eq (one_mul _)

variable (G)

theorem norm_precomp_le (L : E →L[𝕜] F) :
    ‖(L.precomp G : (F →L[𝕜] G) →L[𝕜] E →L[𝕜] G)‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun B =>
    (B.opNorm_comp_le L).trans_eq (mul_comm _ _)

end NormEstimates

end

end OAI.Analysis
