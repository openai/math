module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Auerbach coordinates

Biorthogonal contractive coordinates on a finite-dimensional normed
space, by maximizing the determinant on tuples of unit-ball vectors.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer

set_option autoImplicit false

open Metric Module

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {E} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] in
private lemma exists_pos (e : Basis ι ℝ E) :
    ∃ v ∈ closedBall (0 : ι → E) 1, 0 < ‖e.det v‖ := by
  let a := 1 + ‖(e : ι → E)‖
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  refine ⟨a⁻¹ • (e : ι → E), ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
        inv_mul_le_iff₀ ha, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  · change 0 < ‖e.det (fun i => a⁻¹ • e i)‖
    rw [e.det.map_smul_univ, e.det_self, smul_eq_mul, mul_one, Finset.prod_const, norm_pos_iff]
    exact pow_ne_zero _ (inv_ne_zero ha.ne')

private theorem exists_basis (e : Basis ι ℝ E) :
    ∃ b : Basis ι ℝ E, (∀ i, ‖b i‖ ≤ 1) ∧ (∀ i x, ‖x‖ ≤ 1 → ‖b.coord i x‖ ≤ 1) := by
  obtain ⟨w, hw, hw'⟩ := exists_pos e
  have hc : Continuous (fun v => e.det v) := e.continuous_toMatrix.matrix_det
  obtain ⟨v, hv, hh⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    ⟨w, hw⟩ hc.norm.continuousOn
  have hp : 0 < ‖e.det v‖ := hw'.trans_le (hh hw)
  obtain ⟨hli, hsp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hp))
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  refine ⟨Basis.mk hli hsp.ge, ?_, ?_⟩
  · rwa [Basis.coe_mk]
  intro i x hx
  have hu : Function.update v i x ∈ closedBall 0 1 := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases h : j = i
    · rwa [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact hv j
  have he : e.det v * (Basis.mk hli hsp.ge).coord i x = e.det (Function.update v i x) :=
    LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hli hsp.ge i) x
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one, ← norm_mul, he]
  exact hh hu

variable (E)

/-- Preferred Auerbach basis. -/
def basis : Basis (Fin (finrank ℝ E)) ℝ E := (exists_basis (finBasis ℝ E)).choose

lemma basis_le (i) : ‖basis E i‖ ≤ 1 := (exists_basis (finBasis ℝ E)).choose_spec.1 i

/-- Contractive coordinate functionals. -/
def proj (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ :=
  ((basis E).coord i).toContinuousLinearMap

/-- Contractive coordinate inclusions. -/
def incl (i : Fin (finrank ℝ E)) : ℝ →L[ℝ] E :=
  ContinuousLinearMap.toSpanSingleton ℝ (basis E i)

lemma proj_le (i) : ‖proj E i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx =>
    (exists_basis (finBasis ℝ E)).choose_spec.2 i x hx.le

lemma incl_le (i) : ‖incl E i‖ ≤ 1 := by
  rw [incl, ContinuousLinearMap.norm_toSpanSingleton]
  exact basis_le E i

lemma incl_apply (i) (a : ℝ) : incl E i a = a • basis E i :=
  ContinuousLinearMap.toSpanSingleton_apply _ _ _

lemma proj_apply (i) (x : E) : proj E i x = (basis E).repr x i :=
  (basis E).coord_apply i x

lemma proj_incl (i j) (a : ℝ) : proj E i (incl E j a) = if j = i then a else 0 := by
  rw [incl_apply, map_smul, proj_apply, Basis.repr_self_apply]
  split
  · exact mul_one _
  · exact mul_zero _

lemma proj_sum (i) (a : Fin (finrank ℝ E) → ℝ) :
    proj E i (∑ j, incl E j (a j)) = a i := by
  simp only [map_sum, proj_incl, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma norm_incl_le (i) (a : ℝ) : ‖incl E i a‖ ≤ ‖a‖ :=
  ((incl E i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (incl_le E i))

variable {E}

lemma norm_proj_le (i) (x : E) : ‖proj E i x‖ ≤ ‖x‖ :=
  ((proj E i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (proj_le E i))

lemma sum (x : E) : ∑ i, incl E i (proj E i x) = x := (basis E).sum_repr x

lemma sum_fun {α : Type*} (f : α → E) :
    (∑ i, fun x => incl E i (proj E i (f x))) = f := by
  funext x
  rw [Finset.sum_apply]
  exact sum (f x)

lemma ext {x y : E} (h : ∀ i, proj E i x = proj E i y) : x = y := by
  rw [← sum x, ← sum y]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h i)

lemma norm_le_sum (x : E) : ‖x‖ ≤ ∑ i, ‖proj E i x‖ :=
  (congrArg norm (sum x)).ge.trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_incl_le E i _))

lemma norm_le {x : E} {r : ℝ} (h : ∀ i, ‖proj E i x‖ ≤ r) :
    ‖x‖ ≤ finrank ℝ E * r := by
  refine (norm_le_sum x).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
