module

public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Cyclic
import OAI.Analysis.Langlands.HilbRepGram
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Discrete series on the line

Translation of the coherent vectors gives the discrete series representation.
This proves existence for the coefficient definition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Analysis.Langlands

open Complex Two Filter Topology
open scoped InnerProductSpace

lemma normSq_num_add_den (g : G) :
    normSq (num g + den g) =
      g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 + 2 * D g := by
  rw [D_formula]
  simp [normSq_apply, num, den]
  ring

lemma continuous_D : Continuous D :=
  Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det

lemma continuous_coeff (m : ℕ) : Continuous (discreteCoeff m) := by
  simp_rw [show discreteCoeff m = _ from funext (discreteCoeff_eq m)]
  refine continuous_iff_continuousAt.mpr fun g => ?_
  rcases lt_or_gt_of_ne (D_ne g) with hd | hd
  · refine continuousAt_const (y := (0 : ℂ) ^ m) |>.congr ?_
    filter_upwards [continuous_D.continuousAt.eventually (gt_mem_nhds hd)] with h hh
    rw [Real.sqrt_eq_zero_of_nonpos hh.le, ofReal_zero, mul_zero, zero_div]
  · apply ContinuousAt.pow
    apply ContinuousAt.div
    · have := continuous_D
      fun_prop
    · unfold num den
      fun_prop
    · rw [← normSq_pos, normSq_num_add_den]
      positivity

variable (k : ℕ)

lemma continuous_e : Continuous (e k) := by
  refine continuous_iff_continuousAt.mpr fun g => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hc : Continuous fun h => ‖e k h - e k g‖ := by
    simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_e]
    have := continuous_coeff (k+1)
    fun_prop
  simpa using hc.tendsto g

private lemma action_exists (g : G) :
    ∃ T : H →ₗᵢ[ℂ] H, ∀ h, T (e k h) = e k (g*h) := by
  apply extend_gram _ _ (dense_e k)
  intro i j
  simp [inner_e, mul_assoc]

/-- Discrete series action. -/
@[no_expose] def action (g : G) : H →ₗᵢ[ℂ] H :=
  (action_exists k g).choose

lemma action_e (g h : G) : action k g (e k h) = e k (g*h) :=
  (action_exists k g).choose_spec h

lemma inner_action (g h : G) (v : H) :
    ⟪e k h, action k g v⟫_ℂ = ⟪e k (g⁻¹*h), v⟫_ℂ := by
  rw [← (action k g).inner_map_map (e k (g⁻¹*h)) v, action_e, mul_inv_cancel_left]

lemma continuous_action (v : H) : Continuous (fun g => action k g v) := by
  have hc (x) (hx : x ∈ Submodule.span ℂ (Set.range (e k))) :
      Continuous (fun g => action k g x) := by
    induction hx using Submodule.span_induction with
    | mem y h =>
      obtain ⟨h, rfl⟩ := h
      simp_rw [action_e]
      exact (continuous_e k).comp (continuous_id.mul continuous_const)
    | zero => simp_rw [map_zero]; exact continuous_const
    | add _ _ _ _ hx hy => simp_rw [map_add]; exact hx.add hy
    | smul c _ _ hx => simp_rw [map_smul]; exact hx.const_smul c
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨x, hx, hd⟩ := (dense_e k).exists_dist_lt v (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ((hc x hx).tendsto g) (ε/3) (by positivity)] with h hh
  refine (dist_triangle4 _ (action k h x) (action k g x) _).trans_lt ?_
  rw [LinearIsometry.dist_map, LinearIsometry.dist_map, dist_comm x v]
  linarith

/-- Discrete series model on L²(ℝ), of weight k+1. -/
abbrev rep : HilbRep G where
  V := H
  ρ := {
    toFun g := (action k g).toContinuousLinearMap
    map_one' := by
      ext1 v
      refine ext_e k (action k 1 v) v ?_
      simp [inner_action]
    map_mul' g h := by
      ext1 v
      refine ext_e k (action k (g*h) v) (action k g (action k h v)) ?_
      simp [inner_action, mul_assoc] }
  continuous_ρ := continuous_action k

lemma unitary : (rep k).Unitary := fun g => (action k g).norm_map

lemma rho_e (g h : G) : (rep k).ρ g (e k h) = e k (g*h) := action_e k g h

lemma rho_mir (a : ℝˣ) (b : ℝ) (v : H) :
    (rep k).ρ (upper b * torus a) v = mir a b v := by
  refine ext_e k (action k _ v) _ fun h => ?_
  rw [inner_action, ← inner_mir a b, mir_e, mul_inv_cancel_left]

lemma irred : (rep k).Irred := by
  refine ⟨⟨e k 1, 0, e_ne_zero k 1⟩, ?_⟩
  intro S hc hs
  by_cases hS : S = ⊥
  · exact Or.inl hS
  right
  have : CompleteSpace S := hc.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  refine eq_bot_iff.mpr fun w hw => ?_
  rw [Submodule.mem_bot]
  apply zero_of_orthog vn
  intro a b
  rw [← rho_mir k, inner_eq_zero_symm]
  exact hw _ (hs _ hv)

theorem isDiscrete_rep : IsDiscrete (k+1) (rep k) := by
  refine ⟨unitary k, irred k, (Real.sqrt (gramNorm k) : ℂ)⁻¹ • e k 1, ?_⟩
  funext g
  beta_reduce
  rw [map_smul, rho_e, mul_one, inner_smul_left, inner_smul_right, inner_e,
    inv_one, one_mul, ← mul_assoc, map_inv₀, conj_ofReal, ← mul_inv,
    ← ofReal_mul, Real.mul_self_sqrt (gramNorm_pos k).le,
    inv_mul_cancel_left₀ (ofReal_ne_zero.mpr (gramNorm_pos k).ne')]

/-- The discrete series is well defined for weight ≥1 (including
the limit-of-discrete-series case of weight one). -/
theorem isDiscrete : IsDiscrete (k+1) (discrete (k+1)) := by
  have h : ∃ π, IsDiscrete (k+1) π := ⟨_, isDiscrete_rep k⟩
  rw [discrete, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.ArchGL.Discrete
