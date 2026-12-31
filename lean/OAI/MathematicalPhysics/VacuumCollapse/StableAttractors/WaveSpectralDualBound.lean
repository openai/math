module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Reality
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Dual lower bounds and real right inverses

Hilbert spaces with an isometric conjugation. For a real operator `A`
(i.e. complex linear and commuting with conjugation), a lower bound on
the dual operator implies existence of a real right inverse with norm
bound. Also transferring a lower bound from a projected space.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open ContinuousLinearMap
open scoped ComplexConjugate ComplexInnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Reality E) (hn : ∀ x, ‖J.conj x‖ = ‖x‖)
include hn

theorem Reality.inner_conj (x y : E) : ⟪J.conj x, J.conj y⟫ = conj ⟪x, y⟫ := by
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  have he : (RCLike.I : ℂ) • J.conj y = J.conj ((-Complex.I) • y) := by
    rw [map_smulₛₗ]
    simp
  simp only [he, ← map_add J.conj, ← map_sub J.conj, hn]
  simp [map_ofNat, ← sub_eq_add_neg]
  ring

omit hn in
theorem Reality.test_real (w : E →L[ℂ] ℂ) (h : ∀ x, J.conj x = x → w x = 0) (x : E) :
    w x = 0 := by
  rw [← J.re_add_I_im x, map_add, map_smul, h _ (J.re x).2, h _ (J.im x).2, smul_zero, add_zero]

/-- A complex linear, conjugation-respecting functional detecting `x`. -/
theorem Reality.detect (x : E) (hx : x ≠ 0) :
    ∃ l : E →L[ℂ] ℂ, l x ≠ 0 ∧ ∀ y, l (J.conj y) = conj (l y) := by
  by_contra hnot
  apply hx
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine J.test_real (innerSL ℂ x) (fun z hz => ?_) x
  apply inner_eq_zero_symm.mpr
  by_contra he
  refine hnot ⟨innerSL ℂ z, he, fun y => ?_⟩
  change ⟪z, J.conj y⟫ = conj ⟪z, y⟫
  rw [← J.inner_conj hn, hz]

/-- Real right inverse, via `A* (A A*)⁻¹`, when `A` is real and its dual is bounded below. -/
theorem Reality.section_bound [CompleteSpace E] (A : E →L[ℂ] E) (h : Function.Commute J.conj A)
    {C : ℝ} (hc : 0 < C) (hb : ∀ w : E →L[ℂ] ℂ, ‖w‖ ≤ C * ‖w ∘L A‖) :
    ∃ B : E →L[ℂ] E, ‖B‖ ≤ C ∧ Function.RightInverse B A ∧ Function.Commute J.conj B := by
  let V := A.adjoint
  have ha (x) : ‖x‖ ≤ C * ‖V x‖ := by
    have he : innerSL ℂ x ∘L A = innerSL ℂ (V x) :=
      ContinuousLinearMap.ext fun y => (A.adjoint_inner_left y x).symm
    simpa only [he, innerSL_apply_norm] using hb (innerSL ℂ x)
  let S := A ∘L V
  have hb' (x) : ‖V x‖ ≤ C * ‖S x‖ := by
    have hi := norm_inner_le_norm (𝕜 := ℂ) x (S x)
    rw [show ⟪x, S x⟫ = ⟪V x, V x⟫ from (A.adjoint_inner_left ..).symm,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      at hi
    by_cases hp : 0 < ‖V x‖
    · apply le_of_mul_le_mul_left _ hp
      rw [← sq, ← mul_assoc, mul_comm _ C]
      exact hi.trans (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))
    · exact (not_lt.mp hp).trans (by positivity)
  have al : AntilipschitzWith ⟨C * C, by positivity⟩ S :=
    S.antilipschitz_of_bound fun x =>
      (ha x).trans ((mul_le_mul_of_nonneg_left (hb' x) hc.le).trans_eq (mul_assoc ..).symm)
  have cl : IsClosed (S.range : Set E) := al.isClosed_range S.uniformContinuous
  have : CompleteSpace S.range := cl.completeSpace_coe
  have surj : S.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, S.orthogonal_range]
    have he : S.adjoint = S := by simp [S, V, adjoint_comp]
    rw [he]
    exact LinearMap.ker_eq_bot.mpr al.injective
  have hu := isUnit_iff_bijective.mpr ⟨al.injective, LinearMap.range_eq_top.mp surj⟩
  let R := Ring.inverse S
  have hr (x) : S (R x) = x := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) x
  refine ⟨V ∘L R, ?_, fun x => hr x, ?_⟩
  · apply opNorm_le_bound _ hc.le
    exact fun x => (hb' (R x)).trans_eq (by rw [hr])
  · have ht (x) : J.conj (V x) = V (J.conj x) := by
      refine ext_inner_right ℂ fun y => ?_
      obtain ⟨y, rfl⟩ := J.invol.surjective y
      unfold V
      rw [J.inner_conj hn, adjoint_inner_left, adjoint_inner_left, ← h, J.inner_conj hn]
    intro x
    have he : J.conj (R x) = R (J.conj x) := by
      apply al.injective
      rw [hr]
      change A (V (J.conj (R x))) = _
      rw [← ht, ← h]
      exact congrArg J.conj (hr x)
    rw [comp_apply, comp_apply, ht, he]

end

/-- For projection `P` and commuting `A` equal to the identity on
the complementary space, extend a dual lower bound on `P` to
a dual lower bound on the full space. -/
theorem dual_bound_of_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P A : E →L[ℂ] E) (pp : ∀ x, P (P x) = P x)
    (pa : Function.Commute P A) (outside : ∀ x, A (x - P x) = x - P x)
    {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ w : E →L[ℂ] ℂ, ‖w‖ = 1 → w ∘L P = w → ε ≤ ‖w ∘L A‖) :
    ∀ w : E →L[ℂ] ℂ, ‖w‖ ≤ (‖1 - P‖ + ε⁻¹ * ‖P‖) * ‖w ∘L A‖ := by
  have hp (w : E →L[ℂ] ℂ) (hp : w ∘L P = w) : ‖w‖ ≤ ε⁻¹ * ‖w ∘L A‖ := by
    obtain rfl | hne := eq_or_ne w 0
    · rw [norm_zero]; positivity
    have hpos := norm_pos_iff.mpr hne
    have hn : ‖(‖w‖ : ℂ)⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hpos.ne']
    have ht := hw _ hn (by rw [smul_comp, hp])
    rw [smul_comp, norm_smul, norm_inv, Complex.norm_real, norm_norm, le_inv_mul_iff₀ hpos] at ht
    rw [le_inv_mul_iff₀ hε, mul_comm]
    exact ht
  intro w
  have h1 : w ∘L P ∘L A = (w ∘L A) ∘L P :=
    ContinuousLinearMap.ext fun x => congrArg w (pa x)
  have h2 : w - w ∘L P = (w ∘L A) ∘L (1 - P) := by
    apply ContinuousLinearMap.ext
    intro x
    change w x - w (P x) = w (A (x - P x))
    rw [outside, map_sub]
  have h3 := hp (w ∘L P) (ContinuousLinearMap.ext fun x => congrArg w (pp x))
  rw [comp_assoc, h1] at h3
  calc
    ‖w‖ ≤ ‖w - w ∘L P‖ + ‖w ∘L P‖ := norm_le_norm_sub_add ..
    _ ≤ ‖w ∘L A‖ * ‖1 - P‖ + ε⁻¹ * (‖w ∘L A‖ * ‖P‖) := by
      rw [h2]
      exact add_le_add (opNorm_comp_le ..)
        (h3.trans (by gcongr; exact opNorm_comp_le ..))
    _ = _ := by ring

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
