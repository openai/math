module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.VariableChange

/-!
# Minimal integral Weierstrass equations

Between two equations with minimal scaling, a specified change of
coordinates over the fraction field descends to the base ring. Over a
discrete valuation ring the scaling criterion is equivalent to Mathlib’s
minimality for elliptic curves. This gives a coordinate change over the
residue field for any pair of minimal models of the same curve.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

@[expose] public noncomputable section

open _root_.WeierstrassCurve

variable {R : Type*} {K : Type*} [CommRing R] [Field K] [Algebra R K]

variable (K) in
/-- Every change to another integral equation has $u^{-1}$ in the image of $R$. -/
def IsMinimalByScaling (M : WeierstrassCurve R) : Prop :=
  ∀ (v : VariableChange K) (N : WeierstrassCurve R),
    v • M.map (algebraMap R K) = N.map (algebraMap R K) →
      ∃ b : R, algebraMap R K b = (v.u⁻¹ : Kˣ)

/-- An integral equation which is minimal by the scaling criterion. -/
structure IsMinimalModel (E : WeierstrassCurve K) (M : WeierstrassCurve R) : Prop where
  exists_change : ∃ v : VariableChange K, v • E = M.map (algebraMap R K)
  minimalByScaling : IsMinimalByScaling K M

variable {M N : WeierstrassCurve R} {E : WeierstrassCurve K}

/-- In a minimal equation, if a nonzero $r$ satisfies $r^i ∣ a_i$ for each
coefficient $a_i$, then $r$ is a unit. -/
theorem IsMinimalByScaling.isUnit_of_dvd_coefficients
    (h : IsMinimalByScaling K M) (hinj : Function.Injective (algebraMap R K))
    {r : R} (hr : r ≠ 0) (h₁ : r ∣ M.a₁) (h₂ : r ^ 2 ∣ M.a₂) (h₃ : r ^ 3 ∣ M.a₃)
    (h₄ : r ^ 4 ∣ M.a₄) (h₆ : r ^ 6 ∣ M.a₆) : IsUnit r := by
  obtain ⟨b₁, h₁⟩ := h₁
  obtain ⟨b₂, h₂⟩ := h₂
  obtain ⟨b₃, h₃⟩ := h₃
  obtain ⟨b₄, h₄⟩ := h₄
  obtain ⟨b₆, h₆⟩ := h₆
  have hne : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ hinj).mpr hr
  let d : VariableChange K := ⟨Units.mk0 _ hne, 0, 0, 0⟩
  obtain ⟨b, hb⟩ := h d ⟨b₁, b₂, b₃, b₄, b₆⟩ (by
    ext <;> simp [d, variableChange_def, h₁, h₂, h₃, h₄, h₆, hne, ← mul_assoc])
  exact isUnit_iff_exists_inv.mpr ⟨b, hinj (by simp [hb, d, hne])⟩

/-- Integral changes of variables preserve minimality by scaling. -/
theorem IsMinimalByScaling.smul (h : IsMinimalByScaling K M) (d : VariableChange R) :
    IsMinimalByScaling K (d • M) := by
  intro c N he
  obtain ⟨b, hb⟩ := h (c * d.map (algebraMap R K)) N (by rwa [mul_smul, map_variableChange])
  refine ⟨b * d.u, ?_⟩
  rw [map_mul, hb, VariableChange.mul_def]
  simp
  rw [mul_right_comm, inv_mul_cancel₀ ((d.u.isUnit.map _).ne_zero), one_mul]

section

variable [IsIntegrallyClosedIn R K]

variable (K) in
lemma isMinimalByScaling_of_semistable (h : IsUnit M.Δ ∨ IsUnit M.c₄) :
    IsMinimalByScaling K M := by
  intro v N e
  have he : v⁻¹ • N.map (algebraMap R K) = M.map (algebraMap R K) := by
    rw [← e, inv_smul_smul]
  exact scale_mem_of_semistable he h

lemma IsMinimalByScaling.exists_lift (h : IsMinimalByScaling K M) (h' : IsMinimalByScaling K N)
    (v : VariableChange K)
    (e : v • M.map (algebraMap R K) = N.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • M = N := by
  apply exists_lift_of_scale_mem_units e
  obtain ⟨b, hb⟩ := h v N e
  obtain ⟨a, ha⟩ := h' v⁻¹ M (by rw [← e, inv_smul_smul])
  have ha' : algebraMap R K a = v.u := by rw [ha]; rfl
  have he : a * b = 1 := by
    apply IsIntegralClosure.algebraMap_injective R R K
    rw [map_mul, map_one, ha', hb]
    exact v.u.mul_inv
  exact ⟨⟨a, b, he, (mul_comm _ _).trans he⟩, ha'⟩

lemma IsMinimalModel.exists_variableChange (h : IsMinimalModel E M) (h' : IsMinimalModel E N) :
    ∃ w : VariableChange R, w • M = N := by
  obtain ⟨v,e⟩ := h.exists_change
  obtain ⟨v',e'⟩ := h'.exists_change
  obtain ⟨w,-,hw⟩ := h.minimalByScaling.exists_lift h'.minimalByScaling (v' * v⁻¹) (by
    rw [mul_smul, ← e, inv_smul_smul, e'])
  exact ⟨w, hw⟩


end

section Transport
variable {S : Type*} {L : Type*} [CommRing S] [Field L] [Algebra S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K))
include e

lemma baseChange_map_eq (M : WeierstrassCurve R) :
    (M.map i.toRingHom).map (algebraMap S L) =
      (M.map (algebraMap R K)).map j.toRingHom :=
  congrArg M.map e

lemma IsMinimalModel.map_equiv (h : IsMinimalModel E M) :
    IsMinimalModel (E.map j.toRingHom) (M.map i.toRingHom) where
  exists_change := by
    obtain ⟨v, hv⟩ := h.exists_change
    refine ⟨v.map j.toRingHom, ?_⟩
    rw [map_variableChange, hv, baseChange_map_eq i j e]
  minimalByScaling := by
    intro w N he
    obtain ⟨v, rfl⟩ : ∃ v : VariableChange K, v.map j.toRingHom = w :=
      ⟨w.map j.symm.toRingHom, by
        rw [VariableChange.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, VariableChange.map_id]⟩
    obtain ⟨N, rfl⟩ : ∃ N' : WeierstrassCurve R, N'.map i.toRingHom = N :=
      ⟨N.map i.symm.toRingHom, by
        rw [map_map, RingEquiv.toRingHom_comp_symm_toRingHom, WeierstrassCurve.map_id]⟩
    rw [baseChange_map_eq i j e, baseChange_map_eq i j e, map_variableChange] at he
    obtain ⟨b, hb⟩ :=
      h.minimalByScaling v N (WeierstrassCurve.map_injective j.toRingHom.injective he)
    exact ⟨i b, (RingHom.congr_fun e b).trans (congrArg j hb)⟩

end Transport

section DVR
open IsDiscreteValuationRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma isMinimalByScaling_integralModel (E : WeierstrassCurve K) [E.IsMinimal R] [E.IsElliptic] :
    IsMinimalByScaling K (E.integralModel R) := by
  intro v N e
  rw [show (E.integralModel R).map (algebraMap R K) = E from baseChange_integralModel_eq ..] at e
  have : (v • E).IsIntegral R := ⟨⟨N, e⟩⟩
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := E)).le (j := v) this
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow] at h
  refine mem_integers_of_valuation_le_one K _ fun w => ?_
  rw [show w = maximalIdeal R from HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)]
  rw [← pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0),
    ← mul_le_mul_iff_left₀ (((maximalIdeal R).valuation K).pos_iff.mpr E.isUnit_Δ.ne_zero), one_mul]
  exact h

variable (E)

lemma isMinimalModel_integralModel [E.IsElliptic] (F : WeierstrassCurve K) [F.IsMinimal R]
    (hi : ∃ v : VariableChange K, v • E = F) :
    IsMinimalModel E (F.integralModel R) := by
  obtain ⟨v, rfl⟩ := hi
  exact ⟨⟨v, (baseChange_integralModel_eq ..).symm⟩, isMinimalByScaling_integralModel R _⟩

/-- An integral equation obtained from Mathlib’s choice of minimal equation. -/
def minimalModel : WeierstrassCurve R :=
  (E.minimal R).integralModel R

lemma isMinimalModel_minimalModel [E.IsElliptic] : IsMinimalModel E (minimalModel R E) :=
  isMinimalModel_integralModel R E (E.minimal R) ⟨_, rfl⟩

variable {R E}

/-- An equation for $E$ which is integral and minimal over $R$. -/
def IsMinimalFor (M : WeierstrassCurve R) (E : WeierstrassCurve K) : Prop :=
  (M.baseChange K).IsMinimal R ∧ ∃ C : VariableChange K, C • E = M.baseChange K

variable (R) in
theorem exists_isMinimalFor (E : WeierstrassCurve K) :
    ∃ M : WeierstrassCurve R, IsMinimalFor M E := by
  obtain ⟨C, h⟩ := E.exists_isMinimal R
  obtain ⟨M, e⟩ := (inferInstance : (C • E).IsIntegral R).integral
  exact ⟨M, e ▸ h, C, e⟩

theorem IsMinimalFor.isElliptic [E.IsElliptic] (h : IsMinimalFor M E) :
    (M.baseChange K).IsElliptic := by
  obtain ⟨c, hc⟩ := h.2
  rw [← hc]
  infer_instance

theorem IsMinimalByScaling.isMinimal {W : WeierstrassCurve R} (h : IsMinimalByScaling K W) :
    (W.baseChange K).IsMinimal R := by
  have int : (W.baseChange K).IsIntegral R := ⟨W, rfl⟩
  refine ⟨⟨by simpa only [one_smul], ?_⟩⟩
  intro c hc _
  have : (c • W.baseChange K).IsIntegral R := hc
  beta_reduce
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow]
  obtain ⟨N, hN⟩ := hc.integral
  obtain ⟨b, hb⟩ := h c N hN
  rw [← hb]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (valuation_le_one _ _))

theorem isMinimal_of_integral_variableChange
    (W : WeierstrassCurve K) [W.IsMinimal R] [W.IsElliptic] (d : VariableChange R) :
    (d.map (algebraMap R K) • W).IsMinimal R := by
  have h := ((isMinimalByScaling_integralModel R W).smul d).isMinimal
  rw [baseChange, ← map_variableChange] at h
  rwa [show (W.integralModel R).map (algebraMap R K) = W from baseChange_integralModel_eq ..] at h

theorem isMinimalByScaling_iff [(M.baseChange K).IsElliptic] :
    IsMinimalByScaling K M ↔ (M.baseChange K).IsMinimal R := by
  refine ⟨IsMinimalByScaling.isMinimal, fun h => ?_⟩
  have eq : (M.baseChange K).integralModel R = M :=
    WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      (baseChange_integralModel_eq ..)
  exact eq ▸ isMinimalByScaling_integralModel R (M.baseChange K)

theorem IsMinimalFor.isMinimalModel [E.IsElliptic] (h : IsMinimalFor M E) :
    IsMinimalModel E M := by
  have := h.isElliptic
  exact ⟨h.2, isMinimalByScaling_iff.mpr h.1⟩

theorem IsMinimalModel.isMinimalFor (h : IsMinimalModel E M) : IsMinimalFor M E :=
  ⟨h.minimalByScaling.isMinimal, h.exists_change⟩

theorem isMinimalFor_iff_isMinimalModel [E.IsElliptic] :
    IsMinimalFor M E ↔ IsMinimalModel E M :=
  ⟨IsMinimalFor.isMinimalModel, IsMinimalModel.isMinimalFor⟩

theorem IsMinimalFor.exists_lift [E.IsElliptic] (h : IsMinimalFor M E)
    (h' : IsMinimalFor N E) (v : VariableChange K)
    (e : v • M.baseChange K = N.baseChange K) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • M = N :=
  h.isMinimalModel.minimalByScaling.exists_lift h'.isMinimalModel.minimalByScaling v e

theorem IsMinimalFor.exists_variableChange [E.IsElliptic]
    (h : IsMinimalFor M E) (h' : IsMinimalFor N E) :
    ∃ w : VariableChange R, w • M = N :=
  h.isMinimalModel.exists_variableChange h'.isMinimalModel

end DVR

end

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
