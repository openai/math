module

public import OAI.NumberTheory.EllipticCurve.Rational.LocalFactors
import OAI.NumberTheory.EllipticCurve.Rational.GoodReduction
import OAI.NumberTheory.EllipticCurve.Rational.GlueVariableChanges

/-!
# Globally minimal equations over the rationals

One rational change of variables makes a given Weierstrass equation
integral and minimal at every finite prime. Between globally minimal
equations every rational change of variables is defined over ℤ.
-/

namespace OAI.NumberTheory.EllipticCurve.Rational

public section

open WeierstrassCurve ArithmeticGeometry.WeierstrassCurve.IntegralEquation
open OAI.NumberTheory.Padics

local instance {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    (W.baseChange K).IsElliptic := by
  unfold baseChange
  infer_instance

variable (E : WeierstrassCurve ℚ)

theorem isGloballyMinimal_iff :
    IsGloballyMinimal E ↔
      ∀ (p : ℕ) [Fact p.Prime], (E.baseChange ℚ_[p]).IsMinimal ℤ_[p] := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have bd (p : ℕ) [Fact p.Prime] :
      ‖(E.a₁ : ℚ_[p])‖ ≤ 1 ∧ ‖(E.a₂ : ℚ_[p])‖ ≤ 1 ∧ ‖(E.a₃ : ℚ_[p])‖ ≤ 1 ∧
      ‖(E.a₄ : ℚ_[p])‖ ≤ 1 ∧ ‖(E.a₆ : ℚ_[p])‖ ≤ 1 := by
    have := h p
    obtain ⟨M, e⟩ := ((isIntegral_iff ℤ_[p] (E.baseChange ℚ_[p])).mp inferInstance)
    unfold baseChange at e
    simp only [← eq_ratCast (algebraMap ℚ ℚ_[p]), ← map_a₁, ← map_a₂, ← map_a₃, ← map_a₄,
      ← map_a₆, e]
    exact ⟨M.a₁.prop, M.a₂.prop, M.a₃.prop, M.a₄.prop, M.a₆.prop⟩
  obtain ⟨a, h₁⟩ := exists_intCast_of_forall_norm_le_one E.a₁ (fun p _ => (bd p).1)
  obtain ⟨b, h₂⟩ := exists_intCast_of_forall_norm_le_one E.a₂ (fun p _ => (bd p).2.1)
  obtain ⟨c, h₃⟩ := exists_intCast_of_forall_norm_le_one E.a₃ (fun p _ => (bd p).2.2.1)
  obtain ⟨d, h₄⟩ := exists_intCast_of_forall_norm_le_one E.a₄ (fun p _ => (bd p).2.2.2.1)
  obtain ⟨e, h₆⟩ := exists_intCast_of_forall_norm_le_one E.a₆ (fun p _ => (bd p).2.2.2.2)
  exact (isIntegral_iff _ _).mpr ⟨⟨a, b, c, d, e⟩, WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆⟩

theorem exists_isGloballyMinimal [E.IsElliptic] :
    ∃ C : VariableChange ℚ, IsGloballyMinimal (C • E) := by
  have localExists (p : Nat.Primes) : ∃ c : VariableChange ℚ_[p.val],
      (c • E.baseChange ℚ_[p.val]).IsMinimal ℤ_[p.val] ∧
      ((E.baseChange ℚ_[p.val]).IsMinimal ℤ_[p.val] → c = 1) := by
    by_cases h : (E.baseChange ℚ_[p.val]).IsMinimal ℤ_[p.val]
    · exact ⟨1, by simpa, fun _ => rfl⟩
    obtain ⟨M, m, c, hc⟩ := exists_isMinimalFor ℤ_[p.val] (E.baseChange ℚ_[p.val])
    exact ⟨c, by rw [hc]; exact m, fun h' => (h h').elim⟩
  choose c hc he using localExists
  obtain ⟨C, hC⟩ := exists_variableChange_with_local_cosets c ((eventually_isMinimal_and_tamagawaNumber_eq_one E).mono fun p hp => he p hp.1)
  refine ⟨C, (isGloballyMinimal_iff _).mpr ?_⟩
  intro q hq
  let p : Nat.Primes := ⟨q, hq.out⟩
  change ((C • E).baseChange ℚ_[p.val]).IsMinimal ℤ_[p.val]
  obtain ⟨d, hd⟩ := hC p
  have := hc p
  rw [baseChange, ← map_variableChange, hd, mul_smul]
  exact isMinimal_of_integral_variableChange (c p • E.baseChange ℚ_[p.val]) d

theorem IsGloballyMinimal.isMinimalByScaling
    {M : WeierstrassCurve ℤ} [(M.baseChange ℚ).IsElliptic]
    (h : IsGloballyMinimal (M.baseChange ℚ)) :
    IsMinimalByScaling ℚ M := by
  intro c N e
  have h' : ∀ (p : ℕ) [Fact p.Prime], ‖((↑c.u⁻¹ : ℚ) : ℚ_[p])‖ ≤ 1 := by
    intro p hp
    have := h.2 p
    let W := (M.baseChange ℚ).baseChange ℚ_[p]
    have he : (N.baseChange ℚ).baseChange ℚ_[p] = (N.baseChange ℤ_[p]).baseChange ℚ_[p] :=
      congrArg N.map (Subsingleton.elim
        ((algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ))
        ((algebraMap ℤ_[p] ℚ_[p]).comp (algebraMap ℤ ℤ_[p])))
    have eq : c.map (algebraMap ℚ ℚ_[p]) • (W.integralModel ℤ_[p]).baseChange ℚ_[p] =
        (N.baseChange ℤ_[p]).baseChange ℚ_[p] := by
      rw [baseChange_integralModel_eq, ← he]
      unfold W baseChange
      rw [map_variableChange, e]
    obtain ⟨b, hb⟩ := isMinimalByScaling_integralModel ℤ_[p] W (c.map (algebraMap ℚ ℚ_[p]))
      (N.baseChange ℤ_[p]) eq
    rw [show ((↑c.u⁻¹ : ℚ) : ℚ_[p]) = (b : ℚ_[p]) by simpa using hb.symm]
    exact b.property
  obtain ⟨b, hb⟩ := exists_intCast_of_forall_norm_le_one _ h'
  exact ⟨b, hb.symm⟩

theorem exists_integral_lift
    {E F : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : IsGloballyMinimal E) (h' : IsGloballyMinimal F)
    (c : VariableChange ℚ) (e : c • E = F) :
    ∃ d : VariableChange ℤ, d.map (algebraMap ℤ ℚ) = c := by
  obtain ⟨M, rfl⟩ := (isIntegral_iff _ _).mp h.1
  obtain ⟨N, rfl⟩ := (isIntegral_iff _ _).mp h'.1
  have : (N.baseChange ℚ).IsElliptic := e ▸ inferInstanceAs (c • M.baseChange ℚ).IsElliptic
  exact (h.isMinimalByScaling.exists_lift h'.isMinimalByScaling c e).imp fun _ => And.left

end

end OAI.NumberTheory.EllipticCurve.Rational
