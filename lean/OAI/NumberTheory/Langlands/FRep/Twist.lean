module

public import OAI.NumberTheory.Langlands.FRep.Recognized
public import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.OK

/-!
# First traces and twisting
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable {χ : AbsGal F →* QpBar p} {ψ : AbsGal F →* QpBar p'}

lemma TraceField.twist (h : X.TraceField ι E) (l : (line χ).TraceField ι E) :
    (X.twist χ).TraceField ι E :=
  (h.tensor l).iso (X.tensor_line _)

lemma SameTrace.twist (h : X.SameTrace ι Y ι') (l : (line χ).SameTrace ι (line ψ) ι') :
    (X.twist χ).SameTrace ι (Y.twist ψ) ι' :=
  (h.tensor l).congr (X.tensor_line _) (Y.tensor_line _)

omit [NumberField F] in
private lemma invChar_eq (χ : AbsGal F →* QpBar p) (g : AbsGal F) :
    invChar χ g = (χ g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (DFunLike.congr_fun (invChar_mul χ) g)

lemma TraceField.inv (h : (line χ).TraceField ι E) : (line (invChar χ)).TraceField ι E := by
  filter_upwards [h] with v hv
  obtain ⟨t, ht, e⟩ := hv
  refine ⟨t⁻¹, E.inv_mem ht, ?_⟩
  simp [← e, aFrobTrace, invChar_eq]

lemma SameTrace.inv (h : (line χ).SameTrace ι (line ψ) ι') :
    (line (invChar χ)).SameTrace ι (line (invChar ψ)) ι' := by
  filter_upwards [h] with v hv
  obtain ⟨t, e, e'⟩ := hv
  refine ⟨t⁻¹, ?_⟩
  simp [← e, ← e', aFrobTrace, invChar_eq]

lemma TraceField.pow (h : (line χ).TraceField ι E) (n : ℕ) :
    (line (χ ^ n)).TraceField ι E := by
  filter_upwards [h] with v hv
  obtain ⟨t, ht, e⟩ := hv
  refine ⟨t ^ n, pow_mem ht _, ?_⟩
  simp [← e, aFrobTrace]

lemma SameTrace.pow (h : (line χ).SameTrace ι (line ψ) ι') (n : ℕ) :
    (line (χ ^ n)).SameTrace ι (line (ψ ^ n)) ι' := by
  filter_upwards [h] with v hv
  obtain ⟨t, e, e'⟩ := hv
  exact ⟨t ^ n, by simp [← e, ← e', aFrobTrace]⟩

lemma traceField_twist_iff (l : (line χ).TraceField ι E) :
    (X.twist χ).TraceField ι E ↔ X.TraceField ι E :=
  ⟨fun h => by simpa using h.twist l.inv, fun h => h.twist l⟩

lemma sameTrace_twist_iff (l : (line χ).SameTrace ι (line ψ) ι') :
    (X.twist χ).SameTrace ι (Y.twist ψ) ι' ↔ X.SameTrace ι Y ι' :=
  ⟨fun h => by simpa using h.twist l.inv, fun h => h.twist l⟩

lemma IntegralBound.twist {γ : ℝ} (h : X.IntegralBound ι E β)
    (l : (line χ).IntegralBound ι E γ) :
    (X.twist χ).IntegralBound ι E (β + γ) :=
  (h.tensor l).iso (X.tensor_line _)

lemma det_of_roots {v : FinPlace F} (h : SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v)) :
    ∃ t, X.det v.aFrob = ι t ∧ Y.det v.aFrob = ι' t := by
  rw [← prod_roots, ← prod_roots]
  exact h.prod

lemma sameTrace_det (h : ∀ᶠ v in degreeOne F, SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v)) :
    (line X.det).SameTrace ι (line Y.det) ι' := by
  filter_upwards [h] with v hv
  simpa [aFrobTrace] using det_of_roots hv

lemma RecognizedPair.sameTrace_det (h : X.RecognizedPair ι Y ι') (h₁ : X.FinitelyRamified)
    (h₂ : Y.FinitelyRamified) : (line X.det).SameTrace ι (line Y.det) ι' :=
  FRep.sameTrace_det (h.eventually_roots h₁ h₂).degreeOne

lemma traceField_det (h : ∀ᶠ v in degreeOne F, RootsOver ι E (X.aFrobRoots v)) :
    (line X.det).TraceField ι E := by
  filter_upwards [h] with v hv
  rw [aFrobTrace, char_line, ← prod_roots]
  exact hv.prod

lemma Recognized.traceField_det (h : X.Recognized ι E β) (hf : X.FinitelyRamified) :
    (line X.det).TraceField ι E :=
  FRep.traceField_det (h.eventually_roots hf).degreeOne

lemma Recognized.integralBound_det (h : X.Recognized ι E β) (hf : X.FinitelyRamified) :
    (line X.det).IntegralBound ι E (β * X.dim) := by
  refine integralBound_iff.mpr ⟨h.finite, mul_nonneg h.nonneg (by positivity),
    h.traceField_det hf, 1, zero_le_one, ?_⟩
  filter_upwards [hf.eventually_bigGood.degreeOne] with v hv
  rw [Nat.cast_one, one_mul, one_mul, aFrobTrace, char_line, ← prod_roots,
    Real.rpow_mul_natCast (by positivity), ← X.card_roots v.aFrob]
  exact ⟨(integralClosure ℤ (QpBar p)).multiset_prod_mem (h.integral v hv),
    .multiset_prod (h.bound v hv)⟩

omit [NumberField F] in
lemma sameJordan_twist_iff {g : AbsGal F} (he : ∃ t, χ g = ι t ∧ ψ g = ι' t) :
    SameJordan ι ι' ((X.twist χ).ρ g) ((Y.twist ψ).ρ g) ↔
      SameJordan ι ι' (X.ρ g) (Y.ρ g) := by
  obtain ⟨t, e, e'⟩ := he
  have ht : t ≠ 0 := fun h => ((Group.isUnit g).map χ).ne_zero (by rw [e, h, map_zero])
  change SameJordan ι ι' (χ g • X.ρ g) (ψ g • Y.ρ g) ↔ _
  rw [e, e']
  refine ⟨fun h => ?_, fun h => h.smul ht⟩
  simpa only [smul_smul, ← map_mul, inv_mul_cancel₀ ht, map_one, one_smul] using
    h.smul (inv_ne_zero ht)

end OAI.NumberTheory.Langlands.FRep
