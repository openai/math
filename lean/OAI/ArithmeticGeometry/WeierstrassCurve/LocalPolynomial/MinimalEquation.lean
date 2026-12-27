module

public import OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation.Minimal
public import OAI.ArithmeticGeometry.WeierstrassCurve.LocalPolynomial.Reduction
public import OAI.RingTheory.Polynomial.QuadraticEulerFactor
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction

/-!
# Local Euler parameters from a minimal integral model

A minimal equation gives the same parameters as Mathlib’s choice of
minimal model. In particular, the local polynomial transports under
compatible isomorphisms of discretely valued fields and their
valuation rings.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve

@[expose] public noncomputable section

open _root_.WeierstrassCurve IntegralEquation OAI.AlgebraicGeometry.EllipticCurve.Singular
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} {K : Type*} [CommRing R] [Field K] [Algebra R K]
  {M N : WeierstrassCurve R} {E : WeierstrassCurve K}

theorem IntegralEquation.IsMinimalModel.reductionParameters_eq [IsIntegrallyClosedIn R K]
    (h : IsMinimalModel E M) (h' : IsMinimalModel E N)
    {k : Type*} [Field k] (i : R →+* k) :
    reductionParameters (M.map i) = reductionParameters (N.map i) := by
  obtain ⟨w, rfl⟩ := h.exists_variableChange h'
  rw [← map_variableChange, reductionParameters_smul]

section DVR

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] (E)

open IsLocalRing

/-- The pair $(a,b)$ for the local polynomial $1-aX+bX^2$. -/
def localParameters : ℤ × ℤ :=
  reductionParameters ((minimalModel R E).map (residue R))

variable {E R}

lemma IntegralEquation.IsMinimalModel.localParameters_eq [E.IsElliptic] (h : IsMinimalModel E M) :
    localParameters R E = reductionParameters (M.map (residue R)) := by
  exact (isMinimalModel_minimalModel R E).reductionParameters_eq h _

lemma localParameters_map_equiv (E : WeierstrassCurve K) [E.IsElliptic]
    {S : Type*} {L : Type*} [CommRing S] [Field L] [Algebra S L]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K)) :
    localParameters S (E.map j.toRingHom) = localParameters R E := by
  rw [((isMinimalModel_minimalModel R E).map_equiv i j e).localParameters_eq,
    (isMinimalModel_minimalModel R E).localParameters_eq,
    ← reductionParameters_map_equiv ((minimalModel R E).map (residue R)) (ResidueField.mapEquiv i),
      map_map, map_map]
  rw [show (ResidueField.mapEquiv i : ResidueField R →+* ResidueField S).comp (residue R) =
    (residue S).comp i.toRingHom from RingHom.ext (ResidueField.map_residue _)]

variable (R E)
variable (F : WeierstrassCurve K) [F.IsMinimal R]

lemma reductionParameters_of_good (hg : F.HasGoodReduction R) :
    reductionParameters (F.reduction R) =
      ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card (F.reduction R).toAffine.Point,
        (Nat.card (ResidueField R) : ℤ)) := by
  have := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
  rw [reductionParameters, ite_eq_left (F.reduction R).isUnit_Δ.ne_zero]

lemma discriminant_reduction_eq_zero_of_bad (h : ¬F.HasGoodReduction R) :
    (F.reduction R).Δ = 0 := by
  by_contra hn
  exact h ((hasGoodReduction_iff_isElliptic_reduction R).mpr
    ⟨isUnit_iff_ne_zero.mpr hn⟩)

lemma c₄_reduction_eq_zero_iff :
    (F.reduction R).c₄ = 0 ↔
      (valuation K (IsDiscreteValuationRing.maximalIdeal R)) F.c₄ < 1 := by
  rw [reduction, map_c₄, residue_eq_zero_iff, ← integralModel_c₄_eq R F,
    valuation_lt_one_iff_mem]
  rfl

open Classical in
lemma reductionParameters_of_multiplicative (hm : F.HasMultiplicativeReduction R) :
    reductionParameters (F.reduction R) =
      ((if F.HasSplitMultiplicativeReduction R then 1 else -1), 0) := by
  have hc : (F.reduction R).c₄ ≠ 0 := (c₄_reduction_eq_zero_iff R F).not.mpr
    (by rw [hm.multiplicativeReduction]; exact lt_irrefl _)
  rw [reductionParameters, ite_eq_right
  (not_not.mpr (discriminant_reduction_eq_zero_of_bad R F hm.not_hasGoodReduction)), ite_eq_left hc]
  have hs : (tangentPolynomial (F.reduction R)).Splits ↔ F.HasSplitMultiplicativeReduction R := by
    rw [reduction, tangentPolynomial_map, hasSplitMultiplicativeReduction_iff]
    exact ⟨fun h => ⟨hm, h⟩, fun ⟨_, h⟩ => h⟩
  simp only [hs]

lemma reductionParameters_of_additive (ha : F.HasAdditiveReduction R) :
    reductionParameters (F.reduction R) = (0, 0) := by
  rw [reductionParameters,
    ite_eq_right (not_not.mpr (discriminant_reduction_eq_zero_of_bad R F ha.not_hasGoodReduction)),
    ite_eq_right (not_not.mpr ((c₄_reduction_eq_zero_iff R F).mpr ha.additiveReduction))]

open RingTheory.Polynomial in
theorem localPolynomial_eq_quadraticEulerFactor :
    E.localPolynomial R = quadraticEulerFactor (localParameters R E).1 (localParameters R E).2 := by
  classical
  have : localParameters R E = reductionParameters ((E.minimal R).reduction R) := rfl
  rw [this, localPolynomial, quadraticEulerFactor]
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
    (W := E.minimal R) with h | h | h
  · rw [ite_eq_left h, reductionParameters_of_good R _ h]
  · rw [ite_eq_right h.not_hasGoodReduction, ite_eq_left h,
    reductionParameters_of_multiplicative R _ h]
    split <;> simp
  · have hn : ¬ (E.minimal R).HasSplitMultiplicativeReduction R :=
      fun hs => h.not_hasMultiplicativeReduction R hs.toHasMultiplicativeReduction
    rw [ite_eq_right h.not_hasGoodReduction, ite_eq_right hn,
      ite_eq_right h.not_hasMultiplicativeReduction,
      reductionParameters_of_additive R _ h]
    simp

end DVR

end

end OAI.ArithmeticGeometry.WeierstrassCurve
