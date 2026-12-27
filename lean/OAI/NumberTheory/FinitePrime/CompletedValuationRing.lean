module

public import OAI.NumberTheory.FinitePrime.ValuationSubringAbsoluteValue
public import OAI.RingTheory.DedekindDomain.LocalCompletion
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# The absolute value on a completed number field

The units of the completed valuation ring have norm one. A uniformizer
has norm `1 / q`, where `q` is both the absolute norm of the prime and the
cardinality of the residue field of the completed valuation ring.

This is the normalization used for the finite factors in the abelian BSD
formalization.
-/

public section

open NumberField IsLocalRing IsDedekindDomain.HeightOneSpectrum WithZero WithZeroMulInt
open OAI.RingTheory.DedekindDomain

namespace OAI.NumberTheory.FinitePrime

variable {K : Type*} [Field K] [NumberField K] (v : FinitePrime K)

theorem mem_adicCompletionIntegers_iff_norm_le_one (x : v.adicCompletion K) :
    x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  exact (toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).symm

/-- The unit ball is the image of the integral ring in any isomorphic
presentation of the local field and its integers. -/
theorem mem_range_iff_norm_le_one {R L : Type*} [CommRing R] [CommRing L] {j : R →+* L}
    (e : R ≃+* v.adicCompletionIntegers K) (s : L ≃+* v.adicCompletion K)
    (h : (algebraMap _ (v.adicCompletion K)).comp e.toRingHom = s.toRingHom.comp j) (y : L) :
    y ∈ j.range ↔ ‖s y‖ ≤ 1 := by
  have w (a : R) : ((e a : v.adicCompletionIntegers K) : v.adicCompletion K) = s (j a) :=
    DFunLike.congr_fun h a
  rw [← v.mem_adicCompletionIntegers_iff_norm_le_one]
  constructor
  · rintro ⟨a, rfl⟩
    rw [← w]
    exact (e a).property
  · intro hy
    obtain ⟨a, ha⟩ := e.surjective ⟨s y, hy⟩
    exact ⟨a, s.injective ((w a).symm.trans (congrArg Subtype.val ha))⟩

theorem isUnit_iff_norm_eq_one (x : v.adicCompletionIntegers K) :
    IsUnit x ↔ ‖(x : v.adicCompletion K)‖ = 1 := by
  rw [FinitePlace.norm_def, NNReal.coe_eq_one, toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']
  exact (adicCompletionIntegers.integers K v).isUnit_iff_valuation_eq_one

theorem mem_maximalIdeal_iff_norm_lt_one (x : v.adicCompletionIntegers K) :
    x ∈ maximalIdeal (v.adicCompletionIntegers K) ↔ ‖(x : v.adicCompletion K)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one]
  exact ne_iff_lt_iff_le.mpr ((v.mem_adicCompletionIntegers_iff_norm_le_one _).mp x.property)

theorem norm_of_irreducible (x : v.adicCompletionIntegers K) (h : Irreducible x) :
    ‖(x : v.adicCompletion K)‖ = (v.asIdeal.absNorm : ℝ)⁻¹ := by
  rw [FinitePlace.norm_def, (irreducible_adicCompletionIntegers_iff K v x).mp h,
    toNNReal_neg_apply _ exp_ne_zero]
  change (((v.asIdeal.absNorm : NNReal) ^ (-1 : ℤ) : NNReal) : ℝ) = _
  simp

theorem norm_algebraMap_completion (x : K) :
    ‖algebraMap K (v.adicCompletion K) x‖ = FinitePlace.mk v x := rfl

theorem norm_localCompletion (x : v.valuationSubringAtPrime K) :
    ‖(localCompletion K v x : v.adicCompletion K)‖ = FinitePlace.mk v (x : K) := by
  rw [coe_localCompletion, norm_algebraMap_completion]

theorem abs_of_irreducible (x : v.valuationSubringAtPrime K) (h : Irreducible x) :
    FinitePlace.mk v (x : K) = (v.asIdeal.absNorm : ℝ)⁻¹ :=
  (v.norm_localCompletion x).symm.trans
    (v.norm_of_irreducible _ ((irreducible_localCompletion_iff K v x).mpr h))

theorem isUnit_iff_finitePlace_eq_one (x : v.valuationSubringAtPrime K) :
    IsUnit x ↔ FinitePlace.mk v (x : K) = 1 := by
  rw [← norm_localCompletion, ← isUnit_iff_norm_eq_one, isUnit_map_iff]

@[simp]
theorem card_residueField_completion :
    Nat.card (ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm :=
  (Nat.card_congr (residueFieldEquivOfCompletion K v).symm.toEquiv).trans v.card_residueField

instance finite_residueField_completion : Finite (ResidueField (v.adicCompletionIntegers K)) :=
  Finite.of_surjective _ (residueFieldEquivOfCompletion K v).surjective

end OAI.NumberTheory.FinitePrime

end
