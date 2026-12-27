module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Minimal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Node
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
The Mathlib local Euler factors over ℚ are computed from point counts of
a minimal equation reduced over 𝔽ₚ, including at bad primes.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open WeierstrassCurve Polynomial
open scoped Classical

/-- Count polynomial. -/
@[expose] def count {F : Type} [Field F] (W : WeierstrassCurve F) : ℤ[X] :=
  let q := (Nat.card F : ℤ)
  let N := (Nat.card W.toAffine.Point : ℤ)
  if W.Δ ≠ 0 then
    1 - C (q+1-N) * X + C q * X^2
  else
    1 - C (q-N) * X

theorem count_coeff {F : Type} [Field F] (W : WeierstrassCurve F) :
    (count W).coeff 0 = 1 := by
  simp only [count]
  split <;> simp

section Local
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve K)

private theorem mult [W.IsMinimal R] (h : (W.reduction R).Δ = 0) :
    W.HasMultiplicativeReduction R ↔ (W.reduction R).c₄ ≠ 0 := by
  have e (x : R) : valuation K (maximalIdeal R) (algebraMap R K x) < 1 ↔
      IsLocalRing.residue R x = 0 :=
    (valuation_lt_one_iff_mem _ _).trans (IsLocalRing.residue_eq_zero_iff x).symm
  rw [reduction, map_Δ, ← e, integralModel_Δ_eq] at h
  rw [reduction, map_c₄, ne_eq, ← e, not_lt]
  have l : valuation K (maximalIdeal R) (algebraMap R K (W.integralModel R).c₄) ≤ 1 :=
    valuation_le_one _ _
  rw [l.ge_iff_eq, integralModel_c₄_eq]
  exact ⟨fun a => a.multiplicativeReduction, fun b => ⟨h,b⟩⟩

private theorem split [W.IsMinimal R] :
    W.HasSplitMultiplicativeReduction R ↔
      W.HasMultiplicativeReduction R ∧ (Singular.test (W.reduction R)).Splits := by
  have e : (Singular.test (W.integralModel R)).map (IsLocalRing.residue R) =
      Singular.test (W.reduction R) := by
    simp [Singular.test,reduction,map_ofNat]
  rw [← e]
  exact ⟨fun a => ⟨a.toHasMultiplicativeReduction,a.splitMultiplicativeReduction⟩,
    fun ⟨a,b⟩ => ⟨b⟩⟩

theorem localPolynomial_count [Finite (IsLocalRing.ResidueField R)] :
    W.localPolynomial R = count ((W.minimal R).reduction R) := by
  simp only [localPolynomial, count, hasGoodReduction_iff_isElliptic_reduction R,
    isElliptic_iff, isUnit_iff_ne_zero, split R]
  split
  · rfl
  rename_i h
  replace h := not_not.mp h
  simp only [mult R _ h]
  generalize hw : (W.minimal R).reduction R = w at h ⊢
  obtain ⟨x,y,n⟩ := Singular.exists_of_bad h
  have a : (Nat.card (IsLocalRing.ResidueField R) : ℤ) - Nat.card w.toAffine.Point =
      Nat.card {m // Singular.tangent w x m = 0} - 1 := by
    have := n.card_points
    omega
  rw [a]
  by_cases hc : w.c₄ = 0
  · simp [hc, n.card_additive hc]
  simp only [hc, ne_eq, not_false_eq_true, true_and, ↓reduceIte, n.splits_iff hc]
  split
  · rename_i hm
    rw [n.card_multiplicative hc hm]
    norm_num
  · rename_i hm
    have : IsEmpty {m // Singular.tangent w x m = 0} := ⟨fun ⟨m,h⟩ => hm ⟨m,h⟩⟩
    simp

end Local

open IsLocalRing

theorem count_map {F k : Type} [Field F] [Field k] (W : WeierstrassCurve F)
    (e : F ≃+* k) : count W = count (W.map (e : F →+* k)) := by
  let i := (e : F →+* k)
  let P : W.toAffine.Point ≃ (W.map (e : F →+* k)).toAffine.Point :=
    W.toAffine.nonsingularPointEquiv.trans <|
      Equiv.trans (Equiv.optionCongr
        ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
          fun _ => (W.toAffine.map_nonsingular i.injective _ _).symm))
        (W.map (e : F →+* k)).toAffine.nonsingularPointEquiv.symm
  unfold count
  rw [Nat.card_congr P, Nat.card_congr e.toEquiv, map_Δ]
  simp only [_root_.map_ne_zero]

/-- The count polynomial comes from the reduction of a minimal equation. -/
@[expose] def FromReduction (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (P : ℤ[X]) : Prop :=
  ∃ V : WeierstrassCurve R, ∃ c : VariableChange K, V.baseChange K = c • W ∧
    (V.baseChange K).IsMinimal R ∧ P = count (V.map (residue R))

private theorem fromReduction_iso
    {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Finite (ResidueField S)]
    {K L : Type} [Field K] [Field L]
    [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (hij : ∀ x, j (algebraMap R K x) = algebraMap S L (i x))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    FromReduction S (W.map (j : K →+* L)) (W.localPolynomial R) := by
  let k := ResidueField.mapEquiv i
  have : Finite (ResidueField R) := Finite.of_equiv _ k.symm.toEquiv
  let M := W.minimal R
  let V := M.integralModel R
  have e : (V.map (i : R →+* S)).baseChange L = M.map (j : K →+* L) := by
    calc
      _ = (V.baseChange K).map (j : K →+* L) := congrArg V.map
        (show (algebraMap S L).comp i = (j : K →+* L).comp (algebraMap R K) from
          (RingHom.ext hij).symm)
      _ = _ := by rw [show V.baseChange K = M from baseChange_integralModel_eq _ _]
  refine ⟨V.map i, ((W.exists_isMinimal R).choose).map j, ?_, ?_, ?_⟩
  · rw [e, map_variableChange]; rfl
  · rw [e]
    have : M.IsElliptic := by unfold M minimal; infer_instance
    exact minimal_map M i j hij inferInstance
  · rw [localPolynomial_count, count_map _ k]
    have h : (k : ResidueField R →+* ResidueField S).comp (residue R) = (residue S).comp i :=
      RingHom.ext (ResidueField.map_residue _)
    exact congrArg count (congrArg V.map h)

section Rat

open NumberField IsDedekindDomain

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

private abbrev place : Nat.Primes ≃ HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm

variable (W : WeierstrassCurve ℚ) (p : Nat.Primes)

/-- The polynomial in Mathlib's local Euler factor. -/
def factor : ℤ[X] :=
  (W.baseChange ((place p).adicCompletion ℚ)).localPolynomial
    ((place p).adicCompletionIntegers ℚ)

private abbrev i :=
  (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv

private theorem card_residue :
    Nat.card (ResidueField ((place p).adicCompletionIntegers ℚ)) = p.val :=
  (Nat.card_congr ((ResidueField.mapEquiv (i p)).trans PadicInt.residueField).toEquiv).trans
    (Nat.card_zmod _)

private theorem fromCompletion [W.IsElliptic]
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
    {K : Type} [Field K] [TopologicalSpace K] [Algebra ℚ K] [Algebra R K] [IsFractionRing R K]
    (u : ℤ_[p] ≃A[ℤ] R) (v : ℚ_[p] ≃A[ℚ] K)
    (hu : ∀ x, (u.symm x : ℚ_[p]) = v.symm (algebraMap R K x)) :
    FromReduction ℤ_[p] (W.baseChange ℚ_[p]) ((W.baseChange K).localPolynomial R) := by
  let j := v.symm.toAlgEquiv.toRingEquiv
  have h : (W.baseChange K).map (j : K →+* ℚ_[p]) = W.baseChange ℚ_[p] :=
    congrArg W.map (show (j : K →+* ℚ_[p]).comp (algebraMap ℚ K) = algebraMap ℚ ℚ_[p] from
      Subsingleton.elim _ _)
  have : Finite (ResidueField ℤ_[p]) := Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  have : (W.baseChange K).IsElliptic := by unfold baseChange; infer_instance
  rw [← h]
  exact fromReduction_iso u.symm.toAlgEquiv.toRingEquiv j (fun x => (hu x).symm) _

theorem factor_fromReduction [W.IsElliptic] :
    FromReduction ℤ_[p] (W.baseChange ℚ_[p]) (factor W p) := by
  exact fromCompletion W p (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p)
    (Padic.adicCompletionEquiv (𝓞 ℚ) p)
    (PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) p)

open ArithmeticFunction

theorem lfunction_eq :
    W.LFunction = eulerProduct (fun p : Nat.Primes =>
      ofPowerSeries p.val (PowerSeries.invOfUnit (factor W p) 1)) := by
  let : UniformSpace (ArithmeticFunction ℤ) := uniformSpace
  unfold LFunction eulerProduct
  rw [← place.tprod_eq]
  refine tprod_congr fun p => ?_
  rw [localEulerFactor, card_residue]
  rfl


theorem multiplicative : IsMultiplicative W.LFunction := by
  rw [lfunction_eq]
  exact isMultiplicative_eulerProduct _ fun p =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ p.prop.isPrimePow _ (by simp)

variable {R : Type} [CommSemiring R]

private def pSeries (f : ArithmeticFunction R) :=
  PowerSeries.mk fun n => f (p.val^n)

private theorem pSeries_coeff (f : ArithmeticFunction R) (n : ℕ) :
    PowerSeries.coeff n (pSeries p f) = f (p.val^n) := PowerSeries.coeff_mk _ _

/-- Projection onto prime-power coefficients. -/
def localSeries : ArithmeticFunction R →* PowerSeries R where
  toFun := pSeries p
  map_one' := by
    ext n
    rw [pSeries_coeff, PowerSeries.coeff_one, one_apply]
    simp [p.prop.ne_one]
  map_mul' f g := by
    ext n
    rw [pSeries_coeff, mul_apply, PowerSeries.coeff_mul]
    have := Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow p.prop.one_lt n
    rw [← this.antisymm ?_, Finset.sum_map]
    · simp [pSeries_coeff]
    rintro ⟨a,b⟩ h
    obtain ⟨e,_⟩ := Nat.mem_divisorsAntidiagonal.mp h
    change a*b=_ at e
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow p.prop).mp (show a ∣ p.val^n from ⟨_,e.symm⟩)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow p.prop).mp (show b ∣ p.val^n by rw [← e]; simp)
    rw [← pow_add, Nat.pow_right_inj p.prop.one_lt] at e
    exact Finset.mem_map.mpr ⟨(i,j),Finset.mem_antidiagonal.mpr e,rfl⟩

theorem localSeries_coeff (f : ArithmeticFunction R) (n : ℕ) :
    PowerSeries.coeff n (localSeries p f) = f (p.val^n) := pSeries_coeff ..

open Filter in
private theorem localSeries_product (f : Nat.Primes → PowerSeries R)
    (hf : ∀ q, (f q).constantCoeff = 1) :
    localSeries p (eulerProduct (fun q => ofPowerSeries q.val (f q))) = f p := by
  have : Northcott (fun q : Nat.Primes => q.val) :=
    ⟨fun n => (Set.finite_Iic n).preimage Subtype.val_injective.injOn⟩
  ext n
  obtain ⟨s,h,hs⟩ := ((tendsTo_eulerProduct_ofPowerSeries
    (fun q : Nat.Primes => q.val) f hf (p.val^n)).and (eventually_finset_mem_atTop p)).exists
  rw [localSeries_coeff, ← h, ← localSeries_coeff, map_prod, Finset.prod_eq_single_of_mem p hs]
  · rw [localSeries_coeff, ofPowerSeries_apply_pow p.prop.one_lt]
  intro q _ hq
  ext i
  rw [localSeries_coeff, PowerSeries.coeff_one]
  by_cases hi : i = 0
  · simp [hi,hf]
  rw [ofPowerSeries_apply q.prop.one_lt, Function.extend_apply']
  · simp [hi]
  rintro ⟨j,e⟩
  have : p.val ∣ q.val^j := by rw [e]; exact dvd_pow_self _ hi
  exact hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp
    (p.prop.dvd_of_dvd_pow this)).symm)

theorem factor_coeff [W.IsElliptic] : (factor W p).coeff 0 = 1 := by
  obtain ⟨_,_,_,_,e⟩ := factor_fromReduction W p
  rw [e,count_coeff]

theorem localSeries_inv [W.IsElliptic] :
    (factor W p : PowerSeries ℤ) * localSeries p W.LFunction = 1 := by
  rw [lfunction_eq, localSeries_product]
  · apply PowerSeries.mul_invOfUnit
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, factor_coeff]
    rfl
  · simp

end Rat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
