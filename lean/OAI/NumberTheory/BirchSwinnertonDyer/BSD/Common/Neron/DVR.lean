module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Regular
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# DVR calculations for constructing Néron models

In particular, generic units on a smooth local scheme can be written as
units times powers (possibly negative) of a uniformizer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing
open scoped nonZeroDivisors

variable {R K A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Field K] [Algebra R K]
    [IsDomain R] [IsDiscreteValuationRing R]

variable (R) in
/-- Choice of uniformizer. -/
def uniformizer : R := (IsDiscreteValuationRing.exists_irreducible R).choose

variable (R A) in
/-- Image of the uniformizer. -/
def varpi : A := algebraMap R A (uniformizer R)

variable (R)

lemma irreducible_uniformizer : Irreducible (uniformizer R) :=
  (IsDiscreteValuationRing.exists_irreducible R).choose_spec

lemma uniformizer_mem : uniformizer R ∈ R⁰ :=
  mem_nonZeroDivisors_of_ne_zero (irreducible_uniformizer R).ne_zero

lemma varpi_self : varpi R R = uniformizer R := rfl

variable {R}

@[simp] lemma map_varpi (f : A →ₐ[R] B) : f (varpi R A) = varpi R B := f.commutes _

lemma algebraMap_varpi [Algebra A B] [IsScalarTower R A B] :
    algebraMap A B (varpi R A) = varpi R B :=
  map_varpi (alg R A B)

variable (R A)

lemma regular_varpi [Module.IsTorsionFree R A] : IsRegular (varpi R A) := by
  rw [← isLeftRegular_iff_isRegular]
  intro x y h
  exact Module.IsTorsionFree.isSMulRegular (isRegular_iff_mem_nonZeroDivisors.mpr (uniformizer_mem R))
    (by simpa only [Algebra.smul_def,varpi] using h)

lemma loc_varpi_iff (T : Type) [CommRing T] [Algebra A T] :
    IsLocalization.Away (varpi R A) T ↔ IsLocalization (den R A) T := by
  refine IsLocalization.iff_of_le_of_exists_dvd _ _ (Submonoid.powers_le.mpr
    ⟨_,uniformizer_mem R,rfl⟩) ?_
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.ne_zero hr) (irreducible_uniformizer R)
  refine ⟨_, ⟨n,rfl⟩, ?_⟩
  simpa only [varpi, ← map_pow] using map_dvd (algebraMap R A) hn.dvd

instance FF.loc_varpi : IsLocalization.Away (varpi R A) (FF R A) :=
  (loc_varpi_iff R A _).mpr inferInstance

variable (K) [IsFractionRing R K] in
lemma loc_uniformizer : IsLocalization.Away (uniformizer R) K := by
  have : den R R = R⁰ := by
    ext r
    exact ⟨by rintro ⟨x,h,rfl⟩; exact h, fun h => ⟨r,h,rfl⟩⟩
  exact (loc_varpi_iff R R K).mpr (by rw [this]; infer_instance)

variable (K) [IsFractionRing R K] in
lemma smooth_fraction : Algebra.Smooth R K :=
  letI := loc_uniformizer R K
  Algebra.Smooth.of_isLocalization_Away (uniformizer R)

open scoped TensorProduct

lemma map_maximalIdeal :
    (maximalIdeal R).map (algebraMap R A) = Ideal.span {varpi R A} := by
  rw [(irreducible_uniformizer R).maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rfl

section

variable [Algebra.FormallySmooth R A] [Algebra.EssFiniteType R A]

lemma regular_special : IsRegularRing (A ⧸ Ideal.span {varpi R A}) := by
  have := Regular.of_essSmooth (ResidueField R) (ResidueField R ⊗[R] A)
  rw [← map_maximalIdeal]
  exact IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.comm R (ResidueField R) A).toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (maximalIdeal R)).symm.toRingEquiv)

lemma prime_varpi [Module.IsTorsionFree R A] [IsLocalRing A] (h : ¬ IsUnit (varpi R A)) :
    Prime (varpi R A) := by
  let I := Ideal.span {varpi R A}
  have : I ≠ ⊤ := fun e => h (Ideal.span_singleton_eq_top.mp e)
  have := Ideal.Quotient.nontrivial_iff.mpr this
  have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [← Ideal.span_singleton_prime (regular_varpi R A).ne_zero,
    ← Ideal.Quotient.isDomain_iff_prime]
  have := regular_special R A
  exact Regular.domain' _

end

lemma prime_varpi_at [Algebra.Smooth R A] (q : Ideal A) [q.IsPrime]
    (h : ¬ IsUnit (varpi R (Localization.AtPrime q))) :
    Prime (varpi R (Localization.AtPrime q)) := by
  let := tf_at (R := R) q
  exact prime_varpi R _ h

variable {A}

omit [Algebra R A] in
lemma factor_power {p : A} (hp : IsRegular p) (hp' : ¬ IsUnit p → Prime p)
    {a b : A} {n : ℕ} (h : a*b = p^n) :
    ∃ (r : ℕ) (u : Aˣ), a = ↑u * p^r := by
  by_cases ha : IsUnit p
  · have : IsUnit a := isUnit_of_mul_isUnit_left (y := b) (h.symm ▸ ha.pow n)
    exact ⟨0,this.unit,by rw [pow_zero,mul_one]; rfl⟩
  induction n generalizing a b with
  | zero =>
    rw [pow_zero] at h
    have : IsUnit a := isUnit_of_mul_isUnit_left (y := b) (h.symm ▸ isUnit_one)
    exact ⟨0,this.unit,by rw [pow_zero,mul_one]; rfl⟩
  | succ n ih =>
    rw [pow_succ'] at h
    rcases (hp' ha).dvd_or_dvd (show p ∣ a*b from ⟨_,h⟩) with ⟨c,rfl⟩|⟨c,rfl⟩
    · rw [mul_assoc] at h
      obtain ⟨r,u,rfl⟩ := ih (hp.left h)
      exact ⟨r+1,u,by rw [pow_succ', mul_left_comm]⟩
    · rw [mul_left_comm] at h
      exact ih (hp.left h)

namespace FF

variable (A)

abbrev integral : Aˣ →* (FF R A)ˣ :=
  Units.map (algebraMap A (FF R A))

def scale : (FF R A)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (varpi R A)).unit

abbrev mapUnit {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) : (FF R A)ˣ →* (FF R B)ˣ :=
  Units.map (map f)

variable {R A}

lemma map_scale (f : A →ₐ[R] B) :
    mapUnit R f (scale R A) = scale R B := by
  apply Units.ext
  change map f (toFF R A (varpi R A)) = _
  rw [map_toFF, map_varpi]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma map_integral (f : A →ₐ[R] B) (u : Aˣ) :
    mapUnit R f (integral R A u) = integral R B (Units.map f u) :=
  Units.ext (map_toFF _ _)

lemma scale_integral (h : IsUnit (varpi R A)) : integral R A h.unit = scale R A :=
  Units.ext rfl

variable [Module.IsTorsionFree R A]

lemma factor (h : ¬ IsUnit (varpi R A) → Prime (varpi R A)) (x : (FF R A)ˣ) :
    ∃ (k : ℤ) (u : Aˣ), x = integral R A u * scale R A ^ k := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (varpi R A) (x : FF R A)
  obtain ⟨m,b,hb⟩ := IsLocalization.Away.surj (varpi R A) (↑x⁻¹ : FF R A)
  have hab : a*b = (varpi R A)^(n+m) := by
    apply toFF_injective (R := R)
    change algebraMap A (FF R A) _ = algebraMap A (FF R A) _
    rw [map_mul, map_pow, ← ha, ← hb, pow_add,
      mul_mul_mul_comm, x.mul_inv, one_mul]
  obtain ⟨r,u,rfl⟩ := factor_power (regular_varpi R A) h hab
  refine ⟨r-n,u,?_⟩
  rw [zpow_sub,zpow_natCast,zpow_natCast,← mul_assoc]
  apply (eq_mul_inv_iff_mul_eq).mpr
  rw [map_mul,map_pow] at ha
  exact Units.ext ha

private lemma scale_nat (h : ¬ IsUnit (varpi R A)) (n : ℕ) (u : Aˣ)
    (e : scale R A ^ n = integral R A u) : n = 0 := by
  have he := congrArg Units.val e
  change (toFF R A (varpi R A))^n = toFF R A (u : A) at he
  rw [← map_pow] at he
  have : IsUnit (varpi R A ^ n) := (toFF_injective he).symm ▸ u.isUnit
  cases n with
  | zero => rfl
  | succ n =>
    rw [pow_succ'] at this
    exact (h (isUnit_of_mul_isUnit_left this)).elim

lemma scale_zpow (h : ¬ IsUnit (varpi R A)) (k : ℤ) (u : Aˣ)
    (e : scale R A ^ k = integral R A u) : k = 0 := by
  cases k with
  | ofNat n => exact congrArg Int.ofNat (scale_nat h n u e)
  | negSucc n =>
    exact False.elim ((Nat.succ_ne_zero n) (scale_nat h (n+1) u⁻¹ (by
      rw [map_inv, ← e, zpow_negSucc, inv_inv])))

lemma integral_of_map (h : ¬ IsUnit (varpi R A) → Prime (varpi R A))
    [Module.IsTorsionFree R B] (f : A →ₐ[R] B) [IsLocalHom f]
    (x : (FF R A)ˣ) (u : Bˣ) (hu : mapUnit R f x = integral R B u) :
    ∃ v, x = integral R A v := by
  obtain ⟨k,v,rfl⟩ := factor h x
  by_cases e : IsUnit (varpi R A)
  · exact ⟨v * e.unit ^ k, by rw [map_mul,map_zpow,scale_integral]⟩
  have hn : ¬ IsUnit (varpi R B) := by
    rw [← map_varpi f, isUnit_map_iff]
    exact e
  rw [map_mul, map_integral, map_zpow, map_scale] at hu
  have hk := scale_zpow hn k ((Units.map f v)⁻¹ * u) (by
    rw [map_mul, map_inv, ← hu, inv_mul_cancel_left])
  exact ⟨v, by rw [hk,zpow_zero,mul_one]⟩

end FF

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
