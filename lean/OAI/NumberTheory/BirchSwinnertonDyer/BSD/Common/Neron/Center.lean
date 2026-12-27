module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.DVR
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Centers

The generic points of the special fiber of an algebra over a DVR.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing
open scoped TensorProduct

section

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]

section Local

/-- Preimage of a closed point. -/
abbrev center [IsLocalRing B] (f : A →ₐ[R] B) : Ideal A :=
  Ideal.comap f.toRingHom (maximalIdeal B)

variable [IsLocalRing B]

lemma mem_center (f : A →ₐ[R] B) (a : A) :
    a ∈ center f ↔ ¬ IsUnit (f a) := Iff.rfl

lemma center_comp [IsLocalRing C] (f : A →ₐ[R] B) (g : B →ₐ[R] C)
    [IsLocalHom g] : center (g.comp f) = center f := by
  ext
  rw [mem_center, AlgHom.comp_apply, isUnit_map_iff, mem_center]

lemma isLocalHom_of_center [IsLocalRing A] {f : A →ₐ[R] B}
    (h : center f = maximalIdeal A) : IsLocalHom f := by
  constructor
  intro a ha
  by_contra hn
  have : a ∈ center f := h.symm ▸ (show a ∈ maximalIdeal A from hn)
  exact ((mem_center _ _).mp this) ha

variable (p : Ideal A) [p.IsPrime]

variable (R) in
lemma center_at : center (alg R A (Localization.AtPrime p)) = p :=
  IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p

lemma center_units (f : A →ₐ[R] B) (h : center f = p)
    (a : p.primeCompl) : IsUnit (f a) := by
  by_contra hn
  exact a.prop (h ▸ (show (a : A) ∈ center f from hn))

def atLift (f : A →ₐ[R] B) (h : center f = p) :
    Localization.AtPrime p →ₐ[R] B :=
  IsLocalization.liftAlgHom (center_units p f h)

lemma atLift_comp (f : A →ₐ[R] B) (h : center f = p) :
    (atLift p f h).comp (alg R A _) = f :=
  AlgHom.ext (IsLocalization.lift_eq (S := Localization.AtPrime p) (center_units p f h))

instance (f : A →ₐ[R] B) (h : center f = p) :
    IsLocalHom (atLift p f h) := by
  apply isLocalHom_of_center
  apply (IsLocalization.orderEmbedding p.primeCompl _).injective
  change center ((atLift p f h).comp (alg R A _)) = center (alg R A (Localization.AtPrime p))
  rw [atLift_comp, center_at, h]

end Local

section Flat

variable (R A B)

lemma alg_flat [Algebra A B] [IsScalarTower R A B] [Module.Flat A B] :
    (alg R A B).toRingHom.Flat :=
  RingHom.flat_algebraMap_iff.mpr inferInstance

lemma fst_flat [Module.Flat R B] : (fst R A B).toRingHom.Flat :=
  alg_flat ..

lemma snd_flat [Module.Flat R A] : (snd R A B).toRingHom.Flat := by
  unfold snd
  rw [← Algebra.TensorProduct.comm_comp_includeLeft]
  exact (fst_flat R B A).comp (RingHom.Flat.of_bijective
    (Algebra.TensorProduct.comm R B A).bijective)

end Flat

variable [IsDomain R] [IsDiscreteValuationRing R]

variable (R) in
/-- The ideal lies over the special point and is generic there. -/
def IsCenter (p : Ideal A) : Prop :=
  p ∈ (Ideal.span {varpi R A}).minimalPrimes

namespace IsCenter

lemma prime {p : Ideal A} (h : IsCenter R p) : p.IsPrime := h.1.1

lemma contains {p : Ideal A} (h : IsCenter R p) : varpi R A ∈ p :=
  (Ideal.span_singleton_le_iff_mem p).mp h.1.2

lemma of_prime (h : Prime (varpi R A)) : IsCenter R (Ideal.span {varpi R A}) :=
  ⟨⟨(Ideal.span_singleton_prime h.ne_zero).mpr h, le_rfl⟩, fun _ h' _ => h'.2⟩

lemma mem_comap {p : Ideal B} (f : A →ₐ[R] B) :
    Ideal.span {varpi R A} ≤ p.comap f.toRingHom ↔ Ideal.span {varpi R B} ≤ p := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
  change f (varpi R A) ∈ p ↔ _
  rw [map_varpi]

lemma comap {Q : Ideal B} (h : IsCenter R Q) (f : A →ₐ[R] B) (hf : f.toRingHom.Flat) :
    IsCenter R (Q.comap f.toRingHom) := by
  let := f.toRingHom.toAlgebra
  have : Module.Flat A B := hf
  have := h.prime
  refine ⟨⟨inferInstance,(mem_comap f).mpr h.1.2⟩, ?_⟩
  rintro p ⟨hp,hle⟩ hle'
  obtain ⟨P,hPQ,hP,hpP⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := Q.under A) Q hle'
  have : p = P.under A := Ideal.LiesOver.over
  rw [this] at hle ⊢
  exact Ideal.comap_mono (h.2 ⟨hP,(mem_comap f).mp hle⟩ hPQ)

end IsCenter

/-- Centered test map. -/
def Centered [IsLocalRing B] (f : A →ₐ[R] B) : Prop :=
  IsCenter R (center f)

namespace Centered

variable [IsLocalRing C]

lemma comp_iff [IsLocalRing B] (f : A →ₐ[R] B) (g : B →ₐ[R] C) [IsLocalHom g] :
    Centered (g.comp f) ↔ Centered f := by
  rw [Centered, center_comp]; rfl

lemma comp {g : B →ₐ[R] C} (h : Centered g) (f : A →ₐ[R] B)
    (hf : f.toRingHom.Flat) : Centered (g.comp f) :=
  IsCenter.comap h f hf

lemma fst [Module.Flat R B] {a : A →ₐ[R] C} {b : B →ₐ[R] C}
    (h : Centered (pair a b)) : Centered a := by
  simpa only [pair_fst] using h.comp _ (fst_flat ..)

lemma snd [Module.Flat R A] {a : A →ₐ[R] C} {b : B →ₐ[R] C}
    (h : Centered (pair a b)) : Centered b := by
  simpa only [pair_snd] using h.comp _ (snd_flat ..)

lemma loc {p : Ideal A} [p.IsPrime] (hp : IsCenter R p) :
    Centered (alg R A (Localization.AtPrime p)) := by
  rwa [Centered, center_at]

end Centered

lemma varpi_at_unit_iff (p : Ideal A) [p.IsPrime] :
    IsUnit (varpi R (Localization.AtPrime p)) ↔ varpi R A ∉ p := by
  have := mem_center (alg R A (Localization.AtPrime p)) (varpi R A)
  rw [map_varpi, center_at] at this
  exact not_not.symm.trans (not_congr this.symm)

section

variable [Algebra.Smooth R A] {p : Ideal A} [p.IsPrime]

include R

variable (R p) in
lemma regular_at : IsRegularRing (Localization.AtPrime p) :=
  Regular.of_essSmooth R _

variable (R p) in
lemma domain_at : IsDomain (Localization.AtPrime p) :=
  letI := regular_at R p
  Regular.domain' _

namespace IsCenter

lemma prime_at (hp : IsCenter R p) :
    Prime (varpi R (Localization.AtPrime p)) :=
  prime_varpi_at R A p (fun e => (varpi_at_unit_iff p).mp e hp.contains)

lemma maximal_at (hp : IsCenter R p) :
    maximalIdeal (Localization.AtPrime p) = Ideal.span {varpi R (Localization.AtPrime p)} := by
  have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
    (Localization.AtPrime p) p _ hp
  rw [Ideal.map_span, Set.image_singleton, algebraMap_varpi,
    ((Ideal.span_singleton_prime hp.prime_at.ne_zero).mpr hp.prime_at).radical] at h
  rw [h, IsLocalization.AtPrime.map_eq_maximalIdeal]

lemma dvr_at [IsDomain (Localization.AtPrime p)] (hp : IsCenter R p) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hn : ¬ IsField (Localization.AtPrime p) := by
    rw [isField_iff_maximalIdeal_eq, hp.maximal_at, Ideal.span_singleton_eq_bot]
    exact hp.prime_at.ne_zero
  have := regular_at R p
  apply ((IsDiscreteValuationRing.TFAE _ hn).out 1 5).mpr
  exact ⟨⟨_,hp.maximal_at⟩⟩

end IsCenter

end

/-- A nonunit is detected either at a prime in the generic fibre or at a center. -/
lemma exists_prime_over_nonunit [Module.IsTorsionFree R A]
    (h : ¬ IsUnit (varpi R A) → Prime (varpi R A)) (a : A) (ha : ¬ IsUnit a) :
    ∃ p : Ideal A, p.IsPrime ∧ a ∈ p ∧ (varpi R A ∉ p ∨ IsCenter R p) := by
  by_cases e : varpi R A ∈ (Ideal.span {a}).radical
  · obtain ⟨n,hn⟩ := e
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hn
    obtain ⟨r,u,rfl⟩ := factor_power (regular_varpi R A) h hb.symm
    cases r with
    | zero => rw [pow_zero,mul_one] at ha; exact (ha u.isUnit).elim
    | succ r =>
      have hp := IsCenter.of_prime (h (fun e => ha (u.isUnit.mul (e.pow _))))
      exact ⟨_,hp.prime,Ideal.mem_span_singleton.mpr
        (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero r)) _),.inr hp⟩
  · rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at e
    push Not at e
    obtain ⟨p,⟨hle,hp⟩,hπ⟩ := e
    exact ⟨p,hp,(Ideal.span_singleton_le_iff_mem p).mp hle,.inl hπ⟩

end

section Purity

variable {R A W : Type} [CommRing R] [CommRing A] [CommRing W]
    [Algebra R A] [Algebra R W]

open IsFractionRing

omit [Algebra R A] in
private lemma den_notMem [IsDomain A] [UniqueFactorizationMonoid A]
    (p : Ideal A) [p.IsPrime]
    (f : Localization.AtPrime p →ₐ[A] FractionRing A) (x : Localization.AtPrime p) :
    (IsFractionRing.den A (f x) : A) ∉ p := by
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj p.primeCompl x
  dsimp at hab
  apply_fun f at hab
  rw [map_mul, f.commutes, f.commutes] at hab
  have h : (IsFractionRing.den A (f x) : A) ∣ b := by
    apply (num_den_reduced A (f x)).symm.dvd_of_dvd_mul_left
    refine ⟨a, IsFractionRing.injective A (FractionRing A) ?_⟩
    rw [map_mul, map_mul, ← (num_mul_den_eq_num_iff_eq.mpr rfl),
      mul_comm (f x), mul_assoc, hab]
  exact fun hd => b.2 (Ideal.mem_of_dvd p h hd)

omit [Algebra R A] in
private def toFrac [IsDomain A] (p : Ideal A) [p.IsPrime] :
    Localization.AtPrime p →ₐ[A] FractionRing A :=
  IsLocalization.liftAlgHom (f := alg A A (FractionRing A))
    (fun x : p.primeCompl => IsLocalization.map_units (FractionRing A)
      (⟨x, p.primeCompl_le_nonZeroDivisors x.2⟩ : nonZeroDivisors A))

namespace J

variable {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] {G : GS K} [G.Separated]
    {B : Type} [CommRing B] [Algebra R B] [Module.IsTorsionFree R B]

lemma map_inj (i : A →ₐ[R] B) (hi : Function.Injective i) :
    Function.Injective (J.map i : J R G A →+ J R G B) :=
  fun _ _ h => eq_of_joint (fun _ : Unit => i) (fun _ _ h => hi (h ())) (fun _ => h)

lemma fits_of_mem {w : J R G W} {x : J R G A}
    (i : A →ₐ[R] B) (hi : Function.Injective i)
    (f : W →ₐ[R] B) (hf : map f w = map i x) (h : ∀ z, f z ∈ i.range) : x.Fits w := by
  let e := AlgEquiv.ofInjective i hi
  let f' := f.codRestrict i.range h
  let g := e.symm.toAlgHom.comp f'
  have hg : i.comp g = f :=
    AlgHom.ext fun z => congrArg Subtype.val (e.apply_symm_apply (f' z))
  exact ⟨g, map_inj i hi (by rw [← map_comp, hg, hf])⟩

variable [IsDomain A] [UniqueFactorizationMonoid A] [Module.IsTorsionFree R A]

/-- If a probe fits a thin chart on a set of primes detecting all nonunits,
then it fits the chart. Here the source ring is factorial; a coordinate
over its fraction field cannot have denominator with a pole. -/
lemma Thin.fits_of_nonunit {w : J R G W} (hw : w.Thin) {x : J R G A}
    (h : ∀ a : A, ¬ IsUnit a → ∃ (p : Ideal A) (_ : p.IsPrime), a ∈ p ∧
      (x.extend (Localization.AtPrime p)).Fits w) : x.Fits w := by
  have : Module.IsTorsionFree R (FractionRing A) := tf_localization _
  have aux (p : Ideal A) [p.IsPrime] (g : W →ₐ[R] Localization.AtPrime p)
      (hg : map g w = map (alg R A _) x) :
      map (((toFrac p).restrictScalars R).comp g) w = map (alg R A _) x := by
    rw [map_comp,hg, ← map_comp, over_res]
  have : (x.extend (FractionRing A)).Fits w := by
    obtain ⟨p,hp,_,g,hg⟩ := h 0 not_isUnit_zero
    exact ⟨_,aux p g hg⟩
  obtain ⟨f,hf⟩ := this
  refine fits_of_mem _ (IsFractionRing.injective A (FractionRing A)) f hf ?_
  intro z
  change IsLocalization.IsInteger A (f z)
  apply isInteger_of_isUnit_den
  by_contra hn
  obtain ⟨p,hp,hd,g,hg⟩ := h _ hn
  rw [hw (hf.trans (aux p g hg).symm)] at hd
  exact den_notMem p (toFrac p) (g z) hd

end J

end Purity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
