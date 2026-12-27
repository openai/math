module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Inverting p

`InvertP p R` as an opaque type with canonical algebra structures
over R and (for ℤ_p-algebras R) over ℤ_p and ℚ_p.

**Warning**: don't use with R definitionally ℚ_p. Then there is
a diamond (lifting the ℚ_p scalars vs original scalars).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

section
universe u

private structure InvPackage (p : Nat.Primes) (R : Type u) [CommRing R] where
  T : Type u
  [ring : CommRing T]
  [alg : Algebra R T]
  [loc : IsLocalization.Away (p : R) T]

private opaque invPackage (p : Nat.Primes) (R : Type u) [CommRing R] :
    InvPackage p R := { T := Localization.Away (p : R) }

end
variable (p : Nat.Primes) {R S : Type*} [CommRing R] [CommRing S]

def InvertP (p : Nat.Primes) (R : Type*) [CommRing R] : Type _ :=
  (invPackage p R).T

namespace InvertP

@[no_expose] instance : CommRing (InvertP p R) :=
  (invPackage p R).ring

@[no_expose] instance : Algebra R (InvertP p R) :=
  (invPackage p R).alg

instance : IsLocalization.Away (p : R) (InvertP p R) :=
  (invPackage p R).loc

lemma isUnit_p (R : Type*) [CommRing R] : IsUnit (p : InvertP p R) := by
  rw [← map_natCast (algebraMap R _)]
  exact IsLocalization.Away.algebraMap_isUnit _

lemma clear (x : InvertP p R) : ∃ (n : ℕ) (a : R),
    (p : InvertP p R)^n * x = algebraMap _ _ a := by
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj (p : R) x
  rw [map_natCast, mul_comm] at h
  exact ⟨n,a,h⟩

lemma eq_iff (a b : R) :
    algebraMap R (InvertP p R) a = algebraMap R (InvertP p R) b ↔
      ∃ n : ℕ, (p : R)^n * a = (p : R)^n * b := by
  refine ⟨IsLocalization.Away.exists_of_eq _, ?_⟩
  rintro ⟨n,h⟩
  apply ((isUnit_p p R).pow n).mul_left_cancel
  rw [← map_natCast (algebraMap R _), ← map_pow, ← map_mul, ← map_mul, h]

lemma injective (hp : IsRegular (p : R)) :
    Function.Injective (algebraMap R (InvertP p R)) := by
  intro a b h
  obtain ⟨n,hn⟩ := (eq_iff _ _ _).mp h
  exact (hp.pow n).left hn

def lift (f : R →+* S) (hp : IsUnit (p : S)) : InvertP p R →+* S :=
  IsLocalization.Away.lift (p : R) (g := f) (by rwa [map_natCast])

@[simp] lemma lift_algebraMap (f : R →+* S) (hp : IsUnit (p : S)) (x : R) :
    lift p f hp (algebraMap _ _ x) = f x :=
  IsLocalization.Away.lift_eq _ _ x

lemma ext (f g : InvertP p R →+* S)
    (h : ∀ x : R, f (algebraMap _ _ x) = g (algebraMap _ _ x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : R)) (RingHom.ext h)

lemma lift_injective (f : R →+* S) (hp : IsUnit (p : S)) (hf : Function.Injective f) :
    Function.Injective (lift p f hp) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n,a,h⟩ := clear p x
  have ha : a = 0 := hf (by rw [map_zero, ← lift_algebraMap p f hp, ← h, map_mul, hx, mul_zero])
  exact ((isUnit_p p R).pow n).mul_left_cancel (by rw [h, ha, map_zero, mul_zero])

def map (f : R →+* S) : InvertP p R →+* InvertP p S :=
  lift p ((algebraMap _ _).comp f) (isUnit_p p S)

@[simp] lemma map_algebraMap (f : R →+* S) (x : R) :
    map p f (algebraMap _ _ x) = algebraMap _ _ (f x) :=
  lift_algebraMap _ _ _ _

lemma map_id (R : Type*) [CommRing R] : map p (RingHom.id R) = RingHom.id _ :=
  ext p _ _ (fun _ => map_algebraMap _ _ _)

lemma map_comp {T : Type*} [CommRing T] (g : S →+* T) (f : R →+* S) :
    map p (g.comp f) = (map p g).comp (map p f) :=
  ext p _ _ (by simp)

lemma map_injective (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (map p f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n,a,h⟩ := clear p x
  obtain ⟨m,hm⟩ := (eq_iff p (f a) 0).mp
    (by rw [← map_algebraMap, ← h, map_mul, hx, map_zero, mul_zero])
  apply ((isUnit_p p R).pow n).mul_left_cancel
  rw [h, mul_zero, ← map_zero (algebraMap R _), eq_iff]
  exact ⟨m, hf (by rw [map_mul, map_mul, map_pow, map_natCast, map_zero, hm])⟩

lemma map_surjective (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (map p f) := by
  intro y
  obtain ⟨n,b,h⟩ := clear p y
  obtain ⟨a,rfl⟩ := hf b
  obtain ⟨x,hx⟩ := ((isUnit_p p R).pow n).dvd (a := algebraMap _ _ a)
  refine ⟨x, ((isUnit_p p S).pow n).mul_left_cancel ?_⟩
  rw [h, ← map_algebraMap, hx, map_mul, map_pow, map_natCast]

instance [IsDomain R] [NeZero (p : R)] : IsDomain (InvertP p R) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (M := Submonoid.powers (p : R))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (NeZero.ne _))
end InvertP

section Qp

variable (p : ℕ) [Fact p.Prime]

instance : ContinuousSMul ℤ_[p] ℚ_[p] where
  continuous_smul :=
    have hc : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
    (hc.comp continuous_fst).mul continuous_snd

instance : IsLocalization.Away (p : ℤ_[p]) ℚ_[p] := by
  apply IsLocalization.Away.mk
  · rw [map_natCast]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  · intro x
    by_cases hx : x = 0
    · exact ⟨0, 0, by simp [hx]⟩
    have hx := norm_pos_iff.mpr hx
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hx)
      (Padic.norm_p_lt_one (p := p))
    have h : ‖x * (p : ℚ_[p])^n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, mul_comm]
      exact ((lt_div_iff₀ hx).mp hn).le
    exact ⟨n, ⟨_,h⟩, by rw [map_natCast]; rfl⟩
  · intro a b h
    exact ⟨0, by rw [show a = b from Subtype.ext h]⟩

lemma qp_ext (f g : ℚ_[p] →+* S)
    (h : ∀ x : ℤ_[p], f (algebraMap _ _ x) = g (algebraMap _ _ x)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : ℤ_[p])) (RingHom.ext h)

lemma commutes_qp [Algebra ℤ_[p] R] [Algebra ℚ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
    [Algebra ℤ_[p] S] [Algebra ℚ_[p] S] [IsScalarTower ℤ_[p] ℚ_[p] S]
    (f : R →+* S) (h : ∀ x : ℤ_[p], f (algebraMap _ _ x) = algebraMap _ _ x)
    (x : ℚ_[p]) : f (algebraMap _ _ x) = algebraMap _ _ x := by
  refine DFunLike.congr_fun (qp_ext p (f.comp (algebraMap _ _)) (algebraMap _ _) ?_) x
  intro a
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, h]

end Qp

namespace InvertP

variable [Algebra ℤ_[p] R]

instance (priority := 800) : Algebra ℤ_[p] (InvertP p R) :=
  Algebra.compHom _ (algebraMap _ R)

instance : IsScalarTower ℤ_[p] R (InvertP p R) :=
  .of_algebraMap_eq (fun _ => rfl)

@[no_expose] instance (priority := 800) : Algebra ℚ_[p] (InvertP p R) :=
  (IsLocalization.Away.lift (p : ℤ_[p]) (S := ℚ_[p])
    (g := algebraMap _ (InvertP p R)) (by rw [map_natCast]; exact isUnit_p p R)).toAlgebra

instance : IsScalarTower ℤ_[p] ℚ_[p] (InvertP p R) :=
  .of_algebraMap_eq (fun _ => (IsLocalization.Away.lift_eq _ _ _).symm)

@[expose] def mapAlg [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) :
    InvertP p R →ₐ[ℚ_[p]] InvertP p S :=
  ⟨map p f.toRingHom, commutes_qp p _ (fun x => by
    rw [IsScalarTower.algebraMap_apply _ R, map_algebraMap, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, f.commutes, ← IsScalarTower.algebraMap_apply])⟩

lemma mapAlg_apply [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) (x : InvertP p R) :
    mapAlg p f x = map p f.toRingHom x := rfl

@[simp] lemma mapAlg_algebraMap [Algebra ℤ_[p] S] (f : R →ₐ[ℤ_[p]] S) (x : R) :
    mapAlg p f (algebraMap _ _ x) = algebraMap _ _ (f x) :=
  map_algebraMap _ _ _

variable [Algebra ℤ_[p] S] [Algebra ℚ_[p] S] [IsScalarTower ℤ_[p] ℚ_[p] S]

@[expose] def liftAlg (f : R →ₐ[ℤ_[p]] S) :
    InvertP p R →ₐ[ℚ_[p]] S :=
  have hp : IsUnit (p : S) := by
    rw [← map_natCast (algebraMap ℚ_[p] S)]
    exact (Nat.cast_ne_zero.mpr p.2.ne_zero).isUnit.map _
  ⟨lift p f.toRingHom hp, commutes_qp p _ (fun x => by
    rw [IsScalarTower.algebraMap_apply _ R, lift_algebraMap]
    exact f.commutes x)⟩

@[simp] lemma liftAlg_algebraMap (f : R →ₐ[ℤ_[p]] S) (x : R) :
    liftAlg p f (algebraMap _ _ x) = f x :=
  lift_algebraMap _ _ (by
    rw [← map_natCast (algebraMap ℚ_[p] S)]
    exact (Nat.cast_ne_zero.mpr p.2.ne_zero).isUnit.map _) _

end InvertP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
