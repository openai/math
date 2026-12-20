module

public import OAI.NumberTheory.BSD.AG.Curve.Defs
public import OAI.NumberTheory.BSD.AG.Space.Limits
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Elliptic jets

Fix a local ring `R` of definition. At a site `P`, evaluate sections on
the formal arc `P + t`, where `t` runs near the identity in the local
coordinate `-x/y` (weighted-coordinate Z, in the frame with Y = −X).

We take values in raw frames, so `series` is a literal algebra hom.
For sections in any one line, a change of base ring can introduce a
common unit factor.

This leaf file supplies definitions and formal operations independent
of any hypotheses. The geometric assertions about them are for a
smooth coefficient ring and use the curve API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Jet
open RankCircuits.EC (Geo)
open PowerSeries

variable {E : Geo} {R S : LR}

/-! ## Formal arc -/

/-- Local test ring for a formal arc. -/
abbrev PS (R : LR) : LR := LR.of R⟦X⟧

/-- The formal parameter point. On a smooth base, this is the unique
point with Z = X. -/
def paramPoint (E : Geo) (R : LR) : Curve E (PS R) :=
  Classical.epsilon (fun p => Curve.Z E p = (X : R⟦X⟧))

def arc (P : Curve E R) : Curve E (PS R) :=
  test P C + paramPoint E R

def series (P : Curve E R) : Val ((Spec R).prod (Curve E)) →ₐ[R] R⟦X⟧ where
  toRingHom := @Val.eval ((Spec R).prod (Curve E)) (PS R) (C, arc P)
  commutes' r := by
    change C r = (algebraMap R R⟦X⟧) r
    rfl

theorem series_apply (P : Curve E R) (s : Val ((Spec R).prod (Curve E))) :
    series P s = s (R := PS R) (C, arc P) := rfl

/-! ## Finite jets -/

/-- Jet coefficients in a finite vector, over the local ring. -/
def trunc (P : Curve E R) (n : ℕ) :
    Val ((Spec R).prod (Curve E)) →ₗ[R] Fin n → R :=
  LinearMap.pi fun i => (coeff i.val).comp (series P).toLinearMap

variable {P : Curve E R} {n m : ℕ} {s t : Val ((Spec R).prod (Curve E))}

@[simp]
theorem trunc_apply (P : Curve E R) (n : ℕ)
    (s : Val ((Spec R).prod (Curve E))) (i : Fin n) :
    trunc P n s i = coeff i.val (series P s) := rfl

def Vanishes (P : Curve E R) (n : ℕ) (s : Val ((Spec R).prod (Curve E))) : Prop :=
  trunc P n s = 0

theorem vanishes_iff_coeff :
    Vanishes P n s ↔ ∀ i < n, coeff i (series P s) = 0 := by
  simp only [Vanishes, funext_iff, trunc_apply, Pi.zero_apply, Fin.forall_iff]

theorem vanishes_iff_dvd :
    Vanishes P n s ↔ X ^ n ∣ series P s := by
  rw [X_pow_dvd_iff, vanishes_iff_coeff]

theorem vanishes_iff_order :
    Vanishes P n s ↔ (n : ℕ∞) ≤ (series P s).order := by
  rw [vanishes_iff_coeff]
  exact ⟨nat_le_order _ _, fun h i hi =>
    coeff_of_lt_order _ (lt_of_lt_of_le (Nat.cast_lt.mpr hi) h)⟩

theorem vanishes_succ :
    Vanishes P (n+1) s ↔ Vanishes P n s ∧ coeff n (series P s) = 0 := by
  simp only [vanishes_iff_coeff, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and,
    forall_eq]

namespace Vanishes

@[simp] theorem zero : Vanishes P n 0 :=
  (trunc P n).map_zero

@[simp] theorem depth_zero : Vanishes P 0 s := by
  simp [vanishes_iff_dvd]

theorem coeff_eq_zero (h : Vanishes P n s) {i : ℕ} (hi : i < n) :
    coeff i (series P s) = 0 :=
  vanishes_iff_coeff.mp h i hi

theorem mono (h : Vanishes P n s) (hm : m ≤ n) : Vanishes P m s :=
  vanishes_iff_coeff.mpr fun _ hi => h.coeff_eq_zero (hi.trans_le hm)

theorem add (hs : Vanishes P n s) (ht : Vanishes P n t) : Vanishes P n (s+t) := by
  rw [Vanishes, map_add, hs, ht, add_zero]

theorem sub (hs : Vanishes P n s) (ht : Vanishes P n t) : Vanishes P n (s-t) := by
  rw [Vanishes, map_sub, hs, ht, sub_zero]

theorem smul (hs : Vanishes P n s) (r : R) : Vanishes P n (r • s) := by
  rw [Vanishes, map_smul, hs, smul_zero]

theorem mul (hs : Vanishes P n s) (ht : Vanishes P m t) : Vanishes P (n+m) (s*t) := by
  rw [vanishes_iff_dvd, pow_add, map_mul]
  exact mul_dvd_mul (vanishes_iff_dvd.mp hs) (vanishes_iff_dvd.mp ht)

theorem mul_right (hs : Vanishes P n s) : Vanishes P n (s*t) :=
  hs.mul depth_zero

theorem mul_left (ht : Vanishes P n t) : Vanishes P n (s*t) := by
  rw [mul_comm]
  exact ht.mul_right

end Vanishes

/-! ### Leading coefficients -/

section coeff

variable {A : Type*} [CommRing A]

theorem coeff_self_X_pow_mul (f : A⟦X⟧) (n : ℕ) :
    coeff n (X ^ n * f) = constantCoeff f := by
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul f n 0

theorem coeff_mul_leading {f g : A⟦X⟧} (hf : X ^ n ∣ f) (hg : X ^ m ∣ g) :
    coeff (n+m) (f*g) = coeff n f * coeff m g := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [mul_mul_mul_comm, ← pow_add]
  simp only [coeff_self_X_pow_mul, map_mul]

theorem coeff_factor {f : A⟦X⟧} (hf : X ^ n ∣ f) (a : A⟦X⟧) :
    coeff n (a*f) = constantCoeff a * coeff n f := by
  simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using
    coeff_mul_leading (f := a) (n := 0) (by simp) hf

end coeff

theorem Vanishes.coeff_mul (hs : Vanishes P n s) (ht : Vanishes P m t) :
    coeff (n+m) (series P (s*t)) = coeff n (series P s) * coeff m (series P t) := by
  rw [map_mul]
  exact coeff_mul_leading (vanishes_iff_dvd.mp hs) (vanishes_iff_dvd.mp ht)

/-! ## Geometry maps -/

/-- Shift the site to zero. -/
@[implicit_reducible] def recenter (P : Curve E R) : Hom ((Spec R).prod (Curve E)) (Curve E) :=
  Hom.snd _ _ - (test P).comp (Hom.fst _ _)

@[simp]
theorem recenter_apply (P : Curve E R) (x : (Spec R).prod (Curve E) S) :
    recenter P x = x.2 - test P x.1 := rfl

/-- Z section centered at the site. -/
def zeta (P : Curve E R) : Val ((Spec R).prod (Curve E)) :=
  (recenter P).val (Curve.Z E)

@[simp]
theorem zeta_apply (P : Curve E R) (x : (Spec R).prod (Curve E) S) :
    zeta P x = Curve.Z E (x.2 - test P x.1) := rfl

/-- Affine base change. -/
@[implicit_reducible] def baseMap (E : Geo) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Hom ((Spec B).prod (Curve E)) ((Spec A).prod (Curve E)) :=
  (Spec.map f).prod (Hom.id _)

@[simp]
theorem baseMap_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x : (Spec B).prod (Curve E) R) :
    baseMap E f x = (x.1.comp f, x.2) := rfl

theorem recenter_baseMap (P : Curve E R) (f : R →+* S) :
    (recenter P).comp (baseMap E f) = recenter (test P (f : Spec R S)) := by
  ext T x
  simp only [Hom.comp_apply, recenter_apply, baseMap_apply]
  rw [test_comp_spec (test P)]
  rfl

theorem zeta_baseMap (P : Curve E R) (f : R →+* S) :
    (baseMap E f).val (zeta P) = zeta (test P (f : Spec R S)) := by
  unfold zeta
  rw [← recenter_baseMap]
  rfl

end OAI.NumberTheory.BSD.AG.Jet
