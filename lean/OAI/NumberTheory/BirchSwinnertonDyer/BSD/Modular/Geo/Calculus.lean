module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskPos
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Hensel
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Abstract evaluation and simple-root lifting
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IsLocalRing
open scoped PowerSeries

/-- Target admitting positive disk evaluation at maximal ideal elements. -/
class HasDiskEval (q : Nat.Primes) (R : Type) [CommRing R] [IsLocalRing R]
    [Algebra (ballCp q) R] : Prop where
  separated (x y : R) (hx : x ∈ maximalIdeal R) (hy : ∀ n : ℕ, x ^ n ∣ y) : y = 0
  exists_eval (x : maximalIdeal R) : ∃ f : DiskPos q →ₐ[ballCp q] R, f .X = x

variable {q : Nat.Primes} {R S : Type} [CommRing R] [CommRing S]

namespace DiskPos

def shift (f : DiskPos q) : DiskPos q :=
  mk (fun i => f.coeff (i+1)) <| f.relTB.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)

@[simp] lemma coeff_shift (f : DiskPos q) (i : ℕ) :
    (shift f).coeff i = f.coeff (i+1) := coeff_mk ..

lemma shift_eq (f : DiskPos q) : algebraMap _ _ (f.coeff 0) + X * shift f = f := by
  ext i
  rw [map_add,coeff_algebraMap,← coeff_series (X * _), map_mul, series_X]
  cases i
  · simp
  · simp

lemma hom_ext (f g : DiskPos q →+* R)
    (ha : ∀ a : ballCp q, f (algebraMap _ _ a) = g (algebraMap _ _ a))
    (hx : f .X = g .X)
    (hs : ∀ y : R, (∀ n : ℕ, g .X ^ n ∣ y) → y = 0) :
    f = g := by
  ext F
  apply sub_eq_zero.mp
  apply hs
  intro n
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [← shift_eq F, map_add, map_add, ha, add_sub_add_left_eq_sub,
      map_mul, map_mul, hx, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (ih _)

lemma hom_zero (f : DiskPos q →+* R) (hx : f .X = 0) (F : DiskPos q) :
    f F = f (algebraMap _ _ (F.coeff 0)) := by
  conv => lhs; rw [← shift_eq F, map_add, map_mul, hx, zero_mul, add_zero]

variable [IsLocalRing R] [Algebra (ballCp q) R] [HasDiskEval q R]

/-- Evaluate at a maximal ideal element. -/
@[no_expose]
def eval (x : maximalIdeal R) : DiskPos q →ₐ[ballCp q] R :=
  (HasDiskEval.exists_eval (q := q) x).choose

@[simp] lemma eval_X (x : maximalIdeal R) : eval x (X : DiskPos q) = x :=
  (HasDiskEval.exists_eval (q := q) x).choose_spec

lemma eval_shift (x : maximalIdeal R) (f : DiskPos q) :
    algebraMap _ _ (f.coeff 0) + x.val * eval x f.shift = eval x f := by
  nth_rw 3 [← shift_eq f]
  rw [map_add, map_mul, eval_X, AlgHom.commutes]

lemma eval_zero (f : DiskPos q) : eval (0 : maximalIdeal R) f = algebraMap _ _ (f.coeff 0) := by
  simpa using (eval_shift (0 : maximalIdeal R) f).symm

instance [IsLocalHom (algebraMap (ballCp q) R)] (x : maximalIdeal R) :
    IsLocalHom (eval (q := q) x) where
  map_nonunit f hf := by
    rw [← eval_shift] at hf
    rcases isUnit_or_isUnit_of_isUnit_add hf with h|h
    · have h0 := IsLocalHom.map_nonunit _ h
      rw [← center_ne, center_eq]
      exact (h0.map (redHom _)).ne_zero
    · exact False.elim (notMem_maximalIdeal.mpr (isUnit_of_mul_isUnit_left h) x.property)

lemma eq_eval (f : DiskPos q →ₐ[ballCp q] R) (x : maximalIdeal R) (hx : f .X = x) :
    f = eval x :=
  AlgHom.coe_ringHom_injective (hom_ext _ _ (by simp) (by simpa) (fun y => by
    simp only [AlgHom.coe_toRingHom, eval_X]
    exact HasDiskEval.separated q _ y x.property))

variable [IsLocalRing S] [Algebra (ballCp q) S] [HasDiskEval q S]

lemma map_eval (φ : R →ₐ[ballCp q] S) (x : maximalIdeal R) (y : maximalIdeal S)
    (h : φ x = y) (f : DiskPos q) :
    φ (eval x f) = eval y f :=
  DFunLike.congr_fun (eq_eval (φ.comp (eval x)) y (by simpa)) f

lemma map_eval_gq (φ : R →+* S) (σ : Gq q)
    (hφ : ∀ c : ballCp q, φ (algebraMap _ _ c) = algebraMap _ _ (σ • c))
    (x : maximalIdeal R) (y : maximalIdeal S)
    (h : φ x = y) (f : DiskPos q) :
    φ (eval x f) = eval y (σ • f) := by
  let g := MulSemiringAction.toRingHom (Gq q) (DiskPos q) σ
  suffices e : φ.comp (eval x).toRingHom = (eval y).toRingHom.comp g by exact DFunLike.congr_fun e f
  have hx : ((eval y).toRingHom.comp g) X = y := by
    change eval y (σ • (X : DiskPos q)) = _
    rw [gq_X, eval_X]
  refine hom_ext _ _ ?_ (by rw [hx]; simpa) (by rw [hx]; exact fun z => HasDiskEval.separated q _ z y.property)
  intro a
  change φ (eval x (algebraMap _ (DiskPos q) a)) = eval y (σ • algebraMap _ (DiskPos q) a)
  rw [AlgHom.commutes, hφ, gq_algebraMap, AlgHom.commutes]

omit [IsLocalRing S] [Algebra (ballCp q) S] [HasDiskEval q S] in
lemma residue_eval (ρ : R →+* S) (ι : kq q →+* S)
    (ha : ∀ a : ballCp q, ρ (algebraMap _ _ a) = ι (redHom _ a))
    (x : maximalIdeal R) (hx : ρ x = 0) (f : DiskPos q) :
    ρ (eval x f) = ι (center f) := by
  rw [center_eq]
  conv => lhs; rw [← eval_shift, map_add, map_mul, hx, zero_mul, add_zero, ha]

end DiskPos

open DiskPos
section

variable [IsLocalRing R] [Algebra (ballCp q) R] [HasDiskEval q R]

variable (q) in
/-- Functions of the argument built algebraically out of disk evaluations. -/
inductive EvalTest : (maximalIdeal R → R) → Prop where
| const (a : R) : EvalTest (fun _ => a)
| disk (f : DiskPos q) : EvalTest (fun w => eval w f)
| add {a b} : EvalTest a → EvalTest b → EvalTest (fun w => a w + b w)
| mul {a b} : EvalTest a → EvalTest b → EvalTest (fun w => a w * b w)

namespace EvalTest

lemma var : EvalTest q (fun w : maximalIdeal R => w.val) := by
  simpa using disk (R := R) (X (q := q))

lemma pow {a : maximalIdeal R → R} (ha : EvalTest q a) (n : ℕ) :
    EvalTest q (fun w => a w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simpa only [pow_succ] using ih.mul ha

lemma eval₂ {a : maximalIdeal R → R} {φ : maximalIdeal R → S →+* R}
    (ha : EvalTest q a) (hφ : ∀ b, EvalTest q (fun w => φ w b))
    (P : Polynomial S) :
    EvalTest q (fun w => P.eval₂ (φ w) (a w)) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h1 h2 => simpa only [Polynomial.eval₂_add] using h1.add h2
  | monomial n b => simpa only [Polynomial.eval₂_monomial] using (hφ b).mul (ha.pow n)

lemma poly (P : Polynomial R) :
    EvalTest q (fun w => P.eval w.val) :=
  eval₂ var (φ := fun _ => .id R) (fun _ => const _) _

end EvalTest

end

/-- Implicit functions in one variable at the origin. -/
class Responsive (q : Nat.Primes) (R : Type) [CommRing R] [IsLocalRing R]
    [Algebra (ballCp q) R] : Prop extends HasDiskEval q R where
  implicit {A B : maximalIdeal R → R} {a u : R} (hA : EvalTest q A) (hB : EvalTest q B)
      (hb : IsUnit (B 0)) (ha : a ∈ maximalIdeal R) (hu : u ∈ maximalIdeal R) :
    ∃! w : maximalIdeal R, a + w.val * B w + u * A w = 0

variable [IsLocalRing R] [Algebra (ballCp q) R] [Responsive q R]

lemma EvalTest.simple {B : maximalIdeal R → R} (hB : EvalTest q B)
    (hb : IsUnit (B 0)) {a : R} (ha : a ∈ maximalIdeal R) :
    ∃! w : maximalIdeal R, a + w.val * B w = 0 := by
  simpa only [zero_mul, add_zero] using Responsive.implicit (.const 0) hB hb ha (Ideal.zero_mem _)

namespace Responsive
open Polynomial

variable (q)
include q

/-- Hensel, including nonmonic equations. -/
lemma hensel (P : Polynomial R) (x : R) (h : P.eval x ∈ maximalIdeal R)
    (hd : IsUnit (P.derivative.eval x)) :
    ∃ y, P.eval y = 0 ∧ y - x ∈ maximalIdeal R := by
  have h0 : IsUnit ((taylor x P).divX.eval 0) := by
    rwa [← coeff_zero_eq_eval_zero, coeff_divX, Nat.zero_add, taylor_coeff_one]
  obtain ⟨w,hw,_⟩ := (EvalTest.poly (q := q) (taylor x P).divX).simple h0 h
  refine ⟨w.val + x, ?_, by simp⟩
  rw [← taylor_eval, ← X_mul_divX_add (taylor x P), eval_add, eval_mul, Polynomial.eval_X,
    eval_C, taylor_coeff_zero, add_comm]
  exact hw

lemma henselian : HenselianLocalRing R where
  is_henselian P _ := hensel q P

lemma simple_lift {K : Type} [Field K] (ρ : R →+* K) (hs : Function.Surjective ρ)
    (P : Polynomial R) (a : K) (ha : (P.map ρ).eval a = 0)
    (hd : ((P.map ρ).derivative).eval a ≠ 0) :
    ∃ x, ρ x = a ∧ P.eval x = 0 := by
  obtain ⟨x,rfl⟩ := hs a
  rw [derivative_map, eval_map_apply] at hd
  rw [eval_map_apply] at ha
  obtain ⟨y,hy,hy'⟩ := hensel q P x
    (by rw [← ker_eq_maximalIdeal ρ hs]; exact ha) ((unit_iff_of_local ρ hs _).mpr hd)
  rw [← ker_eq_maximalIdeal ρ hs, RingHom.mem_ker, map_sub, sub_eq_zero] at hy'
  exact ⟨y, hy', hy⟩

end Responsive

namespace DiskPos

/-- A disk series with unit derivative at zero can be inverted on this residue disk. -/
lemma solve (f : DiskPos q) (hd : IsUnit (f.coeff 1))
    (a : R) (ha : algebraMap _ _ (f.coeff 0) - a ∈ maximalIdeal R) :
    ∃! w : maximalIdeal R, eval w f = a := by
  have h (w : maximalIdeal R) : eval w f = a ↔
      algebraMap _ _ (f.coeff 0) - a + w.val * eval w f.shift = 0 := by
    rw [sub_add_eq_add_sub, eval_shift, sub_eq_zero]
  simp_rw [h]
  exact (EvalTest.disk _).simple (by rw [eval_zero, coeff_shift]; exact hd.map _) ha

end DiskPos
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
