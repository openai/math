module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# Double covers of affine rings

Convenience API to present the chart rings used for elliptic curves.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Double (m : R) := QuadraticAlgebra R m 0

namespace Double

variable (m : R)

def incl : R →+* Double m := algebraMap R _

def gen : Double m := QuadraticAlgebra.omega

theorem gen_sq : gen m ^ 2 = incl m m := by
  rw [sq]
  exact QuadraticAlgebra.omega_mul_omega_eq_mk

@[simp] theorem re_gen : (gen m).re = 0 := rfl
@[simp] theorem im_gen : (gen m).im = 1 := rfl
@[simp] theorem re_incl (x : R) : (incl m x).re = x := rfl
@[simp] theorem im_incl (x : R) : (incl m x).im = 0 := rfl

variable {m}

theorem incl_injective : Function.Injective (incl m) :=
  fun _ _ h => congrArg QuadraticAlgebra.re h

theorem incl_regular {x : R} (h : x ∈ nonZeroDivisors R) :
    incl m x ∈ nonZeroDivisors (Double m) :=
  QuadraticAlgebra.algebraMap_mem_nonZeroDivisors_iff.mpr h

theorem decomp (z : Double m) :
    incl m z.re + incl m z.im * gen m = z := by
  ext <;> simp

theorem ringHom_ext {f g : Double m →+* S}
    (hincl : ∀ x, f (incl m x) = g (incl m x))
    (hgen : f (gen m) = g (gen m)) : f = g :=
  RingHom.ext fun z => by rw [← decomp z]; simp only [map_add, map_mul, hincl, hgen]

def lift (f : R →+* S) (y : S) (h : y^2 = f m) : Double m →+* S where
  toFun z := f z.re + f z.im * y
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' := by intros; simp; ring
  map_mul' := by intros; simp; rw [← h]; ring

theorem lift_apply (f : R →+* S) (y : S) (h : y^2 = f m) (z : Double m) :
    lift f y h z = f z.re + f z.im * y := rfl

@[simp] theorem lift_gen (f : R →+* S) (y : S) (h : y^2 = f m) :
    lift f y h (gen m) = y := by simp [lift_apply]

@[simp] theorem lift_incl (f : R →+* S) (y : S) (h : y^2 = f m) (x : R) :
    lift f y h (incl m x) = f x := by simp [lift_apply]

section Algebra

variable {A : Type} [CommRing A] [Algebra A R] [Algebra A S]

theorem incl_algebraMap (x : A) :
    incl m (algebraMap A R x) = algebraMap A (Double m) x := rfl

def liftAlg (f : R →ₐ[A] S) (y : S) (h : y^2 = f m) : Double m →ₐ[A] S :=
  ⟨lift f.toRingHom y h, fun x =>
    (lift_incl f.toRingHom y h (algebraMap A R x)).trans (f.commutes x)⟩

@[simp] theorem liftAlg_gen (f : R →ₐ[A] S) (y : S) (h : y^2 = f m) :
    liftAlg f y h (gen m) = y :=
  lift_gen f.toRingHom y h

@[simp] theorem liftAlg_incl (f : R →ₐ[A] S) (y : S) (h : y^2 = f m) (x : R) :
    liftAlg f y h (incl m x) = f x :=
  lift_incl f.toRingHom y h x

theorem algHom_ext {f g : Double m →ₐ[A] S}
    (hincl : ∀ x, f (incl m x) = g (incl m x))
    (hgen : f (gen m) = g (gen m)) : f = g :=
  AlgHom.coe_ringHom_injective (ringHom_ext hincl hgen)

end Algebra

theorem domain [IsDomain R]
    (hm : ∀ x y : R, x^2 = m * y^2 → y = 0) :
    IsDomain (Double m) := by
  have hn (z : Double m) (hz : QuadraticAlgebra.norm z = 0) : z = 0 := by
    rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero,
        mul_assoc, ← sq, ← sq, sub_eq_zero] at hz
    have hi := hm _ _ hz
    rw [hi, zero_pow (by decide), mul_zero, sq_eq_zero_iff] at hz
    exact QuadraticAlgebra.ext hz hi
  have : NoZeroDivisors (Double m) := by
    constructor
    intro x y h
    have e := congrArg QuadraticAlgebra.norm h
    rw [map_mul, QuadraticAlgebra.norm_zero, mul_eq_zero] at e
    exact e.imp (hn _) (hn _)
  exact NoZeroDivisors.to_isDomain _

section Poly

open Polynomial

theorem domain_poly [IsDomain R] {p : R[X]} (hp : Odd p.natDegree) :
    IsDomain (Double p) := by
  apply domain
  intro x y h
  by_contra hy
  obtain ⟨k,hk⟩ := hp
  have hp' : p ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hk
    omega
  have e := congrArg natDegree h
  rw [natDegree_pow, natDegree_mul hp' (pow_ne_zero _ hy), natDegree_pow, hk] at e
  omega

variable {p : R[X]}

theorem incl_C (p : R[X]) (r : R) :
    incl p (C r) = algebraMap R (Double p) r := by
  rw [← Polynomial.algebraMap_eq]
  rfl

theorem ringHom_ext_poly {f g : Double p →+* S}
    (hc : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hx : f (incl p X) = g (incl p X))
    (hy : f (gen p) = g (gen p)) : f = g := by
  refine Double.ringHom_ext ?_ hy
  have h : f.comp (incl p) = g.comp (incl p) :=
    Polynomial.ringHom_ext (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, incl_C]
      exact hc r) hx
  exact DFunLike.congr_fun h

theorem algHom_ext_poly [Algebra R S] {f g : Double p →ₐ[R] S}
    (hx : f (incl p X) = g (incl p X))
    (hy : f (gen p) = g (gen p)) : f = g :=
  AlgHom.coe_ringHom_injective
    (ringHom_ext_poly (fun r => (f.commutes r).trans (g.commutes r).symm) hx hy)

end Poly

end Double
end OAI.NumberTheory.BSD.RADCOM
