module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Double
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Spec

/-!
# Finite chart and its coordinate algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open Polynomial (C)
open scoped Polynomial
open CategoryTheory AG AG.Space

variable (E : Curve) (A : Type) [CommRing A]

def cubicPoly : A[X] :=
  Polynomial.X ^ 3 + (E.a : A[X]) * Polynomial.X + (E.b : A[X])

abbrev Coord := Double (E.cubicPoly A)

def coordX : E.Coord A := Double.incl _ Polynomial.X
def coordY : E.Coord A := Double.gen _

theorem map_cubic {S : Type} [CommRing S] (f : A[X] →+* S) :
    f (E.cubicPoly A) = f Polynomial.X ^ 3 + E.a * f Polynomial.X + E.b := by
  simp only [cubicPoly, map_add, map_mul, map_pow, map_intCast]

theorem on_coord : E.On (E.coordX A) (E.coordY A) := by
  exact (Double.gen_sq _).trans (map_cubic ..)

namespace Coord

variable {E A}
variable {B : Type} [CommRing B]

def ringLift (f : A →+* B) (x y : B) (h : E.On x y) : E.Coord A →+* B :=
  Double.lift (m := E.cubicPoly A) (Polynomial.eval₂RingHom f x) y (by
    rw [map_cubic]
    simpa [On] using h)

@[simp] theorem ringLift_X (f : A →+* B) (x y : B) (h : E.On x y) :
    ringLift f x y h (E.coordX A) = x := by simp [ringLift, coordX]

@[simp] theorem ringLift_Y (f : A →+* B) (x y : B) (h : E.On x y) :
    ringLift f x y h (E.coordY A) = y :=
  Double.lift_gen ..

@[simp] theorem ringLift_algebraMap (f : A →+* B) (x y : B) (h : E.On x y) (a : A) :
    ringLift f x y h (algebraMap A _ a) = f a := by
  rw [← Double.incl_C]
  simp [ringLift]

theorem ringHom_ext {f g : E.Coord A →+* B}
    (hc : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hx : f (E.coordX A) = g (E.coordX A))
    (hy : f (E.coordY A) = g (E.coordY A)) :
    f = g :=
  Double.ringHom_ext_poly hc hx hy

def map (E : Curve) (f : A →+* B) : E.Coord A →+* E.Coord B :=
  ringLift ((algebraMap B _).comp f) _ _ (E.on_coord B)

@[simp] theorem map_X (f : A →+* B) : map E f (E.coordX A) = E.coordX B :=
  ringLift_X ..

@[simp] theorem map_Y (f : A →+* B) : map E f (E.coordY A) = E.coordY B :=
  ringLift_Y ..

@[simp] theorem map_algebraMap (f : A →+* B) (a : A) :
    map E f (algebraMap A _ a) = algebraMap B _ (f a) :=
  ringLift_algebraMap ..

variable [Algebra A B]

def lift (A : Type) [CommRing A] [Algebra A B] (x y : B) (h : E.On x y) :
    E.Coord A →ₐ[A] B :=
  ⟨ringLift (algebraMap A B) x y h, ringLift_algebraMap _ _ _ h⟩

@[simp] theorem lift_X (x y : B) (h : E.On x y) :
    lift A x y h (E.coordX A) = x :=
  ringLift_X _ x y h

@[simp] theorem lift_Y (x y : B) (h : E.On x y) :
    lift A x y h (E.coordY A) = y :=
  ringLift_Y _ x y h

theorem algHom_ext {f g : E.Coord A →ₐ[A] B}
    (hx : f (E.coordX A) = g (E.coordX A))
    (hy : f (E.coordY A) = g (E.coordY A)) :
    f = g :=
  Double.algHom_ext_poly hx hy

theorem on_map (f : E.Coord A →ₐ[A] B) :
    E.On (f (E.coordX A)) (f (E.coordY A)) :=
  Proj.on_map f.toRingHom _ _ (E.on_coord A)

end Coord

/-- Finite-chart map from the spectrum of the coordinate ring. -/
def chart : Spec A (E.Coord A) ⟶ E.X A where
  app f := Proj.affine _ _ (Coord.on_map f)
  natural g f := by
    symm
    refine (Proj.grid_eq' g _ ?_).1
    exact Raw.ext rfl rfl (map_one g)

def finiteSub : (E.X A).Sub := (E.theta A).D (E.sz_mem A)

variable {E A} {R : LR A}

@[simp] theorem chart_x (f : Spec A (E.Coord A) R) :
    (E.chart A f).x = f (E.coordX A) := rfl
@[simp] theorem chart_y (f : Spec A (E.Coord A) R) :
    (E.chart A f).y = f (E.coordY A) := rfl
@[simp] theorem chart_z (f : Spec A (E.Coord A) R) :
    (E.chart A f).z = 1 := rfl

@[simp] theorem finiteSub_apply (P : E.X A R) : E.finiteSub A P ↔ IsUnit P.z := Iff.rfl

theorem chart_injective :
    Function.Injective (fun f : Spec A (E.Coord A) R => E.chart A f) :=
  fun _ _ h => Coord.algHom_ext
    (congrArg (fun P => P.x) h) (congrArg (fun P => P.y) h)

theorem chart_lift (x y : R) (h : E.On x y) :
    E.chart A (Coord.lift A x y h) = Proj.affine x y h := by
  ext <;> simp

theorem chart_surj (P : E.X A R) (h : IsUnit P.z) :
    ∃ f, E.chart A (R := R) f = P :=
  ⟨Coord.lift A P.x P.y (P.on h), (chart_lift ..).trans (P.affine_xy h)⟩

variable (E A)

def chartIso : Spec A (E.Coord A) ≅ (E.finiteSub A).space :=
  ((E.finiteSub A).lift (E.chart A) (fun _ => isUnit_one)).isoOfBijective (fun _ =>
    ⟨fun _ _ h => chart_injective (congrArg Subtype.val h), fun P => by
      obtain ⟨f, hf⟩ := chart_surj P.val P.property
      exact ⟨f, Subtype.ext hf⟩⟩)

theorem finiteSub_isAffine : (E.finiteSub A).space.IsAffine :=
  ⟨_, _, _, ⟨(E.chartIso A).symm⟩⟩

@[simp] theorem pull_theta_chart : (E.theta A).pull (E.chart A) = 0 :=
  theta_of_affine _ (fun _ => isUnit_one)

end OAI.NumberTheory.BSD.RADCOM.Curve
