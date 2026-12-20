module
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Pi

/-!
# Pointwise algebraic geometry

Our spaces are described by **small local ring points** with a plot
structure. Local rings here are *all* small local rings, with no residue
field or Noetherianness hypothesis, and we allow tests by all ring maps,
not necessarily local. Nothing requires enumerating points. As in
diffeology, maps are pointwise functions required to preserve plots.

A plot on `Spec A` tracks all local ring points of that affine in one
family. Locality (for the Zariski topology) and allowing all affines as
plot domains means we need no restriction to reduced or finite type
schemes. Through each local ring point, there is a unique plot on its
affine with that value.

This file defines spaces, maps, scalar functions, and structure of the
space over a commutative ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

/-- Test local ring. -/
structure LR where
  car : Type
  [instRing : CommRing car]
  [instLocal : IsLocalRing car]

attribute [instance] LR.instRing LR.instLocal
instance : CoeSort LR Type := ⟨LR.car⟩

abbrev LR.of (R : Type) [CommRing R] [IsLocalRing R] : LR := ⟨R⟩

/-- Family of values on all local ring tests into Spec A. We specify R
explicitly, since its carrier type/carrier ring need not elaborate it. -/
abbrev Family (X : LR → Type*) (A : Type) [CommRing A] :=
  ∀ R : LR, (A →+* R) → X R

variable {A B : Type} [CommRing A] [CommRing B]

@[implicit_reducible] def Family.res {X : LR → Type*} (x : Family X A) (f : A →+* B) : Family X B :=
  fun R i => x R (i.comp f)

@[simp] theorem Family.res_id {X : LR → Type*} (x : Family X A) :
    x.res (RingHom.id A) = x := rfl

theorem Family.res_res {C : Type} [CommRing C] {X : LR → Type*}
    (x : Family X A) (f : A →+* B) (g : B →+* C) :
    (x.res f).res g = x.res (g.comp f) := rfl

/-- Locality on principal opens (here phrased via all maps inverting the
element). A principal neighborhood of a test i uses a **unit** in the
test local ring, so sees the whole test. -/
def Around (A : Type) [CommRing A] (P : ∀ {B : Type} [CommRing B], (A →+* B) → Prop) : Prop :=
  ∀ (R : LR) (i : A →+* R), ∃ s : A, IsUnit (i s) ∧
    ∀ {B : Type} [CommRing B] (f : A →+* B), IsUnit (f s) → P f

structure Space where
  pt : LR → Type
  plot : ∀ {A : Type} [CommRing A], Family pt A → Prop
  plot_res : ∀ {A B : Type} [CommRing A] [CommRing B] {x : Family pt A},
    plot x → ∀ f : A →+* B, plot (x.res f)
  locality : ∀ {A : Type} [CommRing A] {x : Family pt A},
    Around A (fun f => plot (x.res f)) → plot x
  through_point : ∀ {R : LR} (x : pt R),
    ∃! p : Family pt R, plot p ∧ p R (RingHom.id R) = x

instance : CoeFun Space (fun _ => LR → Type) := ⟨Space.pt⟩

abbrev Plot (X : Space) {A : Type} [CommRing A] := @X.plot A _

variable {X Y Z W : Space} {R : LR}

def Space.through (X : Space) {R : LR} (x : X R) : Family X R :=
  (X.through_point x).exists.choose

theorem Space.plot_through (X : Space) {R : LR} (x : X R) :
    X.plot (X.through x) := (X.through_point x).exists.choose_spec.1

@[simp] theorem Space.through_id (X : Space) {R : LR} (x : X R) :
    X.through x R (RingHom.id R) = x := (X.through_point x).exists.choose_spec.2

structure Hom (X Y : Space) where
  app : ∀ {R : LR}, X R → Y R
  plot : ∀ {A : Type} [CommRing A] {x : Family X A}, X.plot x →
    Y.plot (fun R i => app (x R i))

instance : CoeFun (Hom X Y) (fun _ => ∀ {R : LR}, X R → Y R) := ⟨fun f => @f.app⟩

namespace Hom

@[ext] theorem ext (f g : Hom X Y) (h : ∀ {R : LR} (x : X R), f x = g x) : f = g := by
  cases f; cases g
  congr
  exact funext fun _ => funext h

@[implicit_reducible] protected def id (X : Space) : Hom X X where
  app x := x
  plot h := h

@[implicit_reducible] def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app x := g (f x)
  plot h := g.plot (f.plot h)

@[simp] theorem id_apply (x : X R) : Hom.id X x = x := rfl
@[simp] theorem comp_apply (g : Hom Y Z) (f : Hom X Y) (x : X R) :
    g.comp f x = g (f x) := rfl
@[simp] theorem id_comp (f : Hom X Y) : (Hom.id Y).comp f = f := rfl
@[simp] theorem comp_id (f : Hom X Y) : f.comp (Hom.id X) = f := rfl
theorem comp_assoc (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

def IsIso (f : Hom X Y) : Prop :=
  ∃ g : Hom Y X, g.comp f = Hom.id X ∧ f.comp g = Hom.id Y

end Hom

/-- Raw ring of scalar values at local ring points. -/
structure Val (X : Space) where
  ofFun ::
  app : ∀ {R : LR}, X R → R

namespace Val

instance : CoeFun (Val X) (fun _ => ∀ {R : LR}, X R → R) := ⟨fun f => @f.app⟩


@[simp] theorem ofFun_apply (f : ∀ {R : LR}, X R → R) (x : X R) :
    ofFun f x = f x := rfl

@[ext] theorem ext (f g : Val X) (h : ∀ {R : LR} (x : X R), f x = g x) : f = g :=
  by
    cases f; cases g
    congr
    exact funext fun _ => funext h

@[implicit_reducible] def equiv : Val X ≃ ∀ R : LR, X R → R :=
  ⟨fun f => @f.app, fun f => ofFun (fun {R} => f R), fun _ => rfl, fun _ => rfl⟩

instance : CommRing (Val X) := equiv.commRing

@[simp] theorem zero_apply (x : X R) : (0 : Val X) x = 0 := rfl
@[simp] theorem one_apply (x : X R) : (1 : Val X) x = 1 := rfl
@[simp] theorem add_apply (f g : Val X) (x : X R) : (f + g) x = f x + g x := rfl
@[simp] theorem mul_apply (f g : Val X) (x : X R) : (f * g) x = f x * g x := rfl
@[simp] theorem neg_apply (f : Val X) (x : X R) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : Val X) (x : X R) : (f - g) x = f x - g x := rfl
@[simp] theorem pow_apply (f : Val X) (n : ℕ) (x : X R) : (f ^ n) x = f x ^ n := rfl

@[implicit_reducible] def eval (x : X R) : Val X →+* R where
  toFun f := f x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem eval_apply (x : X R) (f : Val X) : eval x f = f x := rfl

end Val


@[implicit_reducible] def Hom.val (f : Hom X Y) : Val Y →+* Val X where
  toFun s := .ofFun (fun x => s (f x))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem Hom.val_apply (f : Hom X Y) (s : Val Y) (x : X R) :
    f.val s x = s (f x) := rfl

/-- Scalar regularity on plots. -/
def Rep {A : Type} [CommRing A] (x : Family (fun R => R) A) : Prop :=
  ∃ a : A, ∀ R i, x R i = i a


def Reg (s : Val X) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] {p : Family X A}, X.plot p → Rep (fun R i => s (p R i))

theorem Reg.pull {s : Val Y} (h : Reg s) (f : Hom X Y) : Reg (f.val s) :=
  by intro _ _ _ hp; exact h (f.plot hp)

def regRing (X : Space) : Subring (Val X) where
  carrier := {s | Reg s}
  zero_mem' := by
    intro A _ p _
    exact ⟨0, fun R i => (map_zero i).symm⟩
  one_mem' := by
    intro A _ p _
    exact ⟨1, fun R i => (map_one i).symm⟩
  add_mem' := by
    intro x y hx hy A _ p hp
    obtain ⟨a,ha⟩ := hx hp
    obtain ⟨b,hb⟩ := hy hp
    exact ⟨a+b, fun R i => by simp [ha,hb]⟩
  mul_mem' := by
    intro x y hx hy A _ p hp
    obtain ⟨a,ha⟩ := hx hp
    obtain ⟨b,hb⟩ := hy hp
    exact ⟨a*b, fun R i => by simp [ha,hb]⟩
  neg_mem' := by
    intro x hx A _ p hp
    obtain ⟨a,ha⟩ := hx hp
    exact ⟨-a, fun R i => by simp [ha]⟩


@[ext] structure O (X : Space) where
  val : Val X
  reg : Reg val

@[implicit_reducible] def O.equiv : O X ≃ (regRing X) where
  toFun s := ⟨s.val,s.reg⟩
  invFun s := ⟨s.1,s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : CommRing (O X) := O.equiv.commRing

@[implicit_reducible] def O.toVal : O X →+* Val X where
  toFun := O.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra (O X) (Val X) := O.toVal.toAlgebra

@[simp] theorem O.algebraMap_apply (s : O X) :
    algebraMap _ (Val X) s = s.val := rfl

@[implicit_reducible] def Hom.reg (f : Hom X Y) : O Y →+* O X where
  toFun s := ⟨f.val s.val, s.reg.pull f⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem Hom.reg_val (f : Hom X Y) (s : O Y) :
    (f.reg s).val = f.val s.val := rfl

/-- A chosen base ring map. Use for the actual base ring, not a multitude
of canonical scalars such as ℤ. -/
class Over (A : Type) [CommRing A] (X : Space) where
  scalar : A →+* O X

instance [Over A X] : Algebra A (O X) := Over.scalar.toAlgebra
instance [Over A X] : Algebra A (Val X) :=
  (O.toVal.comp (algebraMap A (O X))).toAlgebra


instance [Over A X] : IsScalarTower A (O X) (Val X) :=
  ⟨fun a b c => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, mul_assoc]; rfl⟩

@[implicit_reducible] def Space.map (X : Space) {R S : LR} (i : R →+* S) (x : X R) : X S :=
  X.through x S i

@[simp] theorem Space.map_id (X : Space) {R : LR} (x : X R) :
    X.map (S := R) (RingHom.id R) x = x := X.through_id x

theorem Space.map_plot (X : Space) {p : Family X A} (hp : X.plot p) {R S : LR}
    (i : A →+* R) (j : R →+* S) :
    X.map (S := S) j (p R i) = p S (j.comp i) :=
  congrFun (congrFun ((X.through_point (p R i)).unique
    ⟨X.plot_through _,X.through_id _⟩ ⟨X.plot_res hp i,rfl⟩) S) j

theorem Space.map_comp (X : Space) {R S T : LR} (j : S →+* T) (i : R →+* S) (x : X R) :
    X.map (S := T) (j.comp i) x = X.map j (X.map (S := S) i x) :=
  (X.map_plot (S := T) (R := S) (X.plot_through x) i j).symm

theorem Hom.naturality (f : Hom X Y) {R S : LR} (i : R →+* S) (x : X R) :
    f (X.map (S := S) i x) = Y.map i (f x) := by
  simpa using! (Y.map_plot (S := S) (R := R) (f.plot (X.plot_through x)) (RingHom.id R) i).symm

def Hom.IsOver (f : Hom X Y) (A : Type) [CommRing A] [Over A X] [Over A Y] : Prop :=
  ∀ a : A, f.reg (algebraMap A (O Y) a) = algebraMap A (O X) a

end OAI.NumberTheory.BSD.AG
