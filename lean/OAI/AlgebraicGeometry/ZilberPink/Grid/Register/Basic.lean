module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Small
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Temperature
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

@[implicit_reducible] def Wire.Register [M : World] (a : ★ Arena) (A : Wire) :=
  ★ (a A.X)

open Wire

variable [M : World] {a : ★ Arena} {A B C : Wire}

namespace Wire.Register
open scoped OAI.NumberTheory.Transcendence.Schanuel.Circuit

@[implicit_reducible] def rd (x y : A.Register a) : ★ ℝ := ☆(dist x y)

@[implicit_reducible] def fee (f : Hom A B) (x : A.Register a) (y : B.Register a) : ★ ℝ :=
  ☆(Arena.defect (A.tr B f) y x)

@[implicit_reducible] def D (x y : A.Register a) : ★ ℝ := ☆(Arena.D x y)

@[implicit_reducible] def shake (f : Hom A B) (x : A.Register a) (y : B.Register a) : ★ ℝ :=
  ☆(Arena.displacement (A.tr B f) y x)

@[implicit_reducible] def temp (t : Temp) (x : A.Register a) : ★ ℝ :=
  ☆(a.length x - t.l * width A.X)

@[implicit_reducible] def Caps (t : Temp) (x : A.Register a) : Prop :=
  ☆(Arena.Caps t.l t.u x)

abbrev baseAnchor (a : Arena) (d : DigitWindows.PairedData) (r : ℝ) : a d.X := a.anchor d.X r

@[implicit_reducible] def cold (a : ★ Arena) (t : Temp) (A : Wire) : A.Register a :=
  ☆(baseAnchor a A t.l)

@[implicit_reducible] def hot (a : ★ Arena) (t : Temp) (A : Wire) : A.Register a :=
  ☆(baseAnchor a A t.u)

@[implicit_reducible] def pack (x : A.Register a) (y : B.Register a) :
    (A.prod B).Register a :=
  ☆(x ⊠ y)

@[implicit_reducible] def low (x y : A.Register a) : A.Register a := ☆(Arena.lowOut x y)
@[implicit_reducible] def high (x y : A.Register a) : A.Register a := ☆(Arena.highOut x y)

end Wire.Register

open Wire.Register

variable [Arith M]

def Near (ρ : ★ ℝ) (x y : A.Register a) : Prop := Tiny (rd x y / sSqrt ρ)

def Free (ρ : ★ ℝ) (f : Hom A B) (x : A.Register a) (y : B.Register a) : Prop :=
  Tiny (fee f x y / ρ)

structure Live (ρ : ★ ℝ) (t : Temp) (x : A.Register a) : Prop where
  caps : x.Caps t
  free : Free ρ (.id A) x x
  free_neg : Free ρ (-Hom.id A) x x

open ValuedLattice

/-- Dictionary from the microscopic registers to a board.
Use `b.Rep x X`. -/
structure RegisterModel [ExactWireKit M] (ρ : ★ ℝ) (a : ★ Arena) (t : Temp) extends ValuedLattice ρ where
  good : t.Good
  obj {A : Wire} : A.Register a → Obj A
  covers {A : Wire} (X : Obj A) : ∃ x, Live ρ t x ∧ obj x = X
  size_obj {A : Wire} {x : A.Register a} (h : Live ρ t x) :
    size (obj x) = zoom (t.unit ρ) (x.temp t)
  arr_obj {A B : Wire} {x : A.Register a} {y : B.Register a}
    (h : Live ρ t x) (k : Live ρ t y) (f : Hom A B) :
    Arr f (obj x) (obj y) ↔ Free ρ f x y

namespace RegisterModel

variable [ExactWireKit M] {ρ : ★ ℝ} {t : Temp}

def Rep (b : RegisterModel ρ a t) (x : A.Register a) (X : b.Obj A) : Prop :=
  Live ρ t x ∧ b.obj x = X

lemma rep_obj (b : RegisterModel ρ a t) {x : A.Register a} (h : Live ρ t x) : b.Rep x (b.obj x) := ⟨h,rfl⟩

lemma exists_rep {b : RegisterModel ρ a t} (X : b.Obj A) : ∃ x, b.Rep x X := b.covers _

namespace Rep

variable {b : RegisterModel ρ a t}
variable {x : A.Register a} {y : B.Register a} {X : b.Obj A} {Y : b.Obj B}

lemma live (h : b.Rep x X) : Live ρ t x := h.1
lemma obj (h : b.Rep x X) : b.obj x = X := h.2
lemma caps (h : b.Rep x X) : x.Caps t := h.live.caps

lemma uniq (h : b.Rep x X) {X' : b.Obj A} (k : b.Rep x X') : X = X' :=
  h.obj.symm.trans k.obj

lemma size (h : b.Rep x X) : size X = zoom (t.unit ρ) (x.temp t) := by
  rw [← h.obj,b.size_obj h.live]

lemma arr (h : b.Rep x X) (k : b.Rep y Y) (f : Hom A B) :
    Arr f X Y ↔ Free ρ f x y := by rw [← h.obj,← k.obj,b.arr_obj h.live k.live]

end Rep
end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid
