module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Space

/-!
# A relation for checking the Galois action

We compare singular cohomology at two embeddings of Qbar.
For finite cyclic coefficients, singular cochains (as a presheaf of
complexes) realize étale cohomology on the smooth site. Thus one can
check that classes match by zigzags of objectwise quasi-isomorphisms,
normalizing the value of the unit. This file defines that language.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

set_option autoImplicit false


namespace Reader

abbrev geo (X : Space ℚ) := X.bc (algebraMap ℚ Qbar)

abbrev Site := {X : Space Qbar // X.OnSite}

abbrev Geo (X : Space ℚ) (h : X.Nice) : Site := ⟨geo X, h.2⟩

end Reader

abbrev Test.term (D : Test) (i : D.I) : Reader.Site := ⟨D.X i, D.onSite i⟩

namespace Reader

/-- Complex of abelian groups, in degrees ≥ 0.
A is the direct sum of the terms; part i projects onto degree i. -/
structure Cochains where
  A : Type
  [group : AddCommGroup A]
  d : A →+ A
  part : ℤ → A →+ A
  sq (x) : d (d x) = 0
  shift (i x) : part i (d x) = d (part (i-1) x)
  proj (i j x) : part i (part j x) = if i = j then part i x else 0
  span (x) : ∃ s : Finset ℤ, ∑ i ∈ s, part i x = x
  low : ∀ i < 0, ∀ x, part i x = 0

attribute [instance] Cochains.group

namespace Cochains

variable (C : Cochains)

def Deg (i : ℤ) (x : C.A) : Prop := C.part i x = x
def Cocycle (i : ℤ) (x : C.A) : Prop := C.Deg i x ∧ C.d x = 0
def Boundary (i : ℤ) (x : C.A) : Prop := ∃ y, C.Deg (i-1) y ∧ C.d y = x

end Cochains

/-- Presheaf of complexes on smooth quasi-projectives. -/
structure Theory where
  obj : Site → Cochains
  pull (X Y : Site) (f : X.val.Hom Y.val) : (obj Y).A →+ (obj X).A
  deg (X Y f i y) : (obj Y).Deg i y → (obj X).Deg i (pull X Y f y)
  chain (X Y f y) : pull X Y f ((obj Y).d y) = (obj X).d (pull X Y f y)
  id (X x) : pull X X (.id _) x = x
  comp (X Y Z f g z) : pull X Z (.comp g f) z = pull X Y f (pull Y Z g z)

namespace Theory
variable (T : Theory)

abbrev objQ (X : Space ℚ) (h : X.Nice) := T.obj (Geo X h)

def pullQ {X Y : Space ℚ} (hX : X.Nice) (hY : Y.Nice) (f : X.Hom Y) :
    (T.objQ Y hY).A →+ (T.objQ X hX).A :=
  T.pull _ _ (f.bc (algebraMap ℚ Qbar))

variable (D : Test)

abbrev Total := ∀ i, (T.obj (D.term i)).A

def Deg (n : ℤ) (x : T.Total D) : Prop :=
  ∀ i, (T.obj (D.term i)).Deg (n - D.deg i) (x i)

/-- Signed vertical plus horizontal differential. -/
def d (x : T.Total D) : T.Total D := fun i =>
  let v := (T.obj (D.term i)).d (x i)
  (if Even (D.deg i) then v else -v) +
    ∑ e, D.c i e •
      T.pull (D.term i) (D.term (D.dst i e)) (D.arrow i e) (x (D.dst i e))

def Cocycle (n : ℤ) (x : T.Total D) : Prop := T.Deg D n x ∧ T.d D x = 0

def Boundary (n : ℤ) (x : T.Total D) : Prop :=
  ∃ y, T.Deg D (n-1) y ∧ T.d D y = x

end Theory

/-- A theory with two classes: one on the diagram, and a degree-zero
one on an anchor P (the point) for normalization. -/
structure Stage (D : Test) (P : Site) (n : ℤ) where
  T : Theory
  x : T.Total D
  cocycle : T.Cocycle D n x
  u : (T.obj P).A
  zeroCocycle : (T.obj P).Cocycle 0 u

/-- Quasi-isomorphism of complexes. -/
structure QI (C E : Cochains) (f : C.A →+ E.A) : Prop where
  deg (i x) : C.Deg i x → E.Deg i (f x)
  chain (x) : f (C.d x) = E.d (f x)
  inj (x) : C.d x = 0 → (∃ y, E.d y = f x) → ∃ z, C.d z = x
  surj (y) : E.d y = 0 → ∃ x, C.d x = 0 ∧ ∃ z, E.d z = y - f x

variable {D : Test} {P : Site} {n : ℤ}

/-- Arrow in zigzag: natural objectwise quasi-isomorphism
sending both classes to the new ones. -/
def Step (a b : Stage D P n) : Prop :=
  ∃ f : ∀ X, (a.T.obj X).A →+ (b.T.obj X).A,
    (∀ X, QI _ _ (f X)) ∧
    (∀ X Y g y, f X (a.T.pull X Y g y) = b.T.pull X Y g (f Y y)) ∧
    b.T.Boundary D n ((fun i => f (D.term i) (a.x i)) - b.x) ∧
    f P a.u = b.u

def Joined (a b : Stage D P n) : Prop := Relation.EqvGen Step a b

end Reader
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
