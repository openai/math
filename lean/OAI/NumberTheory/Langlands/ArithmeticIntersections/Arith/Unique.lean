module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.AF.Generates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Nat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso

/-!
# Based uniqueness

API statements for lifting comparisons along generating wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R S : Arith}

/-- Continuity on form spaces. -/
def AddMap.ContinuousForms (m : AddMap R S) : Prop :=
  ∀ X, Continuous (fun L : Form X => m.form L)

namespace BasedAddMap

variable {F : AF C R.B} {G H : AF C S.B} (m : BasedAddMap F G) (n : BasedAddMap F H)

/-- Match a comparison on wires. -/
def Fits (c : AT m.c n.c) (e : AT G H) : Prop :=
  ∀ X, c.app (F.bundle X).obj ≫ₐ (n.ciso X).hom =
      (m.ciso X).hom ≫ₐ S.obj.map (e.app X)

/-- Carry cuts along the comparison. -/
def Compatible (e : AT G H) : Prop :=
  ∀ ⦃X⦄ (p : (F.bundle X).Cut),
    (S.gen.map (e.app X)).push (m.cut p) ≤ n.cut p

end BasedAddMap

namespace BasedTMap

variable [Tensor C] {F : TFun C R.B} {G : TFun C S.B}

/-- Isomorphism agreeing with the constants. -/
structure Iso (m n : BasedTMap F G) extends TMap.Iso m.toTMap n.toTMap where
  fits (X : C) :
    (c.app (F.bundle X).obj).hom ≫ₐ (n.ciso X).hom = (m.ciso X).hom

end BasedTMap

/-- Transformations under wire generation.

If using completion, existence assumes continuous maps on forms. For `Map`
and more generally `Affine`, this is automatic. -/
class BasedUniqueAPI : Prop where
  /-- Extensionality for arbitrary additive maps on coherent category. -/
  at_ext {C : Ac.{0}} {R S : Arith} {F : AF C R.B} (m n : AddMap R S)
      {close : Bool} {a b : AT m.c n.c} :
    F.FormGenerates close →
    (∀ X, a.app (F.bundle X).obj = b.app (F.bundle X).obj) → a = b
  /-- Lift a comparison respecting generic cuts. -/
  additive {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {G H : AF C S.B}
      (m : BasedAddMap F G) (n : BasedAddMap F H) (e : AT G H) {close : Bool} :
    F.FormGenerates close →
    (close = true → m.ContinuousForms) →
    (close = true → n.ContinuousForms) →
    m.Compatible n e →
    ∃ c g, m.Square n.toAddMap c g ∧ m.Fits n c e
  /-- Lift a tensor isomorphism respecting generic cuts. -/
  tensor {C : Ac.{0}} [Tensor C] {R S : Arith} {F : TFun C R.B} {G H : TFun C S.B}
      (m : BasedTMap F G) (n : BasedTMap F H) (e : TI G H) {close : Bool} :
    F.FormGenerates close →
    (close = true → m.ContinuousForms) →
    (close = true → n.ContinuousForms) →
    (∀ ⦃X⦄ (p : (F.bundle X).Cut),
      (S.gen.map (e.app X).hom).push (m.cut p) = n.cut p) →
    ∃ i : TMap.Iso m.toTMap n.toTMap, ∀ X,
      (i.c.app (F.bundle X).obj).hom ≫ₐ (n.ciso X).hom =
        (m.ciso X).hom ≫ₐ S.obj.map (e.app X).hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
