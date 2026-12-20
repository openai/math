module

public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Eul
variable {T : Tower} {C : Sheet}

namespace Pen

/-- Euler polynomial of a pencil module with respect to an additive invariant.
By interpolation. Use when `F` is `Ex` with nonempty domain. -/
def ep (F : Pen T C) (ν : C.Ob → ℝ) : Poly (HMat ℕ) :=
  fit F.supp F.dom (fun w => ν (F.obj w))

/-- Additive on short exact sequences of objects in a given class. -/
structure AdditiveOn (P : C.Ob → Prop) (ν : C.Ob → ℝ) : Prop extends KClosed P where
  shortExact {f g : C.Arr} : ShortExact f g → P f.src → P f.tgt → P g.tgt →
    ν f.tgt = ν f.src + ν g.tgt

end Pen

/-- Proposed quaternionic tests, including their products indexed by edge batches. -/
abbrev Tests (T : Tower) (C : Sheet) :=
  Finset Edge → Pen T C

namespace Tests

variable (Y : Tests T C)

/-- Push to another sheet; for use in particular along strong extensions. -/
def push {C' : Sheet} (L : C.Map C') : Tests T C' :=
  fun S => (Y S).push L

/-- Test Euler system. -/
def ep (ν : C.Ob → ℝ) : PSys :=
  fun S => (Y S).ep ν

/-- In a length category, test Euler system. -/
abbrev J [C.Length] := Y.ep Ob.rk

variable [C.Tensor] [C.Linear KB]

/-- System of external products of two-mark pencils. -/
structure Valid : Prop where
  fine {S} : Batch S → (Y S).Fine
  supp {S} : Batch S → (Y S).supp = footprint S
  diag (e : Edge) {a b : ℚ} : 0 < a+b →
    a • HMat.diagId {e.a} + b • HMat.diagId {e.b} ∈ (Y {e}).dom
  product {S T} : Batch S → Batch T → Disjoint (footprint S) (footprint T) →
    (Y (S ∪ T)).Product (Y S) (Y T)
  emp : (Y ∅).IsOne

/-- Quaternionic test family in a length category. -/
structure Good [C.Length] : Prop extends Y.Valid where
  test : Test Y.J

/-- Compatibility of tests with an object predicate P (e.g. bundles;
local objects; or trivially true) and additive invariant on that part.
It requires stability under tensoring with test values, and multiplicativity
with test Eulers. No compatibility is asked regarding tensors of two
objects in P.

For example, in a coherent sheet the tests can take values in neutrals;
then for J take their rank polynomial system. In that case compatibility
holds for P everything with rank or degree, but also e.g. for a local
length scaling under neutral tensors.
-/
structure Tuned (J : PSys) (P : C.Ob → Prop) (ν : C.Ob → ℝ) : Prop
    extends Y.Valid, Pen.AdditiveOn P ν where
  test : Test J
  flat {S} : Batch S → (Y S).All Ob.Flat
  pure {S} : Batch S → ∀ X, ((Y S).tensR X).Ex
  closed {X S u} : P X → Batch S → u ∈ (Y S).dom → P (X * (Y S).obj u)
  scale {X S u} : P X → Batch S → u ∈ (Y S).dom →
    ν (X * (Y S).obj u) = ν X * J S u

end Tests

namespace Pen

variable [C.Tensor]

/-- Euler system extended by tests. -/
def extSys (F : Pen T C) (Y : Tests T C) (ν : C.Ob → ℝ) : PSys :=
  fun S => (F.prod (Y S)).ep ν

/-- Quaternionic Gram for invariant ν, at width W supported on `F.supp`. -/
def gram (F : Pen T C) (Y : Tests T C) (ν : C.Ob → ℝ) (W : HMat ℕ) : HMat ℕ :=
  Eul.gram F.supp (F.extSys Y ν) W

end Pen

end OAI.NumberTheory.BSD.RADCOM
