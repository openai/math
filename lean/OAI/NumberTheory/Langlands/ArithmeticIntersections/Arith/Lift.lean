module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing.Pairing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Over
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms

/-!
# The map lifting theorem (API)

Given a pairing of forms (see `Pairing`) over exact `g`, with

* closure under sums,
* agreement of degrees on rational cuts, up to an affine change,
* spanning the source via saturated intervals,

there is an `AddMap` over g respecting the pairing, with the same degree
compatibility. Similarly respecting tensor if g monoidal and the pairing is
closed under unit and tensor.

In particular, this gives functoriality of the arithmetic envelope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith}

/-- The map respects the pairing. -/
def AddMap.Agrees (m : AddMap R S) (P : Pairing R S m.g) : Prop :=
  ∀ ⦃X L L'⦄, P X L L' → m.form L = L'

/-- Map lifting theorem. -/
class LiftAPI : Prop where
  additive {R S : Arith} (g : AF R.G S.G) (P : Pairing R S g) {a b} :
    g.Exact → P.Additive → P.Degree a b → P.Spans →
    ∃ m : AddOver R S g, m.map.Agrees P ∧ m.map.Affine a b
  tensor {R S : Arith} (g : TFun R.G S.G) (P : Pairing R S g.toAF) {a b} :
    g.toAF.Exact → P.Additive → P.Degree a b → P.Spans → P.Monoidal g.monoidal →
    ∃ m : TOver R S g, m.map.Agrees P ∧ m.map.Affine a b
  map {R S : Arith} (g : TFun R.G S.G) (P : Pairing R S g.toAF) :
    g.toAF.Exact → (∀ X, S.rank (g X) = R.rank X) →
    P.Additive → P.SameDegree → P.Spans → P.Monoidal g.monoidal →
    ∃ m : MapOver R S g, m.map.Agrees P

/-- Auxiliary results on extending a pairing along intervals. -/
class PairingAPI : Prop where
  le_extend {R S : Arith} {g : AF R.G S.G} (P : Pairing R S g) :
    g.Exact → ∀ ⦃X L L'⦄, P X L L' → P.extend X L L'
  extend_additive {R S : Arith} {g : AF R.G S.G} {P : Pairing R S g} :
    g.Exact → P.Additive → P.extend.Additive
  extend_degree {R S : Arith} {g : AF R.G S.G} {P : Pairing R S g} {a b} :
    g.Exact → P.Degree a b → P.extend.Degree a b
  extend_dom {R S : Arith} {g : AF R.G S.G} {P : Pairing R S g} {a b} :
    g.Exact → P.Degree a b → ∀ ⦃X L Y M⦄, P.dom X L → L.Interval M → P.extend.dom Y M
  extend_monoidal {R S : Arith} {g : AF R.G S.G} {P : Pairing R S g} {t} :
    g.Exact → P.Monoidal t → P.extend.Monoidal t
  sameDegree_iff {R S : Arith} {g : AF R.G S.G} (P : Pairing R S g) :
    P.SameDegree ↔ P.Degree 1 0
  integral {R S : Arith} {g : AF R.G S.G} {P : Pairing R S g} {a b} :
    g.Exact → P.Additive → P.Degree a b →
    ∀ ⦃X Y L L' M M'⦄, P X L L' → P Y M M' →
      ∀ ⦃f⦄, L.Integral M f → L'.Integral M' (g.map f)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
