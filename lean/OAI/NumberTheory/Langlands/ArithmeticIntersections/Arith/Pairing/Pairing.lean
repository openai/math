module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.MonoidalStructure

/-!
# Form pairings

Input to the map lifting theorem in the theory of arithmetic envelopes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

/-- A relation pairing forms on X with forms on gX. -/
abbrev Pairing (R S : Arith) (g : AF R.G S.G) :=
  ∀ X : R.G, Form X → Form (g X) → Prop

namespace Pairing

variable {g : AF R.G S.G}

/-- Closed under sum. -/
def Additive (P : Pairing R S g) : Prop :=
  ∀ ⦃X Y L L' M M'⦄, P X L L' → P Y M M' →
    P (bip X Y) (L.bip M) ((L'.bip M').reframe (g.bipIso X Y).symm)

/-- Degree compatibility (`a * old + b * rank`) on all rational cuts. -/
def Degree (P : Pairing R S g) (a b : ℝ) : Prop :=
  ∀ ⦃X L L'⦄, P X L L' → ∀ (U : Sb X), L.d U ≠ ⊥ →
    L'.d (g.sub U) = (a * (L.d U).toReal + b * R.rank U.obj : ℝ)

/-- Degree preservation on rational cuts. -/
def SameDegree (P : Pairing R S g) : Prop :=
  ∀ ⦃X L L'⦄, P X L L' → ∀ (U : Sb X), L.d U ≠ ⊥ → L'.d (g.sub U) = L.d U

/-- Closed under unit and tensor. -/
structure Monoidal (P : Pairing R S g) (t : g.Monoidal) : Prop where
  unit : P _ R.unit.form (S.unit.form.reframe t.unit)
  tensor : ∀ ⦃X Y L L' M M'⦄, P X L L' → P Y M M' →
    P (X ⊗ₒ Y) (L.tensor M) ((L'.tensor M').reframe (t.mul X Y))

/-- Domain. -/
def dom (P : Pairing R S g) (X : R.G) (L : Form X) : Prop :=
  ∃ L', P X L L'

/-- Every form of R is a saturated interval of some paired form. -/
def Spans (P : Pairing R S g) : Prop := Form.Spans P.dom

/-- Extend the pairing along corresponding saturated intervals. -/
def extend (P : Pairing R S g) : Pairing R S g := fun _ M M' =>
  ∃ X L L' q q', P X L L' ∧ L.Segment M q ∧ L'.Segment M' q' ∧
    (g.bipIso _ _).hom.push (g.sub q.rel) = q'.rel

end Pairing
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
