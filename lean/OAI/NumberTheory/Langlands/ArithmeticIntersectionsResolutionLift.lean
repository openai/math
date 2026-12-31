module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.AF.Generates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact

/-!
# Lift from generic cuts on wires

Part of the coherent-envelope theory. A PP homomorphism on generic cuts which
has an affine degree law on rational wire cuts lifts to a based map if the wires
span the source. No slope assumption. Tensor-compatible version.

`BasedLiftAPI false`: exact generation. `BasedLiftAPI true`: allow generation
up to closure in the form metric; target must be complete for that metric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

variable {C : Ac.{0}} {R S : Arith}

/-- Generic cuts on wires. -/
abbrev AF.cutPP (F : AF C R.B) : PP C := (F.seq R.gen).pp

namespace ArithmeticIntersections.Arith

variable {F : AF C R.B} {G : AF C S.B}

/-- Degree law on all rational cuts in wires. -/
def CutAffine (F : AF C R.B) (G : AF C S.B)
    (h : F.cutPP.Hom G.cutPP) (a b : ℝ) : Prop :=
  ∀ ⦃X⦄ (p : (F.bundle X).Cut), (F.bundle X).d p ≠ ⊥ →
    (G.bundle X).d (h p) = ((a * ((F.bundle X).d p).toReal + b * R.rank p.obj : ℝ) : EReal)

/-- Effect of based map on generic cuts given by h. -/
def BasedAddMap.Realizes (m : BasedAddMap F G)
    (h : F.cutPP.Hom G.cutPP) : Prop :=
  ∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = h p

/-- Lifting theorem for wire-generated arithmetic maps. -/
class BasedLiftAPI (close : Bool) : Prop where
  additive {C : Ac.{0}} {R S : Arith} (F : AF C R.B) (G : AF C S.B)
      (h : F.cutPP.Hom G.cutPP) {a b : ℝ} :
    F.FormGenerates close → (close = true → S.FormComplete) →
    CutAffine F G h a b →
    ∃ m : BasedAddMap F G, m.Realizes h ∧ m.Affine a b
  tensor {C : Ac.{0}} [Tensor C] {R S : Arith} (F : TFun C R.B) (G : TFun C S.B)
      (h : (R.wireOver F).Hom (S.wireOver G)) {a : ℝ} :
    F.FormGenerates close → (close = true → S.FormComplete) →
    CutAffine F.toAF G.toAF h a 0 →
    (R.wireOver F).ten.Compat (S.wireOver G).ten h →
    ∃ m : BasedTMap F G, m.Realizes h ∧ m.Affine a 0
  map {C : Ac.{0}} [Tensor C] {R S : Arith} (F : TFun C R.B) (G : TFun C S.B)
      (h : (R.wireOver F).Emb (S.wireOver G)) :
    F.FormGenerates close → (close = true → S.FormComplete) →
    (∀ ⦃X⦄ (p : (F.bundle X).Cut), (F.bundle X).d p ≠ ⊥ →
      (G.bundle X).d (h p) = (F.bundle X).d p) →
    ∃ m : BasedMap F G, m.Realizes h.toHom

class BasedLifts : Prop where
  api : ∀ close, BasedLiftAPI close

attribute [instance] BasedLifts.api

def AddMap.ScalesRank (m : AddMap R S) (r : ℝ) : Prop :=
  ∀ X, S.rank (m.g X) = r * R.rank X

/-- Reflects rationality of cuts. -/
def AddMap.ReflectsRat (m : AddMap R S) : Prop :=
  ∀ (A : R.Bundle) (p : A.Cut), (m.bundle A).Rational (m.g.sub p) → A.Rational p

/-- Criteria on wires for properties of a based map. -/
class BasedTestAPI : Prop where
  scales_rank {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {G : AF C S.B}
      (m : BasedAddMap F G) {r : ℝ} :
    (F.seq R.gen).SubquotDense →
    (∀ ⦃X⦄ (p : (F.bundle X).Cut), S.rank (m.cut p).obj = r * R.rank p.obj) →
    m.ScalesRank r
  reflects_rat {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {G : AF C S.B}
      (m : BasedAddMap F G) {close : Bool} :
    F.FormGenerates close →
    (∀ ⦃X⦄ (p : (F.bundle X).Cut),
      (G.bundle X).Rational (m.cut p) → (F.bundle X).Rational p) →
    m.ReflectsRat
  cutExact {C : Ac.{0}} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
      (m : BasedMap F G) {close : Bool} :
    F.FormGenerates close →
    (∀ ⦃X⦄ (p : (F.bundle X).Cut), (G.bundle X).d (m.cut p) = (F.bundle X).d p) →
    m.CutExact

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
