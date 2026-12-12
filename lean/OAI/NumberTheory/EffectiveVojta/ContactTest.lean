module

public import OAI.NumberTheory.EffectiveVojta.ReductionModel

/-!
# Elementary contact test

A positive test requires every nonzero guard to evaluate to a unit.
The guards may exclude more places than the specified finite set.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

namespace ContactCode

variable {F : Type} [Field F]

def Integral (O : F → Prop) (ys : List F) : Prop := ∀ y ∈ ys, O y
def Unit (O : F → Prop) (y : F) : Prop := y ≠ 0 ∧ O y ∧ O y⁻¹
def Maximal (O : F → Prop) (y : F) : Prop := O y ∧ ¬ Unit O y

/-- Guards pass at this place. -/
def Pass (C : ContactCode) (β : F) (O : F → Prop) : Prop :=
  ∀ g ∈ C.guards, g.eval β = 0 ∨ Unit O (g.eval β)

def Adjust (proj : Bool) (ys zs : List F) : Prop :=
  if proj then ∃ a : F, a ≠ 0 ∧ zs = ys.map (a * ·) ∧ 1 ∈ zs
  else zs = ys

/-- Test one equation on integral coordinates. In homogeneous mode we
also ask for evidence the equation has a coefficient of norm ≥ 1
(unnecessary if its value on our coordinates is already zero). The
evidence is another integral tuple giving a unit value; this is easier
to describe than tracking individual coefficients. -/
def Check (proj : Bool) (β : F) (O : F → Prop) (zs : List F) (b : Poly) : Prop :=
  Maximal O (b.eval β zs) ∧
    (proj = true → b.eval β zs ≠ 0 →
      ∃ ws : List F, ws.length = zs.length ∧ Integral O ws ∧ Unit O (b.eval β ws))

def Test (C : ContactCode) (β : F) (xs : List F) (O : F → Prop) : Prop :=
  C.Pass β O ∧
  ∃ piece ∈ C.charts, ∃ ys ∈ piece.1.eval β xs, ∃ zs : List F,
    Adjust C.projective ys zs ∧ Integral O zs ∧
      ∀ b ∈ piece.2, Check C.projective β O zs b

end ContactCode

/-- Two directions for correctness of the contact test.
* At standard points, places of positive test are actual contacts.
* At valuation rings on extension fields F, if k maps into the ring,
  a point specializing into D triggers positive test.

In both cases, although we will test specialization in the target,
the *generic* (F-valued) point must lie on the source patch. -/
structure TestCorrect (π : X ⟶ Sp k) (D : Set X)
    (hit : ∀ {F : Type} [Field F] [NumberField F], X.pt F → FinPlace F → Prop)
    (α : k) (p : Patch π) (C : ContactCode) : Prop where
  std {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (hx : x.support ∈ p.U) (w : FinPlace F) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (fun a => w.abv a ≤ 1) →
    hit x w
  val {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ p.U)
    (R : ValuationSubring F) (y : X.pt R)
    (hy : y.map R.subtype = x) (hD : y.support ∈ D) :
    C.Test ((π.pt x).toRingHom α) (p.coord x) (fun a => a ∈ R)

end OAI.NumberTheory.EffectiveVojta
