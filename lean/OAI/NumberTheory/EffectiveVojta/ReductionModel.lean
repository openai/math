module

public import OAI.NumberTheory.EffectiveVojta.AffinePatch
public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant

/-!
# Contact data: model option

This file forms part of the statement only.

`ModelContact`: exactly the model in Theorem A. Uses
`Vojta.Geometry.ReductionModel` for the proper model and specifies an arbitrary
closed target in that model with the given generic support. We only need
the underlying closed set of the input closed subscheme (conversely
one can use the reduced closed subscheme). Its `hit` predicate uses the
actual reduction of the point, as in `Vojta.Geometry.ReductionModel.contact`.
No flatness hypothesis, no requirement to take schematic closure.

`ContactCode`: the finite data used for contact (tags for model and
homogeneous modes, shared data type; homogeneous mode specified
elsewhere). The `Presented` relation below says the code contains the
relevant part of an affine presentation of the model data:

* A list covering exclusions. Think generators of excluded prime
  ideals, or just underlying rational primes.
* For each model chart: the recipe for the graph on field points
  (source patch to model chart), and the equations of the target,
  in chart coordinates. We only need equations for the *support*.

Concretely for model chart `U` use, on the given source patch, equations
for the graph into the generic fibre of `U`; a one-clause recipe (auxiliary
variables: coordinates in `U`) directly handles graph equations. Local
chart presentations can likewise use polynomial formulas with
auxiliary variables. We must cover all source points mapping into
`U`: if only a map into a different chart is presented at such a point,
include target chart transitions to `U`.

All polynomials are coded using the primitive element α of k.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} {D : Set X}

/-- The finite data used for contact. -/
abbrev ContactCode := List Coeff × Bool × List (Recipe × List Poly)

namespace ContactCode

def guards (C : ContactCode) : List Coeff := C.1
def projective (C : ContactCode) : Bool := C.2.1
def charts (C : ContactCode) : List (Recipe × List Poly) := C.2.2

/-- Data covering exclusions: at each excluded place some guard
is nonzero but not a local unit. -/
def Omits (C : ContactCode) (α : k) (S : Finset (FinPlace k)) : Prop :=
  ∀ v ∈ S, ∃ g ∈ C.guards, g.eval α ≠ 0 ∧ v.abv (g.eval α) ≠ 1

end ContactCode

/-- Model with closed target.
Inherits the finite set `S` of excluded finite places. -/
structure ModelContact (π : X ⟶ Sp k) (D : Set X)
    extends OAI.NumberTheory.Vojta.Geometry.ReductionModel π where
  target : Set Y
  closed : IsClosed target
  preimage : j ⁻¹' target = D

namespace ModelContact

/-- Nonexcluded contact. The existence test for a lift uses the
valuation subring (localization at w). -/
def hit (m : ModelContact π D)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) (w : FinPlace F) : Prop :=
  w.comap (π.pt x).toRingHom ∉ m.S ∧
  ∃ y : m.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = m.j.pt x ∧ y.support ∈ m.target

/-- A list of polynomials over the model base, in coordinates of a chart,
cuts out the target support there. (`b` vanishes at `y` iff its germ is
not a unit.) -/
def Equations (m : ModelContact π D) (q : Patch m.model)
    (B : List (MvPolynomial (Fin q.n) (OAI.NumberTheory.Vojta.Geometry.countingBase m.S))) : Prop :=
  ∀ y ∈ q.U, (y ∈ m.target ↔ ∀ b ∈ B, ¬ IsUnit (q.eval b y))

/-- The recipe describes on field points exactly the graph
from `p` to the (generic fibre of the) model chart `q`. -/
def Graph (m : ModelContact π D) (α : k) (p : Patch π) (q : Patch m.model)
    (r : Recipe) : Prop :=
  ∀ {F : Type} [Field F] (x : X.pt F), x.support ∈ p.U →
    ∀ ys : List F,
      (ys ∈ r.eval ((π.pt x).toRingHom α) (p.coord x) ↔
        (m.j.pt x).support ∈ q.U ∧ ys = q.coord (m.j.pt x))

/-- A piece represents the graph and equations on a model chart. -/
def ChartAt (m : ModelContact π D) (α : k) (p : Patch π) (q : Patch m.model)
    (piece : Recipe × List Poly) : Prop :=
  m.Graph α p q piece.1 ∧
  ∃ B, m.Equations q B ∧
    piece.2.map (fun b => b.val α q.n) =
    B.map (MvPolynomial.map (OAI.NumberTheory.Vojta.Geometry.countingBase m.S).val.toRingHom)

/-- Contact input promise (model mode). Each listed piece represents
a model chart; represented charts cover the model. -/
structure Presented (m : ModelContact π D) (α : k) (p : Patch π)
    (C : ContactCode) : Prop where
  flag : C.projective = false
  omits : C.Omits α m.S
  chart : ∀ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece
  cover : ∀ y : m.Y, ∃ piece ∈ C.charts, ∃ q, m.ChartAt α p q piece ∧ y ∈ q.U

end ModelContact

end OAI.NumberTheory.EffectiveVojta
