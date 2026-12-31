module

public import OAI.NumberTheory.Langlands.ED.Width
public import OAI.NumberTheory.Langlands.ED.K0

/-!
# Division-line catalogue (thin interface)

We work over a fixed algebraic closure of the rationals and use finitely many marks
indexed by a finite type `d`. Widths are Hermitian matrices with Gaussian rational
entries. `[Division]` exposes just data of maps between width lines on the division tower,
including the two sections giving the basic pencils. The division tower itself, proofs
of the laws, and the canonical way to furnish this data are to be provided separately.
Downstream APIs depending on the specific division tower parameterize over
`[Division]` to avoid rebuild dependencies. This parameter is to be instantiated at
closure with the genuine data of the prescribed elliptic curve. Any assumptions used to
constrain this parameter must ultimately be proved for that instance.

Here and below "square" of a row `x` means the width `xᴴ x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped Classical

/-- Twice the square of the `i`-th coordinate row. -/
def axis {d : Type} (i : d) : Width d :=
  (2 : ℚ) • Width.sq (Pi.single i 1 : d → GaussRat)

/-- A thin interface to division lines. `Arrow W V` denotes the maps `L_W ⟶ L_V`. -/
class Division where
  Arrow {d : Type} [Fintype d] (W V : Width d) : Type
  [group {d : Type} [Fintype d] (W V : Width d) : AddCommGroup (Arrow W V)]
  [vector {d : Type} [Fintype d] (W V : Width d) : Module K0 (Arrow W V)]
  [countable {d : Type} [Fintype d] (W V : Width d) : Countable (Arrow W V)]
  id {d : Type} [Fintype d] (W : Width d) : Arrow W W
  /-- Composition, in diagrammatic order. -/
  comp {d : Type} [Fintype d] {W V U : Width d} : Arrow W V → Arrow V U → Arrow W U
  /-- Tensor product. -/
  tensor {d : Type} [Fintype d] {W W' V V' : Width d} :
    Arrow W W' → Arrow V V' → Arrow (W + V) (W' + V')
  /-- External tensor product. -/
  box {d d' : Type} [Fintype d] [Fintype d'] {W W' : Width d} {V V' : Width d'} :
    Arrow W W' → Arrow V V' → Arrow (W.sum V) (W'.sum V')
  /-- Pullback. -/
  pull {d d' : Type} [Fintype d] [Fintype d'] {W V : Width d} (T : Matrix d d' GaussRat) :
    Arrow W V → Arrow (W.pull T) (V.pull T)
  /-- Basic pencil: section 1. -/
  s {d : Type} [Fintype d] (W : Width d) (i : d) : Arrow W (W + axis i)
  /-- Basic pencil: section u (the coordinate function). -/
  t {d : Type} [Fintype d] (W : Width d) (i : d) : Arrow W (W + axis i)

attribute [instance_reducible] Division.group Division.vector
attribute [instance] Division.group Division.vector Division.countable

end OAI.NumberTheory.Langlands.ED
