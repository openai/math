module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.LMS.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.GaussianDefs

/-! # Binary permutations (`realization:T:binary`)

Formulation stronger than [SP] (Paper 1 bibliography), §4.3
"Binary permutations":

* The register Functor `regs` is defined even for arbitrary finite
  nonempty sets as labels. Neutral, rank one. In particular the
  binary register for label `bit`.
* Use binary words represented by trees of products (e.g.
  `bit.prod (bit.prod bit)` for three bits). The corresponding rows
  are a model of tensor powers; more precisely `regs` gives the
  strong symmetric monoidal coherence data.
* A permutation is just a `Lab.Gate` (since in `finiteKit` the map
  condition is trivial). Its action is by the `Row.Iso` image under
  `regs`. Flags below are points of `generic`, with scores
  `row.toScore`.
* `c A t` specifies the uniform product at any temperature t.
  See Rail for tensor identification, invariance and control
  (for every ordered pair of temperatures on two blocks). Use 1
  as +, 0 (origin) as 0 and −1 as −.
* Pair law not just for two resulting flags after products then
  permutations but arbitrary finite iteration of those operations.

Existence in the prescribed arithmetic: see `BinaryExists`.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Binary
open Arith ProbabilityTheory

def bit := Lab.ofFinite Bool

variable {R : Arith} [Coherent R]

structure Palette (R : Arith) [Coherent R] where
  regs : Regs finiteKit.groupoid R
  c (A : Lab finiteKit) : ℝ → R.generic (regs.row A)

namespace Palette
variable (P : Palette R)
abbrev Flag (A : Lab finiteKit) := R.generic (P.regs.row A)

inductive Painted : {A : Lab finiteKit} → P.Flag A → Prop
  | c (A t) : Painted (P.c A t)
  | gate {A B : Lab finiteKit} (e : Lab.Gate A B) {x : P.Flag A} :
      Painted x → Painted (R.generic.act (P.regs.iso e) x)
  | mul {A B : Lab finiteKit} {x : P.Flag A} {y : P.Flag B} :
      Painted x → Painted y →
      Painted (R.generic.act (P.regs.mulIso A B) (R.generic.mul x y))

def score {A} (x : P.Flag A) := (P.regs.row A).toScore x

structure Valid : Prop where
  rail : R.generic.Rail P.regs.toSGFun P.c
  score (t : ℝ) :
    (P.score (P.c bit t)).law = gaussianReal 0 (t^2 * Real.log 2).toNNReal
  dist : dist (P.c bit 1) (P.c bit (-1)) = 2 * √(Real.log 2)
  height (A t) : R.rowCost (P.c A t) = 0
  pair {A} (x y : P.Flag A) : P.Painted x → P.Painted y →
    ∃ v w c, GaussianPair ((P.score x).toScore.pairLaw (P.score y)) v w c

end Palette
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Binary
