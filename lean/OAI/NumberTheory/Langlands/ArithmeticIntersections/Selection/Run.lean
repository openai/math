module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.LMS.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Casting
public import OAI.NumberTheory.Langlands.GaussianDefs

/-!
# An arithmetic performance

Lines are generic anchors. Data are in arithmetic spaces only,
so may be further transported/selected.

Stacks of such performances:
* Tapes on preselection stages: performances indexed by time.
* Physical systems: performances indexed by rate.

A level budget is an additional bound on costs of generic cuts.
For performances printed via Gaussian lifts, it follows
from the level formula.

Correctness as regards a script will also involve local
performance checks (after specialization).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith Meters ProbabilityTheory

section
variable {R : Arith} [Coherent R] {A : Row R.B}

/-- In our applications A is neutral dimension-one. The budget
uses an upper bound `H` (on the height), since that version
persists. At variance zero this uses zero bound on cut costs
(which in this case are zero by neutrality). -/
def LevelBudget (x : R.generic A) (H : ℝ) : Prop :=
  ∀ s : ℝ, -A.bdl.d ((A.toScore x).ge s) ≤
    (gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s * H : ℝ)
end

variable {K : LabelKit} {R : Arith}

/-- Generic anchor line requirements. -/
structure LineReq [Coherent R] {F : Regs K.groupoid R}
    (c : ∀ A, ℝ → R.generic (F.row A)) (rate : Lab K → ℝ) : Prop where
  rail : LMS.Rail R.generic F.toSGFun c
  speed (A) : dist (c A 1) 0 ^ 2 = rate A
  gaussian (A r) : displacement 0 (c A r) = gaussianReal 0 (dist (c A r) 0 ^ 2).toNNReal
  clear (A r) : R.rowCost (c A r) = 0

variable [HaveSys]

structure Run (B : Base) [LengthComplete B.R.G] (T : Script K) (F : Regs K.groupoid B.R) where
  line (A : Lab K) : ℝ → B.R.generic (F.row A)
  sample {p : Nat.Primes} (i : T.samples.Name p) :
    (B.prime p).system (F.row (T.samples.lab i))
  shot (i : T.shots.Name) : B.R.generic (F.row (T.shots.lab i))

namespace Run

variable {B : Base} {T : Script K} {F : Regs K.groupoid B.R}

def eval [LengthComplete B.R.G] (P : Run B T F)
    {p} (ω : (B.prime p).Eval) (i : T.samples.Name p) :
    ω.system (F.row (T.samples.lab i)) :=
  (B.prime p).sections.rep (P.sample i) ω

variable [Coherent B.R]

/-- Level budgets on shots. -/
def Level (P : Run B T F) (k : PosReal) : Prop :=
  ∀ i, ∀ b ∈ T.shots.budget i, LevelBudget (P.shot i) (k.val * b)

/-- The requirements besides the script's local tests. -/
structure Fired (P : Run B T F) (E : Set Nat.Primes) (rate : Lab K → ℝ) (k : PosReal) :
    Prop where
  lines : LineReq P.line (fun A => k.val * rate A)
  smooth {p} (hp : p ∈ E) (i : T.samples.Name p) : (B.prime p).sections.Good (P.sample i)
  sampleGaussian {p} (hp : p ∈ E) (ω : (B.prime p).Eval) (i : T.samples.Name p) :
    displacement 0 (P.eval ω i) = gaussianReal 0 (dist (P.eval ω i) 0 ^ 2).toNNReal
  shotGaussian (i) :
    displacement 0 (P.shot i) = gaussianReal 0 (dist (P.shot i) 0 ^ 2).toNNReal
  height (i) (b : ℝ) (hb : b ∈ T.shots.budget i) : B.R.rowCost (P.shot i) ≤ (k.val * b : ℝ)

end Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

