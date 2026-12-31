module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage
public import OAI.NumberTheory.Langlands.GridPrint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script

/-!
# Stage payloads recorded as arithmetic points

`Tape.Fired` are the requirements per site; validity additionally
checks the meter comparisons on the stage.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Meters Arith

variable {B : Base} {K : LabelKit} {o : Loom K}

namespace Stage

variable [LengthComplete B.R.G] (S : Stage B o) {T : LMS B.R.B} {A : Lab K}

/-- Power identity at one slice. -/
def Combines (x : ∀ t, T (S.row t A)) (d : Slice) : Prop :=
  o.grid.Combines S.proto.toSGFun x d

/-- Power coherence for selection. -/
def Woven (x : ∀ t, T (S.row t A)) : Prop :=
  o.grid.Coherent S.proto.toSGFun x

end Stage

variable [HaveSys]

structure Tape [LengthComplete B.R.G] (S : Stage B o) (T : Script K) where
  sample (t : PosReal) {p : Nat.Primes} (i : T.samples.Name p) :
    (B.prime p).system (S.row t (T.samples.lab i))
  shot (t : PosReal) (i : T.shots.Name) :
    B.R.generic (S.row t (T.shots.lab i))

namespace Tape

variable {T : Script K}

section
variable [LengthComplete B.R.G] {S : Stage B o}

/-- Matching a tape (unneeded fields can differ). -/
structure Agrees (P Q : Tape S T) (E : Set Nat.Primes) : Prop where
  sample (t) {p} (hp : p ∈ E) (i : T.samples.Name p) : P.sample t i = Q.sample t i
  shot (t i) : P.shot t i = Q.shot t i

/-- Full coherence, with no axis exceptions. -/
structure Tight (P : Tape S T) (E : Set Nat.Primes) : Prop where
  sample {p} (hp : p ∈ E) (i : T.samples.Name p) (d : Slice) :
    S.Combines (fun t => P.sample t i) d
  shot (i) (d : Slice) : S.Combines (fun t => P.shot t i) d

/-- Evaluation of a sample. -/
noncomputable def eval (P : Tape S T) (t) {p} (ω : (B.prime p).Eval) (i : T.samples.Name p) :
    ω.system (S.row t (T.samples.lab i)) :=
  (B.prime p).sections.rep (P.sample t i) ω

end

open ProbabilityTheory
variable [Coherent B.R] {S : Stage B o}

structure Fired (P : Tape S T) (E : Set Nat.Primes) : Prop where
  smooth (t) {p} (hp : p ∈ E) (i : T.samples.Name p) :
    (B.prime p).sections.Good (P.sample t i)
  sampleGaussian (t) {p} (hp : p ∈ E) (ω : (B.prime p).Eval) (i : T.samples.Name p) :
    displacement 0 (P.eval t ω i) = gaussianReal 0 (dist (P.eval t ω i) 0 ^ 2).toNNReal
  sampleCoh {p} (hp : p ∈ E) (i : T.samples.Name p) :
    S.Woven (fun t => P.sample t i)
  shotGaussian (t i) :
    displacement 0 (P.shot t i) = gaussianReal 0 (dist (P.shot t i) 0 ^ 2).toNNReal
  shotCoh (i) : S.Woven (fun t => P.shot t i)
  height (t i) (b : ℝ) (hb : b ∈ T.shots.budget i) :
    B.R.rowCost (P.shot t i) ≤ (t.val * b : ℝ)

end Tape
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
