module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat

/-!
# The raw geometry input for RC collisions

We will obtain this from the P2 diagonal and residue results. Note the
diagonal statement for all rational cuts includes in particular graphs
(needed to compare coefficients/arrows). Mere existence of a single fresh
seed is enough; we will grow moments on its orbit by tensor products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}

namespace Meeting

variable {c : Corner R m} {j : Map R S} (D : Meeting c j) {w U V : N}

variable [Abel M] [Measured M] {v : S.Place}

structure Pattern (e : v.Eval) : Prop where
  scales : D.low.Scales 1
  diag {w : N} (p : Sb (m w)) (hp : c.IsRational p) :
    e.slope (D.Q (c.double p)) 0 = len M (m w) - len M p.obj
  seed : ∃ p : Pair c, j.IsFresh (D.Q p) ∧ 0 < e.slope (D.Q p) 0

end Meeting

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
