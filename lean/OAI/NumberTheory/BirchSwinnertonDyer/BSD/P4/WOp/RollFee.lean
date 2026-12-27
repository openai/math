module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter.Height

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp

open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α I J : Type}

/-- Signed cutoff step with leg fee n times the signed band.
(In particular, for positive letter, this band runs from c to d,
the step itself from d to c.)

* For `a.Before c d` this is a rollback, fee nonnegative.
  It's available if n is an upper weight bound.
* For `a.Before d c` the fee is nonpositive; available
  if n is a lower weight bound (this motion saves).

Weights here are of the primary, regardless of sign of a.
In particular if Tate we can take 1 in both directions.
See `WOp.rollFee_avail` for availability. For transfer to models and
its hypotheses, see `WX.works_height`, `WX.Loose.shift_up` and
`WX.Loose.shift_down`. -/
def rollFee (a : Letter) (i : I) (c d : ℝ) (n : ℕ) :
    WOp (Wrd.ins a i d) (Wrd.ins a i c) :=
  .atom { key := .glob
          fee := [(i,0,n • a.run c d)]
          mat := fun _ _ => 1 }

variable (a : Letter) (i : I) (c d : ℝ) (n : ℕ)

@[simp] lemma keys_rollFee : (rollFee a i c d n).keys = [.glob] := rfl

@[simp] lemma fee_rollFee : (rollFee a i c d n).fee = [(i,0,n • a.run c d)] := rfl

@[simp] lemma cost_rollFee :
    (rollFee a i c d n).cost = LegTwist.oneLeg i (n • a.run c d) := by simp [cost_eq]

@[simp] lemma mat_rollFee (p : Nat.Primes) (g) :
    (rollFee a i c d n).mat p g = 1 := rfl

@[simp] lemma reaxis_rollFee (σ : I → J) :
    (rollFee a i c d n).reaxis σ = rollFee a (σ i) c d n := rfl

@[simp] lemma single_rollFee (k) : (rollFee a i c d n).Single k := by
  simp [rollFee]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
