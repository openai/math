module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Block
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Round

/-!
# Arbitrary entropy from bit cost

Given the header, each input row and its payload determine one another.
Decode the outputs in order so that each sector predicting an output can
also predict its encoding. Each payload bit inherits its input's sector
assignment, and each encoded output bit inherits its output's predictors.
The header is assigned the empty set.

Apply the bit inequality to this protocol, then use
[`Protocol.block_rates`](Protocol/Block.lean) to pass to entropy rates.
The sector weights may have either sign.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Protocol

universe u

public theorem compression : Compression.{u} := by
  constructor
  intro S w hw
  rw [rounds]
  intro I O _ _ _ _ A B X _ r
  refine block_rates r.P (preRead r.y) r.y (w ∅) (fun i => w (A i)) (fun o => w (B o)) ?_
  intro b
  -- Given all encoded outputs through o, decode this output
  have decode (x z : Msg b.n) (o : O) :
      (∀ k ≤ o, b.enc x k = b.enc z k) →
      ∀ j, r.y o (b.sample x j) (b.sample z j) := by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro h
      exact (b.enc_iff x z o (fun j =>
        preRead_iff.mpr (fun k l => ih k l (fun i e => h i (e.trans l.le)) j))).mp (h _ le_rfl)
  -- Apply the bit inequality
  apply bundle hw A B b.n b.m b.d b.start b.enc
  · intro x z e h
    have eq j : b.sample x j = b.sample z j :=
      r.inj (fun o => decode x z o (fun k _ => congrFun h k) j)
    funext i
    exact (b.sample_iff x z i e).mp (fun j => congrFun (eq j) i)
  · intro o s hs x z e known earlier
    have hist j : preRead r.y o (b.sample x j) (b.sample z j) :=
      preRead_iff.mpr (fun k l => decode x z k (fun i a => earlier i (a.trans_lt l)) j)
    exact (b.enc_iff x z o hist).mpr (fun j =>
      r.predict o s hs
        (fun i hi => (b.sample_iff x z i e).mpr (known i hi) j)
        (preRead_iff.mp (hist j)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
