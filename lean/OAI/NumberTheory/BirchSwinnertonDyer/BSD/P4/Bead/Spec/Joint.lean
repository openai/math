module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.KronList
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.JointProof

/-!
# Rank of simultaneous beads

This is the full-leg-box specialization to disjoint unary scalar beads.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Spec
open Log

public theorem rank_joint (s : Spec) (C : Context) (l : List C.model.axes)
    (hl : l.Nodup) :
    (C.R.W.logRankA C.R.W_dim).mat (Pack.kronList (fun x => (s.on C x).S.proj) l) =
      (s.leg.charge / C.R.b) ^ l.length := by
  exact WX.Joint.result s C l hl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Spec
