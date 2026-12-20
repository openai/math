module
public import OAI.NumberTheory.BSD.C06.Marked.Spec
public import OAI.NumberTheory.BSD.C04.Milestone
public import OAI.NumberTheory.BSD.C05.Action.Spec
public import OAI.NumberTheory.BSD.Central.Arith.Ext

@[expose] public section

namespace OAI.NumberTheory.BSD.C06
open RankCircuits.EC

class Marking [RFClosed] : Prop where
  get (S : ArithSys) [S.A.Dense] [S.A.Trimmed] (hs : S.Tests)
      (E : Geo) (hr : C04.Rich S E)
      (M : MarkAlg) (hm : M.Rich) (hy : C05.Ripe M) :
    ∃ T : ArithSys, T.A.Dense ∧ T.A.Trimmed ∧ Nonempty (S.Ext T) ∧ Marked T E M

end OAI.NumberTheory.BSD.C06
