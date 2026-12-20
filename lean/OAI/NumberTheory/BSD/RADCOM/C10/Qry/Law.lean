module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.KernelLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit

public class Law (s : Kit) : Prop where
  toAtomLaw : AtomLaw s
  toRankLaw : RankLaw s
  toKernelLaw : KernelLaw s
  toPPLaw : PPLaw s
  toPPRank : PPRank s
  toPPLL : PPLL s
  toStarLaw : StarLaw s

attribute [instance 100] Law.toAtomLaw
attribute [instance 100] Law.toRankLaw
attribute [instance 100] Law.toKernelLaw
attribute [instance 100] Law.toPPLaw
attribute [instance 100] Law.toPPRank
attribute [instance 100] Law.toPPLL
attribute [instance 100] Law.toStarLaw

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
