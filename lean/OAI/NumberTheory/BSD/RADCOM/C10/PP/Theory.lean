module

public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks

namespace OAI.NumberTheory.BSD.RADCOM.C10

public class PPTheory : Prop where
  law (s : Kit) [s.AtomLaw] : s.PPLaw
  rank (s : Kit) [s.AtomLaw] [s.RankLaw] : s.PPRank
  ll (s : Kit) [s.AtomLaw] [s.RankLaw] : s.PPLL

end OAI.NumberTheory.BSD.RADCOM.C10
