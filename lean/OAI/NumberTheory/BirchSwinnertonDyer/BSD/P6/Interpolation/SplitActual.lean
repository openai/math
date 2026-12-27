module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.SplitMatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerActual

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common

theorem bsd_split (E : EC ℚ) : Goal E :=
  bsd_split_given E E.peer

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
