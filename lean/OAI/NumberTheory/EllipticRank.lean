module

public import OAI.NumberTheory.EllipticRank.Statement
import OAI.NumberTheory.EllipticRank.UpperOfArithmetic
import OAI.NumberTheory.EllipticRank.Main
import OAI.NumberTheory.RankCircuits.LT.Coda

namespace OAI.NumberTheory.EllipticRank

public theorem upper : Upper :=
  upper_of_arithmetic OAI.NumberTheory.RankCircuits.LT.modularity.completion arithmetic

end OAI.NumberTheory.EllipticRank
