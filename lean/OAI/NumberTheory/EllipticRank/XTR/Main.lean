module
public import OAI.NumberTheory.EllipticRank.Flux.Solver
import OAI.NumberTheory.EllipticRank.XTR.Fields
import OAI.NumberTheory.EllipticRank.XTR.Second

namespace OAI.NumberTheory.RankCircuits.XTR

public theorem solver : OAI.NumberTheory.EllipticRank.Flux.Solver :=
  fun n h => (h.fields n).output
