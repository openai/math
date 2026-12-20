module

public import OAI.NumberTheory.BSD.C16.AnalyticDef
public import OAI.NumberTheory.BSD.WindowPNT

import OAI.NumberTheory.BSD.C16.Analytic.Conditional
import OAI.NumberTheory.BSD.C16.Window

import OAI.NumberTheory.EllipticRank.Main
import OAI.NumberTheory.EllipticRank.Production
import OAI.NumberTheory.EllipticRank.Desk.Premium
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

public theorem windowPNT : WindowPNT :=
  WindowPNT.of_basic RankCircuits.Zeta.basic

public theorem establish_analytic_input : EstablishAnalyticInput :=
  C16.Analytic.conditional EllipticRank.arithmetic
    (EllipticRank.production EllipticRank.Desk.luxury).1
    RankCircuits.LT.modularity

end OAI.NumberTheory.BSD
