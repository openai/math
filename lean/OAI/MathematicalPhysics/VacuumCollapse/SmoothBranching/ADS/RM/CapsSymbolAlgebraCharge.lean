module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge

/-!
# Charge rules for symbols

Convenience module registering basic operations (`fun z => f z + g z`
etc.) with the `charge` tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
open scoped Charge

attribute [charge_key 2] SymbolAt

namespace SymbolAt

attribute [charge_adjust] adjust
attribute [charge_rule] zero add neg sub mul smul sum map bilinear conjTranspose coord covector
attribute [charge_rule] SymbolAt.px SymbolAt.pξ SymbolAt.pbracket

end SymbolAt

namespace TorSymbol

attribute [charge_adjust] adjust
attribute [charge_rule] zero add neg sub mul smul sum map bilinear conjTranspose coord covector
attribute [charge_rule] TorSymbol.px TorSymbol.pξ TorSymbol.pbracket

end TorSymbol

namespace Symbol

attribute [charge_adjust] adjust
attribute [charge_rule] zero add neg sub mul smul sum map bilinear conjTranspose
attribute [charge_rule] Symbol.pd SymbolAlg.frameD Symbol.poisson
attribute [charge_rule low] coord covector

end Symbol

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
