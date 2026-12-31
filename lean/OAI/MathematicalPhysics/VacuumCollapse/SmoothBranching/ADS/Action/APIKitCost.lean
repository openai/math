module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Estimates on the wave reduction operators

Operator orders (with State on the temporal lane, waves on the full
lane), and deep locality. See `KitBasic` for algebraic properties.

* `KitCost`: dressed operators
* `VacCost`: empty
* `KitChange`: difference, with the same orders and small size
* `ExtractionCost`: on `projectPhase` and its connection row
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RM Ultra Micro

variable [Request] [Design] [Scene]

class KitCost [Kit] : Prop where
  k : Rough .base 1 0 .T .T opK
  u : Rough .base 1 0.5 .F .T injectU
  v : Rough .base 1 (-0.5) .F .T injectV
  e : Rough .base 1 0 .T .T regularE
  pi : Rough .base 1 1 .F .F opPi

  pi_sub : Rough .base kitSize 1 .F .F (opPi - opD)
  b : Rough .base kitSize 0 .F .F opB
  wide : Rough .base kitSize 1 .F .F wideShift

  k_deep : Deep opK
  u_deep : Deep injectU
  v_deep : Deep injectV
  e_deep : Deep regularE
  pi_deep : Deep opPi
  b_deep : Deep opB
  h_deep : Deep opH
  wide_deep : Deep wideShift

  -- Additionally: borderline full-derivative estimates.
  k_one : OMB .base (full 1) (full 1) opK 1
  u_one : OMB .base (full 1.5) (full 1) injectU 1
  v_one : OMB .base (full 0.5) (full 1) injectV 1
  e_one : OMB .base (full 1) (full 1) regularE 1

class VacCost [RawKit] [Vac] : Prop where
  k : Rough .base 1 0 .T .T opEmpty
  u : Rough .base 1 0.5 .F .T freeU
  v : Rough .base 1 (-0.5) .F .T freeV
  e : Rough .base 1 0 .T .T freeE

  k_deep : Deep opEmpty
  u_deep : Deep freeU
  v_deep : Deep freeV
  e_deep : Deep freeE

  k_smooth : Smooth .base 1 0 opEmpty
  u_smooth : Smooth .base 1 0.5 freeU
  v_smooth : Smooth .base 1 (-0.5) freeV
  e_smooth : Smooth .base 1 0 freeE

class KitChange [RawKit] [Vac] [Kit] : Prop where
  k : Rough .base kitSize 0 .T .T (opK - opEmpty)
  u : Rough .base kitSize 0.5 .F .T (injectU - freeU)
  v : Rough .base kitSize (-0.5) .F .T (injectV - freeV)
  e : Rough .base kitSize 0 .T .T (regularE - freeE)

class ExtractionCost [RawKit] : Prop where
  phase : Rough .base 1 0 .T .T projectPhase
  conn : Rough .base 1 (-1) .T .T projectConn

  phase_deep : Deep projectPhase
  conn_deep : Deep projectConn

  phase_smooth : Smooth .base 1 0 projectPhase
  conn_smooth : Smooth .base 1 (-1) projectConn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
