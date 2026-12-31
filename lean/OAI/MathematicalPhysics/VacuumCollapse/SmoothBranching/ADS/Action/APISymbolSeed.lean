module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil

/-!
# Pole interfaces

The stationary and symbolic ingredients for the empty Hessian
and pole construction. Cf. ADS. `VacBasic` records
exact operator identities, not asymptotics. `VacMono` does not care
which symbols; `KitMono` says the ones in the reduction realize
these principal symbols at the empty background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

class RawMono [Primitive] [RawKit] : Prop where
  k : Mono 0 opEmpty pencilK
  phase : Mono 0 projectPhase pencilMain
  conn : Mono (-1) projectConn pencilConn

class VacBasic [RawKit] [Vac] : Prop where
  reduction [Period] : opEmpty ⊚ freeU = freeV ⊚ opD
  reconstruction [Period] : freeU ⊚ freeV† + freeE ⊚ opEmpty = 1
  flux [Period] : freeV† ⊚ freeU = poleCut ⊚ (poleCut ⊚ projectTT)
  u_cone [Period] : freeU ⊚ coneCut 0.001 = freeU
  v_cone [Period] : freeV ⊚ coneCut 0.001 = freeV
  u_tt [Period] : freeU ⊚ projectTT = freeU
  v_tt [Period] : freeV ⊚ projectTT = freeV
  e_dag [Period] : freeE† = freeE
  u_bar [Period] : cbarMat freeU = freeU
  v_bar [Period] : cbarMat freeV = freeV
  e_bar [Period] : cbarMat freeE = freeE
  u_reflect [Period] (r : Reflection) :
    freeU ⊚ reflectWave r = reflectState r ⊚ freeU
  v_reflect [Period] (r : Reflection) :
    freeV ⊚ reflectWave r = reflectState r ⊚ freeV
  e_reflect [Period] (r : Reflection) :
    freeE ⊚ reflectState r = reflectState r ⊚ freeE

class VacMono [Vac] : Prop where
  u : ∃ a, Mono 0.5 freeU a
  v : ∃ a, Mono (-0.5) freeV a
  e : ∃ a, Mono 0 freeE a

class VacStation [Vac] : Prop where
  u : Station 0.5 freeU
  v : Station (-0.5) freeV
  e : Station 0 freeE

class KitMono [KitSym] [RawKit] [Vac] : Prop where
  k : Mono 0 opEmpty symK
  phase : Mono 0 projectPhase symPhase0
  conn : Mono (-1) projectConn symConn
  u : Mono 0.5 freeU symU
  v : Mono (-0.5) freeV symV
  e : Mono 0 freeE symE

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
