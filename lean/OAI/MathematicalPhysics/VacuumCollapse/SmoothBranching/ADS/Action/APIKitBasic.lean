module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod

/-!
# Exact algebra of the wave reduction

`KitBasic`: Exact identities, spectral support and symmetries of
the dressed operators. Compare ADS.

In this file all identities are matrix identities. Mapping properties,
which justify uses of these identities on fields, are given separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM

/-- Perturbation of the Hamiltonian, sandwiched with wide cone cutoffs. -/
def wideShift [Period] [KitPt] : COp WaveIx WaveIx :=
  wideCut ⊚ ((opH - waveOp) ⊚ wideCut)

/-- The basic operator identities at the pump. -/
class KitBasic [Request] [Design] [Scene] [Kit] : Prop where
  reduction : Ev (opK ⊚ injectU = injectV ⊚ opPi)
  reconstruction : Ev (injectU ⊚ injectV† + regularE ⊚ opK = 1)
  pi_eq : Ev (opPi = opD - wideShift + opB)
  pi_cone : Ev (opPi ⊚ coneCut 0.8 = (opPath + opB) ⊚ coneCut 0.8)

  k_dag : Ev (opK† = opK)
  e_dag : Ev (regularE† = regularE)
  pi_dag : Ev (opPi† = opPi)
  h_dag : Ev (opH† = opH)
  b_dag : Ev (opB† = opB)

  u_cone : Ev (injectU ⊚ coneCut 0.01 = injectU)
  v_cone : Ev (injectV ⊚ coneCut 0.01 = injectV)
  b_cone : Ev (opB ⊚ coneCut 0.02 = opB)

  u_tt : Ev (injectU ⊚ projectTT = injectU)
  v_tt : Ev (injectV ⊚ projectTT = injectV)
  b_tt : Ev (opB ⊚ projectTT = opB)
  pi_tt : Ev (opPi ⊚ projectTT = projectTT ⊚ opPi)
  h_tt : Ev (opH ⊚ projectTT = projectTT ⊚ opH)
  h_sense (s : Sense) : Ev (opH ⊚ senseCut s = senseCut s ⊚ opH)

  k_bar : Ev (cbarMat opK = opK)
  u_bar : Ev (cbarMat injectU = injectU)
  v_bar : Ev (cbarMat injectV = injectV)
  e_bar : Ev (cbarMat regularE = regularE)
  pi_bar : Ev (cbarMat opPi = opPi)
  h_bar : Ev (cbarMat opH = opH)
  b_bar : Ev (cbarMat opB = opB)

  k_reflect (r : Reflection) : Ev (opK ⊚ reflectState r = reflectState r ⊚ opK)
  u_reflect (r : Reflection) : Ev (injectU ⊚ reflectWave r = reflectState r ⊚ injectU)
  v_reflect (r : Reflection) : Ev (injectV ⊚ reflectWave r = reflectState r ⊚ injectV)
  e_reflect (r : Reflection) : Ev (regularE ⊚ reflectState r = reflectState r ⊚ regularE)
  pi_reflect (r : Reflection) : Ev (opPi ⊚ reflectWave r = reflectWave r ⊚ opPi)
  h_reflect (r : Reflection) : Ev (opH ⊚ reflectWave r = reflectWave r ⊚ opH)
  b_reflect (r : Reflection) : Ev (opB ⊚ reflectWave r = reflectWave r ⊚ opB)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
