module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ReplayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Delay

/-!
# Applying delayed constraint propagation

Feed the local chamber facts (without deep comparison bounds for every
derivative) into the vacuum propagation of `SmoothBranching.Launch.Delay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.LocalAPI

set_option autoImplicit false

section
open SmoothBranching

open SmoothBranching.Interior SmoothBranching.Launch SmoothBranching.Merger SmoothBranching.PDE SmoothBranching.PDE.Ein
open scoped SmoothBranching.Assembly.Target Matrix.Norms.Elementwise

variable [BaseStation] [BiGauge] [BiSeries] [Scene] [Service] [Refrain]

section
variable [Target] [LocalAPI]

public theorem uniform : IUniform where
  close hR ε hε := by
    filter_upwards [LocalAPI.close _ (half_pos hε)] with n h
    intro r p ht hr
    rw [dist_eq_norm]
    have hp : p ∈ tube := ⟨ht, hr.trans_lt hR⟩
    change ‖((Service.run n r).u - BaseStation.i) p‖ < ε
    exact lt_of_le_of_lt ((norm_le_jnorm ..).trans (h r p hp).2) (half_lt_self hε)

variable [BaseOK] [IBase]

private theorem room : HasRoom preparedZone :=
  prepared_room (fun p h => (LocalAPI.base_cd p h).continuousAt) LocalAPI.margin_pos

public theorem margin : @IMargin preparedZone _ :=
  margin_of_room room

end

variable [Run] [LocalAPI] [BaseOK] [IBase] [WaveRequest] [WaveLaunch]
  [IUniform] [Evolution] [CauchyAPI]

public theorem facts : @IFacts _ (@actual _ _ preparedZone) :=
  (actual_solution room (.of_forall LocalAPI.exact)).1

public theorem gauge : @IGauge (@actual _ _ preparedZone) _ :=
  (actual_solution room (.of_forall LocalAPI.exact)).2

end

open Core
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] LocalAPI.uniform LocalAPI.margin
  LocalAPI.facts LocalAPI.gauge

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.LocalAPI
