module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Basic score guarantees in use

`FrameSafe`, when staging a valid brochure.

For the separator profiles we want some smallness of `d`, so we
also introduce here a condition to impose in preparing the
`Margin`. In effect, given Lipschitz bounds for the profiles
(in ordinary spatial coordinates), make sure the photon width is
small in terms of those constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc
open Stage Silo

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]

class Lock [Aperture] [Vista] [Bell] [Rider] [Loom] [Facia] : Prop where
  frame [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Wallet.FrameSafe s.b

namespace Wallet

class Fine [Margin] : Prop where
  small : ∃ C : ℝ, 1 ≤ C ∧
    C * Margin.ceiling ≤ Grain.p ^ 3 ∧
    ∀ z z', |Peaks.peakR z - Peaks.peakR z'| ≤ C * |z-z'|

class Hone : Prop where
  prepares : Prepares (@Fine _ _ _ _ _ _)

theorem hone [Peaks.OK] : Hone where
  prepares := by
    obtain ⟨A,hA⟩ := Peaks.OK.mid.lips
    obtain ⟨B,hB⟩ := Peaks.OK.wall.lips
    let C := max (max A B) 1
    have hA' : A ≤ C := (le_max_left A B).trans (le_max_left ..)
    have hB' : B ≤ C := (le_max_right A B).trans (le_max_left ..)
    have hC : 1 ≤ C := le_max_right ..
    have hP := lt_of_lt_of_le zero_lt_one hC
    refine ⟨Grain.p ^ 3 / C, div_pos (pow_pos Grain.pos _) hP, ?_⟩
    intro m hm
    refine ⟨C, hC, (le_div_iff₀' hP).mp hm, ?_⟩
    intro z z'
    unfold Peaks.peakR
    apply (abs_max_sub_max_le_abs ..).trans
    apply (abs_max_sub_max_le_max ..).trans
    have w := abs_abs_sub_abs_le_abs_sub z z'
    exact max_le
      ((hA ..).trans (mul_le_mul hA' w (abs_nonneg _) hP.le))
      ((hB ..).trans (mul_le_mul hB' w (abs_nonneg _) hP.le))

end Wallet
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wallet.hone

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
