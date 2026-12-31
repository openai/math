module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCodeSpec
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBusStem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat.BusBeatAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.CircuitLineTheorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks

-- internal

/-!
# Feedback encoding theorem

Prove the pack/read specification. Here (not in
`Stem`) we pay for the tuning results. We also retain `seedOK`
internally for reuse in the accuracy proof.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open scoped Tactic.Generic
set_option autoImplicit false

-- begin internal

namespace Fifth.Bus

private theorem seedOK : Usually Seed := by
  generic e =>
    have : Ladder := demand% ladder
    refine ⟨demand% Beat.operations, demand% Ep.detectorRecords,
      demand% Ep.reset_ok, demand% Ep.detector_ok, demand% Ep.splitGood, ?_⟩
    intro k hk
    exact (demand% Relay.active) _ (Metadata.cable hk) (cable_installed hk)

end Fifth.Bus

-- end internal

namespace Ep
open scoped Price

open Fifth

-- begin internal

open Fifth.Bus

private theorem code [Epoch] [Ladder] [Seed] : BusCode where
  mem_tip := mem_tip
  drive_tip _ h := tpl_tip (h.mono (target_drive _).mpr)
  drive_provenance _ h n := tpl_provenance (h.mono (target_drive _).mpr) n
  tpl := tpl_rapid
  pack o {c z} hz := by
    have h := (tpl_rapid o).smul hz
    exact Score.small
      ⟨safe_fundamental (h.mono (by price) (by price)), K.trReal_fundamental _⟩
      (by price)
  read i {c u} hu := by
    simp only [read_eq]
    have h := (head_law (.inl i)).read_cost (hu.safe.rapid 1)
    exact (h.div (mem_mag i).lo).mono (by price)
  read_add i {c d u v} hu hv := by
    have h := (head_law (.inl i)).read_add (hu.safe.rapid 1) (hv.safe.rapid 1)
    simp only [read_eq, div_eq_mul_inv, ← add_mul, ← sub_mul]
    exact h.mul_modt (mem_mag i).inv.bd.modt
  read_smul i {c u} hu {r} hr := by
    have hr' : K.Modt (Complex.ofReal r) := by
      obtain ⟨w, hw⟩ := hr
      exact ⟨w, hw.mono_left (.all (by intro; simp))⟩
    have h := (head_law (.inl i)).read_smul (hu.safe.rapid 1) hr'
    apply (h.mul_modt (mem_mag i).inv.bd.modt).congr
    evt []
    rw [Complex.coe_smul, read_eq, read_eq, sub_mul, Pi.smul_apply, div_eq_mul_inv,
      Complex.real_smul, div_eq_mul_inv, mul_assoc]
  read_pack i {z} hz := by
    have h := (head_law (.inl i)).read_smul (mem_tip i).tight.toTop hz
    apply (h.mul_modt (mem_mag i).inv.bd.modt).congr
    evt [(mem_mag i).lo.ne_zero] with hn
    change (_ - z * memDen i) * _ = _
    rw [read_eq, busPack_one, div_eq_mul_inv, sub_mul, mul_inv_cancel_right₀ hn]

-- end internal

theorem bus_code : Usually BusCode := /-impl-/ by
  generic e =>
    have : Seed := demand% seedOK
    have : Ladder := demand% ladder
    exact code

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
