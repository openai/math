module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedPrepared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Long
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Threshold
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Threshold -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Mend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustFlotilla -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRobustThread -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Bloom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull

-- internal

/-!
# Surgery energy bounds

[V] L. Given the K output hypotheses (for stabilization or Carve),
we provide estimates used in pinning (§M), periodic correction,
and continuation (§N).

`Pinned.eqn p` is the local linearized wave equation in aligned
tensor components. `p.alignedEqn` instead uses lab components.
Both use aligned coordinates here. We estimate the former
(`pin_gains`), then transfer to get the estimates needed for
the latter. For more coefficient information in both conventions
see Field.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open scoped Accelerate

open Robust Aug ER

variable {c : Source.Config} [c.Ready]
variable {j : Job c} {v : j.Venue} {K : Scale} {p : ℋ (Play c)}

namespace Companion
variable {q : ℋ (Play c)} (h : Companion v K p q)
include h

theorem contrast :
    MetricContrast K j.D.wedge q.aligned j.base.aligned := /-impl-/ by
  simp only [← Play.tensor_pull]
  exact h.pull_contrast.unpack

theorem contrast_lab :
    MetricContrast K q.domain q.tensor j.base.tensor := /-impl-/
  h.lab_contrast.unpack

end Companion

namespace Presented
open scoped Dominance Source.Config
variable (h : Presented v K p)
include h

theorem reg_aligned :
    Ev (COn (mid c) p.alignedEqn j.D.wedge) := /-impl-/
  h.aligned_shaped.mono (fun h => h.reg)

theorem good_aligned :
    Ev (∀ x ∈ j.D.wedge, (p.alignedEqn x).p.Good) := /-impl-/
  h.aligned_shaped.mono (fun h => h.good)

variable (hsize : j.order = 1 → Robust.required ≤ c.r)
include hsize

-- begin internal

private theorem pin_gains : BothGains j K (Pinned.eqn p) := by
  rcases h.order with ho | ho
  · obtain ⟨hd, B, hm⟩ := Train.mend.choose_spec
    let τ := min Train.mend.choose 0.01
    have ht : 0 < τ := lt_min hd (by norm_num)
    have he : 100000000 / τ ≤ c.r :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hsize ho))
    refine route_gains h ho (h.flotilla (h.pace τ ht (min_le_right ..) he) ?_)
    have h2 : Ev (2 ≤ K.val ^ τ) := by dominance only [ht]
    evt [K.large B, h2] with hk h2
    exact hm _ hk _ ⟨h2, Real.rpow_le_rpow_of_exponent_le K.one_lt.le (min_le_left ..)⟩
  · exact h.threaded ho

private theorem aligned_gains : BothGains j K p.alignedEqn := by
  have g := h.pin_gains hsize
  refine ⟨fun _ _ ht hd => (change_gain h.polyBase ht).mpr (g.short _ _ ht hd), ?_⟩
  obtain ⟨w, hw, hw'⟩ := g.long
  exact ⟨w, hw, fun M _ _ ht hd => (change_gain h.polyBase ht).mpr (hw' M _ _ ht hd)⟩

-- end internal

/-- L1 item 1. Polynomial-cost energy inequality on up to a period. -/
theorem energy_aligned :
    BaseEnergy K j.root.L j.base.slice p.alignedEqn := /-impl-/
  gain_energy (s := j.base.toStage) (h.aligned_gains hsize).short

/-- L1 item 4. Log-length bound for supported waves as needed in M6. -/
theorem long_aligned :
    Long K j.D j.base.slice p.alignedEqn := /-impl-/ by
  obtain ⟨w, hw, hlong⟩ := (h.aligned_gains hsize).long
  exact gain_long h.polyBase.valid
    (h.reg_aligned.mono fun hr => hr.continuousOn) hw hlong

/-- Polynomial host, including the high para estimates. -/
theorem polyHost :
    PolyHost K j.base.toStage p := /-impl-/ by
  exact ⟨h.polyBase, h.aligned_seed.polyWave
    (by budget c [])
    (fun k hk => h.house.damped k hk.1 hk.2)
    (h.energy_aligned hsize)⟩

end Presented

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
