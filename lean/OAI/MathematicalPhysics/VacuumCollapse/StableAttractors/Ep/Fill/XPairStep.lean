module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XDriver

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Pair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Echo-periodic two-cylinder hosts

Compatibility can be imposed by a unilateral extension.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Tactic.Generic

open ER Cyl Set Filter Topology

lemma Cocycle.add {T : ℝ} {u v : Duo} (hu : Cocycle T u) (hv : Cocycle T v) :
    Cocycle T (u + v) := /-impl-/
  Dressing.cocycle_add hu hv

lemma Cocycle.nat_mul {T : ℝ} {u : Duo} (hu : Cocycle T u) (n : ℕ) :
    Cocycle (n * T) u := /-impl-/
  ⟨fun s => (hu.periodic s).nat_mul n, hu.overlap⟩

open Dressing -- internal

/-- Extend a host correction from its native zone to a compatible pair,
retaining lateness and band. The API only asks to preserve through a
given zone; our extension actually preserves that side everywhere. -/
theorem patch_cocycle :
    Usually (∀ (s : Side) (T a b : ℋ ℝ) (v : ℋ TenF) (ν c : ℝ),
      Ev (a ∈ Icc 1 30) → Cv b 0 →
      Ev (Periodic v T ∧ StartsX s a v) →
      (View.all H _).Band 0 ν c v →
      ∃ j : ℋ Duo,
        Ev (Cocycle T j ∧ Late s a j ∧ Late .inner 1 j ∧
          ∀ x ∈ zoneX s 0.5 b, j s =ᶠ[𝓝 x] v) ∧
        ∀ r : Side, (View.all H _).Band 0 ν c (j r)) := /-impl-/ by
  generic e =>
    have mk := demand% markersX
    intro s T a _ v _ _ ha _ hv band
    refine ⟨packSide s v, ?_, packSide_band band⟩
    obtain ⟨_, _, hm⟩ := mk.point
    have δ : Ev (rimDelta < 0.001) := mk.delta_cv.ev (gt_mem_nhds (by norm_num))
    evt [hm, δ, hv, ha]
    have hl := packSide_late hm ha.1 hv.2
    exact ⟨packSide_cocycle hv.1, hl, late_inner hm δ ha.1 hl,
      fun x _ => by rw [packSide_here]⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
