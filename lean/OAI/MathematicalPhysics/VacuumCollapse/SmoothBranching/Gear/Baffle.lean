module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp.DampDesign

/-!
# Fixed detuning pads (He2)

Robust design on a particular rack's bridges. Place the pad spots
inside the disk and within the footprint of the detuning measurements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar He Filter Topology Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Rack

/-- Damping localized to the rack footprints. -/
def Shrouded (r : Rack) (P : ℝ) (d : Damp) : Prop :=
  ∀ t ∈ Icc 0 P, t ∈ tsupport d.pulse →
    ∀ x ∈ tsupport d.pad, ‖x‖ ≤ 1/2 → tx t x ∈ interior r.keep

/-- Damping in position at a reference `g`.

Dependence on the rack is only through the set of rated paths
(bridge paths at a warm reference).
-/
structure Baffled (r : Rack) (θ : Turf) (P : ℝ) (g : Met) (d : Damp) : Prop where
  good : d.Good P
  pad (x : V 3) : ‖x‖ ≤ 1/2 → x ∈ tsupport d.pad → rad x < 0.120
  margin : ∃ δ > (0 : ℝ), ∀ (a : Ground (Mat 4 4)) (Y : Set (ℝ → V 3)),
    (∀ t ∈ Icc 0 P, ∀ x : V 3, ‖x‖ ≤ 1/2 → d.pulse t ≠ 0 → d.pad x ≠ 0 →
      dist (a t x) (symbol (g (tx t x))) < δ) →
    (∀ y ∈ Y, ContinuousOn y (Icc 0 P) ∧
      ∃ z ∈ r.paths g, ∀ t ∈ Icc 0 P, dist (y t) (z t) < δ) →
    d.Baffle P (3 * θ.Λ) a Y

theorem Baffled.shift {r : Rack} {θ : Turf} {P : ℝ} {g : Met} {d : Damp}
    (h : r.Baffled θ P g d) :
    ∃ ε > (0 : ℝ), ∀ (r' : Rack) (g' : Met),
      (∀ t ∈ Icc 0 P, ∀ x : V 3, ‖x‖ ≤ 1/2 → d.pulse t ≠ 0 → d.pad x ≠ 0 →
        dist (symbol (g' (tx t x))) (symbol (g (tx t x))) < ε) →
      (∀ y ∈ r'.paths g', ∃ z ∈ r.paths g, ∀ t ∈ Icc 0 P, dist (y t) (z t) < ε) →
      r'.Baffled θ P g' d := by
  obtain ⟨δ, hδ, hd⟩ := h.margin
  refine ⟨_, half_pos hδ, fun r' g' ha hY =>
    ⟨h.good, h.pad, _, half_pos hδ, fun a Y hb hZ => hd a Y ?_ ?_⟩⟩
  · intro t ht x hx hp hq
    exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (hb t ht x hx hp hq)
      (ha t ht x hx hp hq)).trans_eq (add_halves δ))
  · intro y hy
    obtain ⟨hc, z, hz, hw⟩ := hZ y hy
    obtain ⟨v, hv, he⟩ := hY z hz
    exact ⟨hc, _, hv, fun t ht =>
      lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (hw t ht) (he t ht)).trans_eq (add_halves δ))⟩

end Rack

class BaffleAPI [Climate] : Prop where
  design {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
    (hw : Warm θ P κ src g r) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Damp, d.Simple P ∧ r.Shrouded P d ∧ r.Baffled θ P g d ∧
      (∀ t ∈ Icc 0 P, t ∈ tsupport d.pulse → |t - P/2| < ε) ∧
      (∀ x ∈ tsupport d.pad, ‖x‖ ≤ 1/2 → ∃ y ∈ r.paths g, dist x (y (P/2)) < ε)
  persists {θ : Turf} {P κ : ℝ} {src : Phase} {g : Met} {r : Rack}
    {d : Damp} (hb : r.Baffled θ P g d) (hs : r.Shrouded P d)
    (hw : Warm θ P κ src g r)
    {ι : Type} {l : Filter ι} {g' : ι → Met}
    (ht : ∀ z ∈ r.keep, TendsCAt 200000 l g' g z)
    (hr : ∀ z ∈ r.keep, ∀ᶠ y in l ×ˢ 𝓝 z, Regular (g' y.1) y.2) :
    ∀ᶠ i in l, r.Baffled θ P (g' i) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
