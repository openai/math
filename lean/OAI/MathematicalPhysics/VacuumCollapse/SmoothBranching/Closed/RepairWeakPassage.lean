module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult

/-!
# Passage without generator smoothness

A weaker contract than `PassageOK` for fold extraction. This spells out
the graph-profile outputs needed for finite-order chamber gluing. No
mark geometry, smoothness of the radial graph (beyond the specified
order), or regular generators are assumed. Only open-pre smoothness of
the repaired metric. We allow the second barrier to vary with launch,
for instance another copy of the horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped ContDiff Topology NNReal Matrix.Norms.Elementwise
open World Chambers Passage

variable [Run] [Chambers] [BiGauge] [Passage]

def situationWith (lo : ℝ) (L : ℝ≥0) (G : ℕ → RadGraph) (n : ℕ) : Repair.Setup where
  k := Run.seamOrder
  o := o
  lo := lo
  L := L
  lam := Run.lambda n
  g := ge n
  S := BiGauge.e
  H := (h n).toRadGraph
  G := G n

variable [BaseStation] [ECore]

class WeakPassage : Prop where
  valid : ∀ᶠ n in atTop,
    (h n).Basic Run.seamOrder (Iic 0) ∧
    (∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 → radiusAt 1 < (h n).r (t, x)) ∧
    (h n).Null (ge n) (Iic 0) ∧
    (h n).BriefPast (ge n) (Iic 0)
  tends (θ : V 3) (hθ : rad θ = 1) :
    TendsCAt Run.seamOrder atTop (fun n => (h n).r) ECore.Γ.r (0, θ)
  repair : ∃ lo L G, Repair.Output (Run.seamOrder + 20) ECore.clearance deck
    (situationWith lo L G) repaired fold
  smooth_repaired : ∀ᶠ n in atTop, ∀ p ∈ eCoords, (h n).gap p < 0 →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (repaired n) q

theorem weakPassage [Helpers] [Ranges] [PassageOK] : WeakPassage where
  valid := by
    have sub : Iic 0 ⊆ Iio o := fun _ ht => lt_of_le_of_lt ht o_pos
    filter_upwards [PassageOK.graph.valid] with n hg
    exact ⟨hg.basic.mono sub,
      fun _ ht _ hx => Ranges.lo.trans_le ((hg.front (sub ht)).lower hx),
      hg.null.mono sub, hg.brief.mono sub⟩
  tends _ hθ := by
    have hl : Tendsto (fun n : ℕ => (n, (0 : ℕ))) atTop (comap Prod.fst atTop) :=
      tendsto_comap_iff.mpr tendsto_id
    have hg := (PassageOK.graph.tends o_pos hθ).reindex hl
    simpa only [Graph.HJ.seam_zero, Graph.HJ.shift_zero, Ranges.model] using hg
  repair := ⟨Helpers.lo, Helpers.L, fun _ => Helpers.gate, PassageOK.repair⟩
  smooth_repaired := by
    filter_upwards [PassageOK.smooth_repaired] with n hs p hp hg
    exact hs p (hp.1.trans_lt (half_pos o_pos)) hp.2.1 hg.le (fun e => (hg.ne e).elim)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Closed.weakPassage

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed
