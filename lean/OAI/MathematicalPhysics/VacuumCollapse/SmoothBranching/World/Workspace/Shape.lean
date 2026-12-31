module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldReadyA

/-!
# Common geometric configuration with a repaired passage

In both the ordinary and reflecting problems we use the chamber-E passage
and an optical strip to infinity. Many arguments, e.g. for null signaling,
don't depend on which setting we're in: we extract the relevant geometry
from the ordinary configuration.

Here F is used only to record some geometry with the strip; we don't assume
a null-infinity frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace

set_option autoImplicit false

public section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

structure ShapeA (w : Workspace) (r : ℕ) (gi ge rp : V 4 → Mat 4 4)
    (G : Graph.Horizon) (F : Sky w.N) (s : Strip w.N) : Prop extends w.Frame where
  regular_high : w.g.Regular ((r : ℕ∞ω) + 1) w.P
  local_mem : ∀ x ∈ w.D, ∀ᶠ y in 𝓝 x, (y ∈ w.D ↔ 0 ≤ F.Ω y) ∧ (y ∈ w.P ↔ 0 < F.Ω y)
  cd_Ω : ∀ x ∈ w.D, CdAt w.N line 2 F.Ω x
  conformal : ∀ x ∈ w.P, w.h.mat x = F.Ω x ^ 2 • w.g.mat x
  past_smooth : ∀ ⦃x⦄, x ∈ w.Past ∩ w.P → w.Smooth x
  i_match : BoxMatchGerm w.g w.ic iCoords gi
  i_smooth : ∀ ⦃x⦄, x ∈ w.I → w.Smooth x
  strip : w.IsStrip G.toRadGraph F s
  e_match : BoxMatch w.g w.ec w.ann rp
  e_full : ∀ ⦃p⦄, p ∈ eCoords → G.gap p ≤ 0 → p ∈ w.ann ∧ w.ec.symm p ∈ w.P
  e_smooth : ∀ ⦃x⦄, x ∈ w.E → (∀ᶠ q in 𝓝 (w.ec x), ContDiffAt ℝ ∞ rp q) → w.Smooth x
  hr : 2 ≤ r
  basic : G.Basic ((r : ℕ∞ω) + 1) (Iic 0)
  null : G.Null rp (Iic 0)
  graph : G.Smooth (Iic 0)
  reg_rp : ∀ p : V 4, p 0 ≤ 0 → G.gap p = 0 →
    ContDiffAt ℝ 1 rp p ∧ ∀ᶠ q in 𝓝 p, Sliced (rp q)
  null_ge : G.Null ge (Iic 0)
  reg_ge : ∀ p : V 4, p 0 ≤ 0 →
    ContDiffAt ℝ 1 ge p ∧ ∀ᶠ q in 𝓝 p, Sliced (ge q)
  brief : G.BriefPast ge (Iic 0)
  agrees : ∀ ⦃p⦄, p ∈ eCoords → G.gap p ≤ 0 → rp p = ge p
  smooth : ∀ ⦃x⦄, x ∈ w.E → G.gap (w.ec x) ≤ 0 →
    (G.gap (w.ec x) = 0 → G.mark (w.ec x) ≠ G.star) → w.Smooth x
  lift : ∀ ⦃y⦄, y ∈ w.P ∩ w.Upper →
    (∀ ⦃x⦄, x ∈ w.E → w.fold x = 0 → w.h.Causal w.W x y →
      G.gap (w.ec x) ≤ 0 ∧ (G.gap (w.ec x) = 0 → G.mark (w.ec x) ≠ G.star)) → w.Smooth y

theorem SolvedA.shape {w r d gi ge rp G F s} (h : SolvedA w r d gi ge rp G F s) :
    w.ShapeA r gi ge rp G F s := { h with
  regular_high := h.vacuum.toRegular
  local_mem := h.sky.local_mem
  cd_Ω := h.sky.cd_Ω
  conformal := h.sky.conformal
  past_smooth := fun _ hx => h.past_smooth hx.1
  lift := by
    intro y hy hf
    apply h.lift hy
    intro x hx hxy
    have hxW := h.DW (h.PD hxy.left_mem)
    have he : x ∈ w.E ∪ w.leg :=
      h.e_union.symm.subset ⟨hxW, le_of_not_gt (fun hx' => (h.ring_neg hxW hx').ne hx), hx.le⟩
    rcases he with hxE | hxL
    · obtain ⟨hn, hs⟩ := hf hxE hx (hxy.mono (h.PD.trans h.DW))
      exact h.smooth hxE hn hs
    · exact h.past_smooth hxL.1 }

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace
