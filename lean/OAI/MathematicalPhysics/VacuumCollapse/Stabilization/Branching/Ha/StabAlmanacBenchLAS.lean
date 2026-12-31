module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacLabel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Using machine regularity certificates for stability

Adapter from Bench's ordinary `Label` bounds to S2's `Post` and `Upper`
conditions for stability at high norm. The actual machine need not be
periodic. Further coupling to S2 uses the hypotheses on the reference
(spectral and renewal) and a support hypothesis (`Shop.Halo`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

class BenchLAS : Prop where
  shifted_medium {I : Type} [Fintype I] {l : Machine I} {P r : ℝ}
      {v : Hy (Machine I)} (h : l.Similar r v) (href : l.Established P r)
      (n : Hy ℤ) :
    He.Medium .base P l.w (v.advance (n * P)).w

namespace Machine

variable {I : Type} [Fintype I] {l : Machine I} {P r s : ℝ} {c : Shop} {v : Hy (Machine I)}

omit [Fintype I] in
theorem Layout.bare (h : l.Layout) : l.Bare := ⟨h.choice, h.k⟩

theorem Established.post [LabelAPI] (h : l.Established P r)
    (hf : l.Fit c) (hp : c.Periodic P) : l.Post c P r where
  period := h.one
  bare := h.layout.bare
  periodic := h.period
  periodic_shop := hp
  ready := h.regular hf
  regular := .of_region h.region (subset_univ _)

namespace Similar

export BenchLAS (shifted_medium)

theorem change (h : l.Similar r v) (hr : 0 ≤ r) (hs : s ≤ r) :
    l.Change v s univ where
  bare := h.layout.mono Layout.bare
  delay := {
    layout := h.count.and (h.span.mono fun e _ => e)
    sensor := fun i hi => ((h.sensor i hi).cake_of_le hr).cake_ws
    sender := fun i hi => ((h.sender i hi).cake_of_le hs).cake_ws }
  lc := (h.lc.cake_of_le hs).cake_ws

variable [LabelAPI]

theorem ready {c : Hy Shop} (h : l.Similar r v) (href : l.Established P r)
    (hf : Ev (v.Fit c)) : Ev (v.Ready c r univ) :=
  let ⟨_, h⟩ := h.regular href hf
  h.mono Regular.ready

theorem upper [BenchLAS] (h : l.Similar r v) (href : l.Established P r)
    (hf : Ev (v.Fit c.erase)) (hs : s ≤ r + 1) :
    l.Upper c P r s v univ where
  change := h.change ((show 0 ≤ threshold by norm_num [threshold]).trans href.level)
    (sub_le_iff_le_add.mpr hs)
  regular := h.regular href hf
  medium := fun n _ => h.shifted_medium href n

end Similar
end Machine

/-- Also a very weak single-machine certificate (no renewal estimates):
for machines sufficiently close at low order to the reference. -/
class LoneBenchAPI : Prop where
  lone_ready {I : Type} [Fintype I] {l₀ : Machine I} {P r₀ r : ℝ}
      {l : Hy (Machine I)} {c : Hy Shop}
      (h : l₀.Established P r₀) (hl : Ev l.Layout) (hd : Ev l.NoDelay)
      (hf : Ev (l.Fit c)) (hc : l.lc - l₀.lc ≺₀g[Iso 0 univ] 1)
      (hr : Machine.threshold ≤ r) (hm : Ev ((Cake r).mem l.lc)) :
    Ev (l.Ready c r univ)

namespace Machine.Established

export LoneBenchAPI (lone_ready)
end Machine.Established

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
