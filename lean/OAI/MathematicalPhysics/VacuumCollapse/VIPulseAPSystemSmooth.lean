module

public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemLinear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SystemRadial

/-! # Regularity of the algebraic operations

The syntax `ap_rules` generates regularity lemmas for `ContDiffAt`
and `TendsCAt` (and sometimes `DifferentiableAt`), all with
the same tag in the namespace of the predicate. For example, given
`hs : ContDiffAt ℝ n s x` and `hw : ContDiffAt ℝ n w x`, apply
`hs.state_z hw` to obtain smoothness of `fun v => (s v).z (w v)`.
The tactic `ap_reg` applies the `ContDiffAt` lemmas.
 -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace BlackHoleFormation.Pulse.AP
open scoped Reg

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

ap_rules ap_pair [Row, Row] : pair where n z := by
  unfold pair
  ap_reg

ap_rules ap_wed [Row, Row] : wed where n z := by
  unfold wed
  ap_reg

ap_rules with_diff state_z [State, ℝ] : State.z where n z := by
  unfold State.z
  ap_reg

ap_rules state_det [State, ℝ] : State.det where n z := by
  unfold State.det
  ap_reg

ap_rules with_diff state_k [State, ℝ] : State.k where n z := by
  unfold State.k
  ap_reg

ap_rules with_diff state_x [State, ℝ] : State.x where n z := by
  unfold State.x
  ap_reg

ap_rules state_Z [State, ℝ] : State.Z if (fun s w => State.det s w ≠ 0) where n z := by
  intro h
  unfold State.Z
  ap_reg
  exact Complex.ofReal_ne_zero.mpr h

ap_rules state_Y [State, ℝ, ℝ] : State.Y if State.Good where n z := by
  intro h
  unfold State.Y
  ap_reg
  · exact h.2.ne'
  · exact Complex.ofReal_ne_zero.mpr h.1.ne'

ap_rules state_metric [State, ℝ, ℝ] : State.metric where n z := by
  unfold State.metric
  ap_reg

ap_rules state_cofr [State, ℝ, ℝ] : State.cofr where n z := by
  unfold State.cofr
  ap_reg

ap_rules state_fr [State, ℝ, ℝ] : State.fr if State.Good where n z := by
  intro h
  unfold State.fr
  ap_reg
  · exact h
  · exact h.2.ne'

ap_rules state_chi [State, ℝ, ℝ] (j : ℕ) :
    (fun s w l => State.chi s w l j) where n z := by
  unfold State.chi
  ap_reg

ap_rules state_fa [State, ℝ, ℝ, ℝ] : State.fa where n z := by
  unfold State.fa
  ap_reg

ap_rules state_fb [State, ℝ, ℝ] : State.fb where n z := by
  unfold State.fb
  ap_reg

ap_rules state_fc [State, ℝ, ℝ] : State.fc where n z := by
  unfold State.fc
  ap_reg

ap_rules state_ft [State, ℝ, ℝ] : State.ft where n z := by
  unfold State.ft
  ap_reg

ap_rules state_fq [State, ℝ, ℝ] : State.fq where n z := by
  unfold State.fq
  ap_reg

ap_rules state_fy [State, ℝ] : State.fy where n z := by
  unfold State.fy
  ap_reg

ap_rules state_nabLow [State, ℝ] (j : ℕ) :
    (fun s w => State.nabLow s w j) where n z := by
  unfold State.nabLow
  ap_reg

ap_rules state_L [State, ℝ, ℝ] (j : ℕ) :
    (fun s w l => State.L s w l j) where n z := by
  unfold State.L
  ap_reg

ap_rules state_radial [State, ℝ, ℝ] : State.radial where n z := by
  unfold State.radial
  ap_reg

namespace State.Good
open Filter Topology

theorem eventually_of_tendsto {s₀ : State} {w₀ l₀} (h : s₀.Good w₀ l₀)
    {α : Type*} {f : Filter α} {s : α → State} {w l : α → ℝ}
    (hs : Tendsto s f (𝓝 s₀)) (hw : Tendsto w f (𝓝 w₀)) (hl : Tendsto l f (𝓝 l₀)) :
    ∀ᶠ i in f, (s i).Good (w i) (l i) := by
  have hd := (state_det_tuple 1 (s₀, w₀)).continuousAt.tendsto.comp (hs.prodMk_nhds hw)
  exact (hl.eventually (lt_mem_nhds h.1)).and (hd.eventually (lt_mem_nhds h.2))

theorem eventually {E : Type*} [TopologicalSpace E] {x : E}
    {s : E → State} {w l : E → ℝ} (h : (s x).Good (w x) (l x))
    (hs : ContinuousAt s x) (hw : ContinuousAt w x) (hl : ContinuousAt l x) :
    ∀ᶠ y in 𝓝 x, (s y).Good (w y) (l y) :=
  h.eventually_of_tendsto hs hw hl

end State.Good
end BlackHoleFormation.Pulse.AP

end
end

end OAI.MathematicalPhysics.VacuumCollapse
