module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniform

/-!
# Uniform margins for strong convergence

StrongNear control near a parameterized box gives CD with uniform
margins in both the parameter and box variables. It also gives
StrongNear on a slightly larger box. As usual we use radial
invariance on the spin cover to make compactness applicable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Function (uncurry)

variable {ι Y : Type*} {l : Filter ι} {K : Set Y} {B : Box}

theorem parameter_margin [TopologicalSpace Y] {P : ι × Y → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝ˢ K, P z) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ i in l, ∀ y ∈ V, P (i, y) := by
  obtain ⟨_, hi, _, hy, H⟩ := eventually_prod_iff.mp h
  obtain ⟨V, o, sub, hs⟩ := mem_nhdsSet_iff_exists.mp hy
  exact ⟨V, o, sub, hi.mono fun _ h _ hy => H h (hs hy)⟩

namespace StrongNear
open SmoothBranching
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : ι → Y → Pt → F} {g : Y → Pt → F}
    (h : StrongNear k l (fun i => uncurry (f i)) (uncurry g) (K ×ˢ B.set))
    (hK : IsCompact K) (hB : B.Tidy)
    (rf : ∀ᶠ z in l ×ˢ 𝓝ˢ K, RadialSpin (f z.1 z.2))

include h hK hB rf

/-- Extract joint regularity, with uniform margins. -/
theorem fatten_cd :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ z in l ×ˢ 𝓝ˢ K,
      ∀ p ∈ (B.fatten δ).set, ContDiffAt ℝ k (uncurry (f z.1)) (z.2, p) := by
  obtain ⟨V, o, sub, spin⟩ := parameter_margin rf
  refine hB.uniform (P := fun i y p => ContDiffAt ℝ k (uncurry (f i)) (y, p)) hK fun x hx => ?_
  have hv := continuousAt_fst (p := x) |>.eventually (o.mem_nhds (sub hx.1))
  have hu := continuousAt_snd (p := x) |>.snd.eventually_ne hx.2.2.2
  filter_upwards [(h x hx).self_of_nhds.eventually_contDiffAt le_rfl (by simp),
    tendsto_snd.eventually (hv.and hu), tendsto_fst.eventually spin]
      with z cd mem rs r hr
  exact contDiffAt_joint_turn cd (Eventually.mono (o.mem_nhds mem.1) rs) mem.2 hr

variable (rg : ∀ᶠ y in 𝓝ˢ K, RadialSpin (g y))
include rg

theorem point_margin :
    ∃ δ > 0, ∀ᶠ y in 𝓝ˢ K, ∀ p ∈ (B.fatten δ).set,
      TendsCAt k l (fun i => uncurry (f i)) (uncurry g) (y, p) := by
  obtain ⟨V, o, sub, spin⟩ := parameter_margin rf
  refine (eventually_mem_nhdsWithin.and (hB.uniform_fixed
    (P := fun y p => TendsCAt k l (fun i => uncurry (f i)) (uncurry g) (y, p)) hK ?_)).exists
  intro x hx
  have hv := continuousAt_fst (p := x) |>.eventually (o.mem_nhds (sub hx.1))
  have hu := continuousAt_snd (p := x) |>.snd.eventually_ne hx.2.2.2
  have s := rg.filter_mono (nhds_le_nhdsSet hx.1)
  filter_upwards [h x hx, hv, hu, continuousAt_fst.eventually s.eventually_nhds]
    with z t zv zu g r hr
  refine tendsCAt_joint_turn t ?_ g zu hr
  filter_upwards [tendsto_fst.eventually spin, tendsto_snd.eventually (o.mem_nhds zv)]
    with iy ri yv using ri _ yv

/-- Extend strong convergence to a larger box. -/
theorem fatten_margin :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      StrongNear k l (fun i => uncurry (f i)) (uncurry g) (K ×ˢ (B.fatten δ).set) := by
  obtain ⟨δ, pos, t⟩ := point_margin h hK hB rf rg
  filter_upwards [hB.fatten, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pos)]
    with ε tidy lt x hx
  have m := tidy.nhds_fatten hx.2 (sub_pos.mpr lt)
  rw [Box.fatten_fatten, add_sub_cancel] at m
  filter_upwards [continuousAt_snd.eventually m, continuousAt_fst.eventually
    (t.filter_mono (nhds_le_nhdsSet hx.1))] with _ hp t using t _ hp

end StrongNear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
