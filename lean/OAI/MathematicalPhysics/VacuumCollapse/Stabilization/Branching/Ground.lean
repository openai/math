module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground

open scoped Names

open_stabilization_methods

/-! Classical regularity on a compact periodic slab implies isotropic bounds. -/

set_option autoImplicit false

@[expose] public section

open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Ground

open _root_.Set _root_.Filter Branching.Micro SmoothBranching.Micro
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Ground E} {k : ℕ} {T : Set ℝ}

/-- The classical spacetime jet norm inherits spatial periodicity,
including on end slices of the slab. -/
lemma Per.jnorm_tx (hp : u.Per T) (hc : u.Class k T) (hT : Span T) :
    ∀ t ∈ T, TPer (fun x => jnorm k u.uncurry (tx t x)) := by
  intro t ht x i
  let S := {z : V 4 | z 0 ∈ T}
  let v := tx 0 (grid i)
  have hS : UniqueDiffOn ℝ S := hT.uniqueDiffOn_slab
  have e : EqOn (fun z => u.uncurry (z + v)) u.uncurry S := by
    intro z hz
    change u (z 0 + 0) (sp z + sp (tx 0 (grid i))) = _
    rw [sp_tx, add_zero]
    exact hp _ hz _ _
  have hx : tx t x ∈ S := ht
  have ea : tx t (x + grid i) = tx t x + v := by
    simpa only [add_zero] using
      (show tx (t+0) (x + grid i) = tx t x + v from (txCLE 3).map_add (t,x) (0,grid i))
  have h : ContDiffAt ℝ k (fun z => u.uncurry (z + v)) (tx t x) :=
    ContDiffAt.comp (g := u.uncurry) _ (show ContDiffAt ℝ k _ (tx t x + v) from
      ea ▸ hc t ht _) (contDiffAt_id.add contDiffAt_const)
  beta_reduce
  rw [ea, ← jnorm_comp_add_right, ← jnormWithin_eq_jnorm hS hx h,
    ← jnormWithin_eq_jnorm hS hx (hc t ht x)]
  exact jnormWithin_congr (mem_of_superset self_mem_nhdsWithin fun _ hz => e hz) hx

lemma Class.mem_iso_compact (hc : u.Class k T) (hp : u.Per T) (hT : Span T)
    (ht : IsCompact T) : (Iso k T).mem u := by
  let K := txCLE 3 '' (T ×ˢ Metric.closedBall 0 (1 / 2))
  have hK : IsCompact K := (ht.prod (isCompact_closedBall ..)).image (txCLE 3).continuous
  have he : ContinuousOn (jnorm k u.uncurry) K := by
    rintro _ ⟨⟨t,x⟩,hx,rfl⟩
    exact (hc t hx.1 x).continuousAt_jnorm.continuousWithinAt
  obtain ⟨r, hr⟩ := hK.bddAbove_image he
  refine ⟨max 0 r, (Iso_jnorm_iff hT hc).mpr ⟨le_max_left .., fun z hz => ?_⟩⟩
  obtain ⟨i,hi⟩ := exists_norm_add_grid_le (sp z)
  rw [← tx_sp z]
  refine (hp.jnorm_tx hc hT _ hz (sp z) i).symm.trans_le ?_
  have hz' : tx (z 0) (sp z + grid i) ∈ K :=
    ⟨(z 0, sp z + grid i), ⟨hz, Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hi)⟩, rfl⟩
  exact le_trans (hr (mem_image_of_mem _ hz')) (le_max_right ..)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ground
