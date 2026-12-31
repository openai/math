module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground

open Stabilization

/-!
# Compactness of fixed-period balls
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Stabilization.Branching Stabilization.Branching.Ground

open Set Filter Topology SmoothBranching.Micro Stabilization.Branching.Micro

open scoped FastInstances

variable {E : Type} [NormedAddCommGroup E] {P C : ℝ} {j k : ℕ}

theorem closed_periodic : IsClosed {u : Ground E | Function.Periodic u P} := by
  simp only [Function.Periodic, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_eq (continuous_apply _) (continuous_apply _)

theorem closed_cyclic : IsClosed {u : Ground E | Cyclic P k u C} := by
  change IsClosed (({u : Ground E | u.Per univ} ∩ {u | Function.Periodic u P}) ∩
    (Ground.uncurry ⁻¹' {u | (Gauge.ofNorm.cube k _) u C}))
  refine IsClosed.inter (.inter ?_ closed_periodic) ?_
  · simp only [Per, TPer, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_iInter fun i => isClosed_eq
        ((continuous_apply _).comp (continuous_apply _))
        ((continuous_apply _).comp (continuous_apply _))
  · exact (Gauge.isClosed_cube fun r => isClosed_le continuous_norm continuous_const).preimage
      (continuous_pi fun z => (continuous_apply _).comp (continuous_apply _))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem compact_cyclic : IsCompact {u : Ground E | Cyclic P k u C} := by
  refine (isCompact_pi_infinite fun _ : ℝ => isCompact_pi_infinite fun _ : V 3 =>
    isCompact_closedBall (0 : E) C).of_isClosed_subset closed_cyclic ?_
  intro u hu t x
  have h : ‖Ground.uncurry u (tx t x)‖ ≤ C := Gauge.cube_apply hu.2 (mem_univ _)
  simpa only [Metric.mem_closedBall, dist_zero_right, uncurry_tx] using h

omit [FiniteDimensional ℝ E] in
private theorem fundamental (hp : 0 < P) :
    ∃ K : Set (V 4), IsCompact K ∧
      ∀ u : Ground E, u.Per univ → Function.Periodic u P → ∀ z, ∃ y ∈ K,
        jnorm k u.uncurry z = jnorm k u.uncurry y := by
  refine ⟨_, (isCompact_Icc (a := 0) (b := P) |>.prod
    (isCompact_closedBall 0 (1/2))).image (txCLE 3).continuous, ?_⟩
  intro u h p z
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hp (z 0) 0
  rw [zero_add] at hn
  obtain ⟨i, hi⟩ := exists_norm_add_grid_le (sp z)
  let a := tx (n • P) (grid i)
  have e : (fun w => u.uncurry (w + a)) = u.uncurry := by
    funext w
    change u (w 0 + n • P) (sp w + sp a) = _
    rw [p.zsmul n _, show sp a = grid i from sp_tx .., h _ (mem_univ _)]
    rfl
  refine ⟨z+a, ⟨(z 0 + n • P, sp z + grid i), ⟨Ico_subset_Icc_self hn,
    Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le hi)⟩, ?_⟩, ?_⟩
  · rw [← Prod.mk_add_mk, map_add, show txCLE 3 (z 0, sp z) = z from tx_sp z]
    rfl
  · rw [← jnorm_comp_add_right, e]

theorem tendsto_cyclic {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Ground E} {g : Ground E} (hp : 0 < P)
    (h : ∀ᶠ i in l, Cyclic P k (f i) C)
    (lim : Tendsto f l (𝓝 g)) (hle : j + 2 ≤ k) :
    (Cyclic P j).Tendsto f l g := by
  have hg : Cyclic P k g C := closed_cyclic.mem_of_tendsto lim h
  obtain ⟨K, hK, rep⟩ := fundamental (E := E) (k := j) hp
  have near : TendsCOn j l (fun i => (f i).uncurry) g.uncurry K := by
    intro z _
    apply TendsCAt.ascoli_of_pointwise (k := j) (B := C)
    · refine (tendsto_fst.eventually h).mono fun _ hi => ?_
      have hf := Iso_of_le hi.2 hle
      exact ⟨(Iso_class hf isOpen_univ).at trivial, Iso_jnorm hf isOpen_univ trivial⟩
    · exact .of_forall fun z =>
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim (z 0)) (sp z)
  intro ε he
  obtain ⟨_, hl, W, hw, b⟩ := mem_prod_iff.mp
    ((near.tendsto_jnorm_sub hK le_rfl).eventually (ge_mem_nhds he))
  filter_upwards [h, hl] with i hi hli
  have hd := cyclic_valid.sub hi hg
  have cl := Iso_class (Iso_of_le hd.2 (show j+1 ≤ k by omega)) isOpen_univ
  refine ⟨hd.1, (Iso_jnorm_iff .univ cl).mpr ⟨he.le, fun z _ => ?_⟩⟩
  obtain ⟨y, hy, e⟩ := rep _ hd.1.1 hd.1.2 z
  exact e.trans_le (b (a := (i, y)) ⟨hli, subset_of_mem_nhdsSet hw hy⟩)

theorem cyclic_compact (hp : 0 < P) (hle : j + 2 ≤ k) :
    (Cyclic P j).Compact {u : Ground E | Cyclic P k u C} where
  mem _ hu := ⟨_, cyclic_of_le hu (by omega)⟩
  limit_id l h := by
    obtain ⟨u, hu, g⟩ := isCompact_iff_ultrafilter_le_nhds.mp compact_cyclic l
      (le_principal_iff.mpr h)
    exact ⟨u, hu, tendsto_cyclic hp h (tendsto_id.mono_right g) hle⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground
