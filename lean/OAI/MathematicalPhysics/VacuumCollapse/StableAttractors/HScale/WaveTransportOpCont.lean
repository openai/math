module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI

/-!
# A criterion for strong continuity of families of operators

To get strong continuity acting on a given level it suffices to have:

* Uniform boundedness there,
* A supplementary bound to a higher level in target (from any level in domain),
* Continuity of each matrix element.

The last two give strong continuity on the basis, by Rellich. Extend by
density using the first.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

set_option autoImplicit false
public section

open Filter Topology

variable {α : Type} [TopologicalSpace α] {s t : ℝ}
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U : HScale E} {W : HScale F} {J : Set α} {C : ℝ} {f : α → E → F}

private theorem op_ct (ho : ∀ r ∈ J, U.Op s W t (f r) C)
    (hb : ∀ i, W.ContOn t (fun r => f r (U.basis i)) J)
    (x : E) (hx : U.Has s x) :
    W.ContOn t (fun r => f r x) J := by
  classical
  let L (r : α) := if hr : r ∈ J then (ho r hr).clm else 0
  have he r (hr : r ∈ J) y : (L r y).val = f r y.val := by simp [L, hr, HScale.Op.clm_val]
  have hc i : ContinuousOn (fun r => L r (U.basisSpace s i)) J :=
    HScale.contOn_val_iff.mp ((hb i).congr fun _ hr => he _ hr _)
  let u : U.Space s := ⟨x, hx⟩
  suffices h : ContinuousOn (fun r => L r u) J from
    (HScale.contOn_val_iff.mpr h).congr fun _ hr => (he _ hr u).symm
  let v (F : Finset U.Idx) := ∑ i ∈ F, U.read x i • U.basisSpace s i
  have hv : Tendsto v atTop (𝓝 u) := u.expand
  have hu : TendstoUniformlyOn (fun F r => L r (v F)) (fun r => L r u) atTop J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h : Tendsto (fun F => C * ‖u - v F‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := u)).sub hv).norm.const_mul C
    filter_upwards [h.eventually (gt_mem_nhds hε)] with F hF r hr
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_le_of_lt ((L r).le_of_opNorm_le ?_ _) hF
    simpa [L, hr] using (ho r hr).norm_clm_le
  apply hu.continuousOn
  apply Eventually.frequently
  refine Eventually.of_forall fun F => ?_
  simp only [v, map_sum, map_smul]
  exact continuousOn_finsetSum _ fun i _ => (continuousOn_const (c := U.read x i)).smul (hc i)

theorem ContOn.op_entries {C' s' t' : ℝ} {x : α → E}
    (hx : U.ContOn s x J) (hp : W.Proper) (ho : ∀ r ∈ J, U.Op s W t (f r) C)
    (ho' : ∀ r ∈ J, U.Op s' W t' (f r) C') (hlt : t < t')
    (hb : ∀ i j, ContinuousOn (fun r => W.read (f r (U.basis i)) j) J) :
    W.ContOn t (fun r => f r (x r)) J := by
  refine hx.op_apply ho (op_ct ho fun i => ?_)
  have h r hr := (ho' r hr).bd (U.fast_basis i s').bd
  intro r hr
  refine ⟨(h r hr).has.lower hlt.le, ?_, ?_⟩
  · exact mem_of_superset self_mem_nhdsWithin fun a ha => (h a ha).has.lower hlt.le
  · exact hp.tendsto_norm_sub hlt (h r hr).has
      (mem_of_superset self_mem_nhdsWithin fun a ha => h a ha)
      (fun j => hb i j r hr)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
