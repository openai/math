module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSmoothGlue

/-!
# Compact slab interface lemmas

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Set Filter AP AP.Scri
open scoped ContDiff Topology

/-- Continue joint families from neighborhoods of the parameter box. -/
lemma saturate {U : Set Param} (hU : U ∈ 𝓝ˢ params) :
    ∃ σ : Param → Param, ContDiff ℝ ∞ σ ∧ σ =ᶠ[𝓝ˢ params] id ∧ ∀ z, σ z ∈ U := by
  obtain ⟨r, hr, sub⟩ := (Metric.hasBasis_nhdsSet_cthickening isCompact_params).mem_iff.mp hU
  let K := Metric.cthickening r params
  have hin : params ⊆ interior K :=
    fun _ hz => mem_interior_iff_mem_nhds.mpr
      (nhds_le_nhdsSet hz (Metric.cthickening_mem_nhdsSet _ hr))
  have h := exists_smooth_cutoff params (interior K)ᶜ
  rw [isCompact_params.isClosed.closure_eq, isOpen_interior.isClosed_compl.closure_eq] at h
  obtain ⟨a, ha, cd, h1, h0⟩ := h
  refine ⟨fun z => a z • z, contDiff_iff_contDiffAt.mpr (fun z =>
    (cd z fun h => h.2 (hin h.1)).smul contDiffAt_id), ?_, fun z => sub ?_⟩
  · refine mem_nhdsSet_iff_forall.mpr fun z hz => ?_
    filter_upwards [h1 z hz (fun h => h (hin hz))] with z e
    simp [e]
  · have hm : (0:Param) ∈ K := interior_subset (hin zero_mem_params)
    by_cases hz : z ∈ K
    · exact (convex_params.cthickening _).smul_mem_of_zero_mem hm hz (ha z)
    · have hz' : z ∈ (interior K)ᶜ := fun h => hz (interior_subset h)
      change a z • z ∈ K
      rw [(h0 z hz' (fun h => hz' (hin h))).eq_of_nhds, Pi.zero_apply, zero_smul]
      exact hm

lemma Inlet.Good.lower {i : Inlet} {k n : ℕ} (h : i.Good k) (hle : n ≤ k) :
    i.Good n :=
  { h with cd := fun hp hq => (h.cd hp hq).of_le (by exact_mod_cast hle) }

namespace Tank

variable {T : Tank} {k n : ℕ} {Z : ℝ} {i : Inlet} {c : Param → Chest} {z : Param} {B : Box}

lemma LoadAt.lower (h : T.LoadAt k i c B z) (hle : n ≤ k) :
    T.LoadAt n i c B z :=
  { h with
    slab := h.slab.lower (by exact_mod_cast hle)
    u_joint := fun hp => (h.u_joint hp).of_le (by exact_mod_cast hle) }

lemma Runs.lower (h : T.Runs k Z i c) (hle : n ≤ k) : T.Runs n Z i c := by
  refine { h with loads := ?_ }
  obtain ⟨δ,hδ,h⟩ := h.loads
  exact ⟨δ,hδ, fun r hr => (h r hr).mono fun _ hz => hz.lower hle⟩

lemma Runs.near (h : T.Runs k Z i c) :
    ∀ᶠ z in 𝓝ˢ params, T.LoadAt k i c (T.box Z) z := by
  obtain ⟨δ,hδ,h⟩ := h.loads
  have e : (T.box Z).grow 0 = T.box Z := by simp [Box.grow]
  simpa only [e] using h 0 ⟨le_rfl,hδ.le⟩

lemma Runs.at (h : T.Runs k Z i c) (hz : z ∈ params) :
    T.LoadAt k i c (T.box Z) z :=
  mem_of_mem_nhds (nhds_le_nhdsSet hz h.near)

lemma Runs.good (h : T.Runs k Z i c) : (T.box Z).Good :=
  (h.at zero_mem_params).good

lemma Runs.late_subset (h : T.Runs k Z i c) :
    (Chest.late Z).set ⊆ (T.box Z).set := by
  rintro p ⟨hv,⟨hw,hw'⟩,hu⟩
  have : T.a ≤ 0.01 := h.neg.le.trans (by norm_num)
  exact ⟨⟨this.trans hv.1, hv.2⟩, ⟨hw, hw'.trans (h.width hv)⟩, hu⟩

end Tank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
