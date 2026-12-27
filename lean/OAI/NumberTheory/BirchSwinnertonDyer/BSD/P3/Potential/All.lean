module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Weyl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.ImplLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Pull

/-!
# Discrete curvature
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential


namespace HasCurvature

private lemma isolated {f : ℂ → ℝ} {μ : Mass} {s K : Set ℂ} {z : ℂ}
    (hf : HasCurvature f μ s) (hh : HasHarmonicRep f (s \ {z}))
    (hK : IsCompact K) (hKs : K ⊆ s) :
    μ.eval K = μ.eval {z} * (Measure.dirac z).real K := by
  classical
  have ho := hf.isOpen.sdiff isClosed_singleton (t := {z})
  have he {L} (hL : IsCompact L) (hLs : L ⊆ s \ {z}) : μ.eval L = 0 := by
    rw [(hf.mono ho sdiff_subset).eval_eq_proof (hh.hasCurvature_proof ho) hL hLs, Mass.eval_zero]
  by_cases hz : z ∈ K
  swap
  · rw [he hK (fun w hw => ⟨hKs hw, by rintro rfl; exact hz hw⟩)]
    simp [measureReal_def,hz]
  obtain ⟨ε,ha,hp,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let L := fun n => K \ ball z (ε n)
  have hL : Monotone L := fun _ _ h _ hw =>
    ⟨hw.1,fun hn => hw.2 (ball_subset_ball (ha.antitone h) hn)⟩
  have hs (n) : L n ⊆ K \ {z} := fun w hw =>
    ⟨hw.1,by rintro rfl; exact hw.2 (mem_ball_self (hp n))⟩
  have hu : K \ {z} = ⋃ n, L n := by
    refine Subset.antisymm ?_ (iUnion_subset hs)
    intro w hw
    have : 0 < dist w z := dist_pos.mpr hw.2
    obtain ⟨n,hn⟩ := (h0.eventually (gt_mem_nhds this)).exists
    exact mem_iUnion.mpr ⟨n,hw.1,not_lt.mpr hn.le⟩
  have hm : μ.pos (K \ {z}) = μ.neg (K \ {z}) := by
    rw [hu, hL.measure_iUnion, hL.measure_iUnion]
    refine iSup_congr fun n => ?_
    have hc : IsCompact (L n) := hK.diff isOpen_ball
    have hi := (hs n).trans (sdiff_subset.trans hKs)
    exact (ENNReal.toReal_eq_toReal_iff'
      (hf.finite.pos hc hi).ne (hf.finite.neg hc hi).ne).mp
      (sub_eq_zero.mp (he hc (fun _ h => ⟨hi h,(hs n h).2⟩)))
  have hr : μ.pos.real (K \ {z}) = μ.neg.real (K \ {z}) := congrArg ENNReal.toReal hm
  rw [measureReal_sdiff (singleton_subset_iff.mpr hz) (measurableSet_singleton _)
      (hf.finite.pos hK hKs).ne,
    measureReal_sdiff (singleton_subset_iff.mpr hz) (measurableSet_singleton _)
      (hf.finite.neg hK hKs).ne] at hr
  rw [show (Measure.dirac z).real K = 1 by simp [measureReal_def,hz], mul_one]
  unfold Mass.eval
  linarith

theorem atomicAt_proof {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ} {z : ℂ}
    (hf : HasCurvature f μ s) (hz : z ∈ s) (hh : HasHarmonicRep f (s \ {z})) :
    AtomicAt f z := by
  have h := ((hasCurvature_log_norm_sub_proof z).mono hf.isOpen
    (subset_univ _)).smul (μ.eval {z})
  let g := μ.eval {z} • (fun w => log ‖w-z‖)
  have hr : HasHarmonicRep (f-g) s := by
    apply (hf.sub h).hasHarmonicRep_proof
    intro w r _ hs
    rw [Mass.eval_sub (hf.finite.total (isCompact_closedBall ..) hs)
        (h.finite.total (isCompact_closedBall ..) hs),
      hf.isolated hh (isCompact_closedBall ..) hs,
      Mass.eval_smul, Mass.eval_ofMeasure, sub_self]
  have hg : AtomicAt g z := AtomicAt.log_norm_sub.1.smul _
  rw [← sub_add_cancel f g]
  exact (hr.atomic hf.isOpen z hz).add hg

end HasCurvature

private theorem atom_curvature {f : ℂ → ℝ} {z : ℂ} (ha : AtomicAt f z) :
    ∃ s, z ∈ s ∧ HasCurvature f (residue f z • Mass.ofMeasure (Measure.dirac z)) s := by
  obtain ⟨g,hg,_,he⟩ := ha.exists_model
  obtain ⟨t,hzt,ht,het⟩ := germ_iff.mp he
  obtain ⟨s,hst,hs,hzs⟩ := _root_.mem_nhds_iff.mp (inter_mem (ht.mem_nhds hzt) hg.eventually)
  have hn : HarmonicOnNhd g s := fun _ h => (hst h).2
  have h := (((hasCurvature_log_norm_sub_proof z).mono hs
    (subset_univ _)).smul (residue f z)).add
    ((HasHarmonicRep.of_harmonic hn).hasCurvature_proof hs)
  rw [add_zero] at h
  exact ⟨s,hzs,h.congr (het.mono (hst.trans inter_subset_left)).symm⟩

theorem HasCurvature.residue_eq_proof {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ} {z : ℂ}
    (hf : HasCurvature f μ s) (hz : z ∈ s) (ha : AtomicAt f z) :
    residue f z = μ.eval {z} := by
  obtain ⟨t,hzt,h⟩ := atom_curvature ha
  have ho := hf.isOpen.inter h.isOpen
  rw [(hf.mono ho inter_subset_left).eval_eq_proof (h.mono ho inter_subset_right)
    isCompact_singleton (singleton_subset_iff.mpr ⟨hz,hzt⟩)]
  simp [measureReal_def]

theorem HasCurvature.atomicOn_proof {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ}
    (hf : HasCurvature f μ s) (E : Set ℂ) (he : ∀ z ∈ s, ∀ᶠ w in 𝓝[≠] z, w ∉ E)
    (h : ∀ z r, 0 < r → closedBall z r ⊆ s \ E → μ.eval (closedBall z r) = 0) :
    AtomicOn f s ∧ (∀ z ∈ s \ E, residue f z = 0) := by
  have he' (z) (hz : z ∈ s) : ∀ᶠ w in 𝓝 z, w ∈ s ∧ (w ≠ z → w ∉ E) :=
    (hf.isOpen.eventually_mem hz).and (eventually_nhdsWithin_iff.mp (he z hz))
  have ho : IsOpen (s \ E) := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    filter_upwards [he' z hz.1] with w hw
    by_cases e : w = z
    · exact e.symm ▸ hz
    · exact ⟨hw.1,hw.2 e⟩
  have hr := (hf.mono ho sdiff_subset).hasHarmonicRep_proof h
  refine ⟨fun z hz => ?_,hr.residue_zero ho⟩
  obtain ⟨t,ht,hot,hzt⟩ := _root_.mem_nhds_iff.mp (he' z hz)
  exact (hf.mono hot (fun _ hx => (ht hx).1)).atomicAt_proof hzt
    (hr.mono (fun _ hx => ⟨(ht hx.1).1,(ht hx.1).2 hx.2⟩))

theorem AtomicOn.locallyIntegrableOn_proof {f : ℂ → ℝ} {s : Set ℂ}
    (hf : AtomicOn f s) : LocallyIntegrableOn f s := by
  intro z hz
  obtain ⟨t,hzt,h⟩ := atom_curvature (hf z hz)
  have hi := h.locallyIntegrable z hzt
  rw [h.isOpen.nhdsWithin_eq hzt] at hi
  exact hi.filter_mono nhdsWithin_le_nhds

theorem Atomic.locallyIntegrable_proof {f : ℂ → ℝ} (hf : Atomic f) : LocallyIntegrable f := by
  intro z
  simpa using hf.locallyIntegrableOn_proof z (mem_univ _)

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
