module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Typical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API


namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set MeasureTheory Asymptotics
open Metric hiding mem_nhds_iff
open BSD.P3.Potential BSD.Chart
open scoped Topology ENNReal

namespace BSD.P6

open BSD.P3.Germ

noncomputable section

namespace Listed

@[expose] public def center : ℚ × ℚ → ℂ :=
  Complex.equivRealProdCLM.symm ∘ Prod.map Rat.cast Rat.cast

public abbrev Sample := (ℚ × ℚ) × {q : ℚ // 0 < (q : ℝ)}

@[expose] public def test (i : Sample) : Disk := ⟨center i.1, i.2.val, i.2.property.le⟩

public lemma test_pos (i : Sample) : 0 < (test i).r := i.2.property

private lemma exists_sample (D : Disk) {U} (o : IsOpen U) (h : D.set ⊆ U) :
    ∃ i, D ≤ test i ∧ (test i).set ⊆ U := by
  obtain ⟨ε,hε,h⟩ := D.compact.exists_cthickening_subset_open o h
  rw [Disk.set, cthickening_closedBall hε.le D.nonneg] at h
  have dc : DenseRange center :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
  obtain ⟨z,hz⟩ := dc.exists_dist_lt D.c (show 0 < ε / 3 by positivity)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show D.r + ε/3 < D.r + 2*ε/3 by linarith)
  refine ⟨⟨z,q,by linarith [D.nonneg]⟩, Disk.le_iff.mpr ?_,
    (closedBall_subset_closedBall' ?_).trans h⟩ <;>
    dsimp only [test] <;> linarith [dist_comm D.c (center z)]

/-- Cost threshold on listed disks and their subdisks yields the
normalized single-measure budget on all disks. -/
public theorem one_detector {P : Disk → Prop}
    {μ : Measure ℂ} {δ : ℝ≥0∞} (hb : Blue μ 3) (hd : 0 < δ)
    (h : ∀ i, μ (test i).set < δ → ∀ d ≤ test i, 0 < d.r → P d) :
    Blue (δ⁻¹ • μ) 3 ∧
      ∀ D : Disk, 0 < D.r → (δ⁻¹ • μ) D.set < 1 → P D := by
  have := hb.locallyFinite
  refine ⟨hb.smul (ENNReal.inv_ne_top.mpr hd.ne'),fun D hD hμ => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (.inl hd.ne') (.inr D.compact.measure_lt_top.ne), one_mul] at hμ
  obtain ⟨_,hU,o,hU'⟩ := Set.exists_isOpen_lt_of_lt _ _ hμ
  obtain ⟨i,hi,hi'⟩ := exists_sample D o hU
  exact h i ((measure_mono hi').trans_lt hU') D hi hD

end Listed

end

variable {ι : Type*} {pts : ι → Set ℂ} {admitDisk : ι → Prop}

/-- Atomicity with sparse exceptions, from the disk Euler test. -/
public theorem atomic_sparse
    (cover : ∀ z r, 0 < r → ∃ D, admitDisk D ∧ pts D = closedBall z r)
    {f : ℂ → ℝ} {ν : Mass} (hf : HasCurvature f ν)
    {E} (he : Sparse E)
    (h : ∀ z ∉ E, ∃ U ∈ 𝓝 z,
      ∀ D, admitDisk D → pts D ⊆ U → ν.eval (pts D) = 0) :
    Atomic f ∧ Function.support (residue f) ⊆ E := by
  have away (z : ℂ) (hz : z ∉ E) : AtomicAt f z ∧ residue f z = 0 := by
    obtain ⟨U, hu, hn⟩ := h z hz
    obtain ⟨V, hvu, ho, hzv⟩ := mem_nhds_iff.mp hu
    have rep : HasHarmonicRep f V := by
      apply (hf.mono ho (subset_univ _)).hasHarmonicRep
      intro w r hr hrv
      obtain ⟨D, ha, hd⟩ := cover w r hr
      rw [← hd] at hrv ⊢
      exact hn D ha (hrv.trans hvu)
    exact ⟨rep.atomic ho _ hzv, rep.residue_zero ho _ hzv⟩
  refine ⟨?_, fun z hz ↦ by_contra fun hz' ↦ hz (away z hz').2⟩
  intro z _
  obtain ⟨U, hu, ho, hzu⟩ := mem_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (he.discrete z))
  apply (hf.mono ho (subset_univ _)).atomicAt hzu
  have aw (w : ℂ) (hw : w ∈ U \ {z}) := away w (hu hw.1 hw.2)
  exact AtomicOn.hasHarmonicRep (fun w hw ↦ (aw w hw).1)
    (ho.sdiff isClosed_singleton) (fun w hw ↦ (aw w hw).2)

end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
