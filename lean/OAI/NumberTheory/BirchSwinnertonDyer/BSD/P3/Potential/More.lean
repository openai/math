module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API

/-!
# Potentials with discrete curvature: the measure

An explicit Dirac sum and comparison with a meromorphic continuation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {f g : ℂ → ℝ} {μ : Mass} {s t K : Set ℂ} {z : ℂ} {P : Finset ℂ}

lemma support_abs_real (f : ℂ → ℝ) : support (fun z => |f z|) = support f := by
  ext z; simp

namespace Mass

def atom (f : ℂ → ℝ) (z : ℂ) : Mass := f z • ofMeasure (Measure.dirac z)

/-- To present a signed measure as weighted sum of Dirac masses
(for locally finite masses). -/
def atoms (f : ℂ → ℝ) : Mass :=
  ⟨Measure.sum fun z => (atom f z).pos, Measure.sum fun z => (atom f z).neg⟩

lemma eval_atom :
    (atom f z).eval K = K.indicator f z := by
  classical
  simp only [atom, eval_smul, eval_ofMeasure, Measure.real, Measure.dirac_apply]
  by_cases hz : z ∈ K <;> simp [hz]

lemma total_atom :
    (atom f z).total K = ENNReal.ofReal |K.indicator f z| := by
  classical
  simp only [atom, total_smul, total_ofMeasure, Measure.smul_apply, Measure.dirac_apply]
  by_cases hz : z ∈ K <;> simp [hz]

lemma total_atom_lt_top : (atom f z).total K < ⊤ := by
  rw [total_atom]; exact ENNReal.ofReal_lt_top

private theorem sums_atoms (hK : MeasurableSet K) (hP : K ∩ support f ⊆ P) :
    (atoms f).pos K = ∑ z ∈ P, (atom f z).pos K ∧
    (atoms f).neg K = ∑ z ∈ P, (atom f z).neg K := by
  classical
  have hz (z) (hz : z ∉ P) := show (atom f z).total K = 0 by
    rw [total_atom]
    by_cases h : z ∈ K
    · simp [h, show f z = 0 from not_not.mp fun h' => hz (hP ⟨h,h'⟩)]
    simp [h]
  simp only [total, Measure.add_apply, add_eq_zero] at hz
  simp only [atoms, Measure.sum_apply _ hK]
  exact ⟨tsum_eq_sum fun z h => (hz z h).1, tsum_eq_sum fun z h => (hz z h).2⟩

lemma eval_atoms_sum (hK : MeasurableSet K) (hP : K ∩ support f ⊆ P) :
    (atoms f).eval K = (∑ z ∈ P, atom f z).eval K := by
  rw [eval_sum (fun z _ => total_atom_lt_top)]
  obtain ⟨h₁, h₂⟩ := sums_atoms hK hP
  simp only [eval, Measure.real, h₁, h₂]
  rw [ENNReal.toReal_sum (fun z _ => (total_lt_top.mp total_atom_lt_top).1.ne),
      ENNReal.toReal_sum (fun z _ => (total_lt_top.mp total_atom_lt_top).2.ne),
      Finset.sum_sub_distrib]

lemma eval_atoms (hK : MeasurableSet K) (hf : (K ∩ support f).Finite) :
    (atoms f).eval K = ∑ᶠ z ∈ K, f z := by
  rw [eval_atoms_sum hK hf.coe_toFinset.ge, eval_sum fun z _ => total_atom_lt_top]
  simp_rw [eval_atom]
  rw [finsum_mem_eq_sum f hf]
  exact Finset.sum_congr rfl fun z hz => indicator_of_mem (hf.mem_toFinset.mp hz).1 f

lemma total_atoms (hK : MeasurableSet K) (hf : (K ∩ support f).Finite) :
    (atoms f).total K = ENNReal.ofReal (∑ᶠ z ∈ K, |f z|) := by
  obtain ⟨h₁, h₂⟩ := sums_atoms hK hf.coe_toFinset.ge
  rw [total, Measure.add_apply, h₁, h₂, ← Finset.sum_add_distrib]
  rw [finsum_mem_eq_sum_of_subset (fun z => |f z|) (t := hf.toFinset)
    (by simp [support_abs_real]) (by simp), ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← Measure.add_apply, ← total, total_atom, indicator_of_mem (hf.mem_toFinset.mp hz).1]

end Mass

lemma residue_log_norm_sub_of_ne {w : ℂ} (hne : w ≠ z) :
    residue (fun v => log ‖v - z‖) w = 0 :=
  residue_log_norm_of_ne (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)

def logSum (f : ℂ → ℝ) (P : Finset ℂ) : ℂ → ℝ :=
  ∑ z ∈ P, f z • fun w => log ‖w - z‖

lemma atomic_logSum : Atomic (logSum f P) :=
  AtomicOn.sum (fun z _ => (atomic_log_norm_sub z).smul (f z))

lemma hasCurvature_logSum :
    HasCurvature (logSum f P) (∑ z ∈ P, Mass.atom f z) :=
  HasCurvature.sum isOpen_univ (fun z _ => (hasCurvature_log_norm_sub z).smul (f z))

lemma residue_logSum :
    residue (logSum f P) z = (↑P : Set ℂ).indicator f z := by
  classical
  rw [logSum, AtomicAt.residue_sum (fun w _ => ((atomic_log_norm_sub w).at_point z).smul _)]
  simp_rw [((atomic_log_norm_sub _).at_point z).residue_smul]
  by_cases h : z ∈ P
  · rw [indicator_of_mem (show z ∈ (↑P : Set ℂ) from h),
      Finset.sum_eq_single_of_mem z h, (AtomicAt.log_norm_sub (z := z)).2.1, mul_one]
    intro w _ hne
    rw [residue_log_norm_sub_of_ne hne.symm, mul_zero]
  · rw [indicator_of_notMem (show z ∉ (↑P : Set ℂ) from h), Finset.sum_eq_zero]
    intro w hw
    rw [residue_log_norm_sub_of_ne (show z ≠ w by rintro rfl; contradiction), mul_zero]

namespace AtomicOn

lemma atoms_finite (hf : AtomicOn f s) :
    (Mass.atoms (residue f)).FiniteOn s := by
  rw [Mass.finiteOn_iff]
  intro K hK hKs
  rw [Mass.total_atoms hK.measurableSet (hf.finite_residues hK hKs)]
  exact ENNReal.ofReal_lt_top

lemma residue_sub_logSum (hf : AtomicOn f s)
    (hP : s ∩ support (residue f) ⊆ P) (hz : z ∈ s) :
    residue (f - logSum (residue f) P) z = 0 := by
  rw [(hf z hz).residue_sub (atomic_logSum.at_point z), residue_logSum, sub_eq_zero]
  by_cases h : z ∈ (↑P : Set ℂ)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    exact not_not.mp fun h' => h (hP ⟨hz,h'⟩)

private lemma hasCurvature_of_finite (hf : AtomicOn f s) (hs : IsOpen s)
    (hP : s ∩ support (residue f) ⊆ P) :
    HasCurvature f (Mass.atoms (residue f)) s := by
  have hh : HasHarmonicRep (f - logSum (residue f) P) s :=
    (hf.sub (atomic_logSum.mono (subset_univ s))).hasHarmonicRep hs
      (fun _ hz => hf.residue_sub_logSum hP hz)
  have hc := (hh.hasCurvature hs).add
    ((hasCurvature_logSum (f := residue f) (P := P)).mono hs (subset_univ _))
  rw [sub_add_cancel, zero_add] at hc
  refine hc.congr_eval hf.atoms_finite (fun _ _ _ h => Eq.symm ?_)
  exact Mass.eval_atoms_sum measurableSet_closedBall ((inter_subset_inter_left _ h).trans hP)

lemma hasCurvature (hf : AtomicOn f s) (hs : IsOpen s) :
    HasCurvature f (Mass.atoms (residue f)) s := by
  refine ⟨hs, hf.locallyIntegrableOn, hf.atoms_finite, fun φ hφ hc h => ?_⟩
  obtain ⟨K,hK,hi,hKs⟩ := exists_compact_between hc hs h
  have hP := hf.finite_residues hK hKs
  exact ((hf.mono (interior_subset.trans hKs)).hasCurvature_of_finite isOpen_interior
    ((inter_subset_inter_left _ interior_subset).trans hP.coe_toFinset.ge)).test φ hφ hc hi

lemma total_atoms (hf : AtomicOn f s) (hK : IsCompact K) (hKs : K ⊆ s) :
    (Mass.atoms (residue f)).total.real K = ∑ᶠ z ∈ K, |residue f z| := by
  rw [Measure.real, Mass.total_atoms hK.measurableSet (hf.finite_residues hK hKs),
    ENNReal.toReal_ofReal (finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _)]

end AtomicOn

lemma HasCurvature.eval_atomic (hc : HasCurvature f μ s) (hf : AtomicOn f s)
    (hK : IsCompact K) (hKs : K ⊆ s) :
    μ.eval K = ∑ᶠ z ∈ K, residue f z := by
  rw [hc.eval_eq (hf.hasCurvature hc.isOpen) hK hKs,
    Mass.eval_atoms hK.measurableSet (hf.finite_residues hK hKs)]

lemma HasCurvature.le_total (hc : HasCurvature f μ s) (hf : AtomicOn f s)
    (hK : IsCompact K) (hKs : K ⊆ s) :
    (∑ᶠ z ∈ K, |residue f z|) ≤ μ.total.real K := by
  have hP : (K ∩ support (fun z => |residue f z|)).Finite := by
    simpa [support_abs_real] using hf.finite_residues hK hKs
  rw [finsum_mem_eq_sum _ hP]
  have hm z (hz : z ∈ hP.toFinset) := hKs (hP.mem_toFinset.mp hz).1
  have ht z hz := hc.finite.total isCompact_singleton (singleton_subset_iff.mpr (hm z hz))
  calc
    _ ≤ ∑ z ∈ hP.toFinset, μ.total.real {z} := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [hc.residue_eq (hm z hz) (hf z (hm z hz))]
      exact Mass.abs_eval_le (ht z hz)
    _ ≤ _ := by
      rw [← measureReal_biUnion_finset ?_ (fun _ _ => measurableSet_singleton _)
        (fun z hz => (ht z hz).ne)]
      · exact measureReal_mono (iUnion₂_subset fun z hz =>
          singleton_subset_iff.mpr (hP.mem_toFinset.mp hz).1) (hc.finite.total hK hKs).ne
      · exact fun _ _ _ _ h => disjoint_singleton.mpr h

lemma AtomicOn.meromorphic_continue (hf : AtomicOn f s) {L : ℂ → ℂ}
    (hL : MeromorphicOn L s) (hs : IsOpen s) (hc : IsPreconnected s)
    (hz : z ∈ s) (hne : meromorphicOrderAt L z ≠ ⊤)
    (he : f =ᶠ[𝓝 z ⊓ ae volume] fun w => log ‖L w‖) :
    AEOn f (fun w => log ‖L w‖) s ∧
      (∀ w ∈ s, meromorphicOrderAt L w ≠ ⊤) ∧
      (∀ w ∈ s, residue f w = (meromorphicOrderAt L w).untop₀) := by
  have hae := hf.identity_germ (atomicOn_log_norm hL) hs hc hz he
  refine ⟨hae, fun _ hw => hL.meromorphicOrderAt_ne_top_of_isPreconnected hc hz hw hne,
    fun w hw => ?_⟩
  rw [hf.residue_congr hs hae hw, residue_log_norm (hL w hw)]

lemma AtomicOn.hasCurvature_pos (hf : AtomicOn f s) (hs : IsOpen s)
    (h : ∀ z ∈ s, 0 ≤ residue f z) :
    HasCurvature f (.ofMeasure (Mass.atoms (residue f)).total) s := by
  apply (hf.hasCurvature hs).congr_eval (.ofMeasure (fun _ hK hKs => hf.atoms_finite.total hK hKs))
  intro z r _ hr
  rw [Mass.eval_ofMeasure, hf.total_atoms (isCompact_closedBall z r) hr,
    (hf.hasCurvature hs).eval_atomic hf (isCompact_closedBall z r) hr]
  exact finsum_mem_congr rfl (fun w hw => (abs_of_nonneg (h _ (hr hw))).symm)

lemma Atomic.ae_regular_univ (hf : Atomic f) : f =ᵐ[volume] regular f :=
  aeOn_univ.mp (AtomicOn.ae_regular hf isOpen_univ)

lemma Atomic.ae_congr (hf : Atomic f) (he : f =ᵐ[volume] g) : Atomic g :=
  hf.congr isOpen_univ (aeOn_univ.mpr he)

lemma Atomic.residue_eq (hf : Atomic f) (he : f =ᵐ[volume] g) :
    residue f = residue g :=
  funext fun _ => hf.residue_congr isOpen_univ (aeOn_univ.mpr he) (mem_univ _)

lemma Atomic.regular_eq (hf : Atomic f) (he : f =ᵐ[volume] g) :
    regular f = regular g :=
  funext fun _ => hf.regular_congr isOpen_univ (aeOn_univ.mpr he) (mem_univ _)

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
