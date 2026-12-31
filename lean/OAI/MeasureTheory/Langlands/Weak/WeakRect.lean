module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A criterion for weak convergence via rectangles

Finite measures along arbitrary filters. Reduce to the probability criterion for a π-system
by normalization and passing to the coarser filter of convergence on countably many tests.
-/

public section

open Filter MeasureTheory Set Topology

namespace OAI.MeasureTheory.Langlands.Weak

variable {X I : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter I}

lemma tendsto_of_countable_piSystem {S : Set (Set X)}
    (hc : S.Countable) (hp : IsPiSystem S)
    (hmeas : ∀ s ∈ S, MeasurableSet s)
    (hb : ∀ u, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u)
    {μ : I → FiniteMeasure X} {ν : FiniteMeasure X}
    (hm : Tendsto (fun i => (μ i).mass) l (𝓝 ν.mass))
    (ht : ∀ s ∈ S, Tendsto (fun i => μ i s) l (𝓝 (ν s))) :
    Tendsto μ l (𝓝 ν) := by
  by_cases hν : ν = 0
  · subst ν
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hm)
  have hn := ν.mass_nonzero_iff.mpr hν
  let test (p : ProbabilityMeasure X) (s : S) := p s
  have normed : Tendsto (fun i => test (μ i).normalize) l (𝓝 (test ν.normalize)) := by
    refine tendsto_pi_nhds.mpr fun s => ?_
    simp only [test, ν.normalize_eq_of_nonzero hν]
    refine ((hm.inv₀ hn).mul (ht s s.2)).congr' ?_
    filter_upwards [hm.eventually (isOpen_ne.mem_nhds hn)] with i hi
    exact ((μ i).normalize_eq_of_nonzero ((μ i).mass_nonzero_iff.mp hi) s).symm

  have := hc.to_subtype
  let L := comap test (𝓝 (test ν.normalize))
  have he : Tendsto id L (𝓝 ν.normalize) := by
    apply hp.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hb
    have : Tendsto test L (𝓝 (test ν.normalize)) := tendsto_comap
    intro s hs
    exact tendsto_pi_nhds.mp this ⟨s, hs⟩
  exact FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    (he.comp (tendsto_comap_iff.mpr normed)) hm

private lemma inter_mem {T : Set ℝ} {s t : Set ℝ}
    (hs : s ∈ image2 Ico T T) (ht : t ∈ image2 Ico T T) : s ∩ t ∈ image2 Ico T T := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hs
  obtain ⟨c,hc,d,hd,rfl⟩ := ht
  refine ⟨max a c, ?_, min b d, ?_, Ico_inter_Ico.symm⟩
  · rcases le_total a c with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  · rcases le_total b d with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]

private lemma exists_Ico {T : Set ℝ} (h : Dense T) {x : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 x) :
    ∃ s ∈ image2 Ico T T, s ∈ 𝓝 x ∧ s ⊆ u := by
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨p,hp,hap,hpx⟩ := h.exists_between ha
  obtain ⟨q,hq,hxq,hqb⟩ := h.exists_between hb
  exact ⟨Ico p q, ⟨_,hp,_,hq,rfl⟩, Ico_mem_nhds hpx hxq,
    fun _ hy => hab ⟨hap.trans_le hy.1, hy.2.trans hqb⟩⟩

/-- Convergence on a dense family of upper quadrants, plus convergence of mass, implies
weak convergence of finite measures on the plane. -/
lemma tendsto_of_upper {μ : I → FiniteMeasure (ℝ × ℝ)} {ν : FiniteMeasure (ℝ × ℝ)}
    {S T : Set ℝ} (hs : Dense S) (ht : Dense T)
    (hm : Tendsto (fun i => (μ i).toMeasure.real univ) l (𝓝 (ν.toMeasure.real univ)))
    (h : ∀ x ∈ S, ∀ y ∈ T, Tendsto (fun i => (μ i).toMeasure.real (Ici x ×ˢ Ici y)) l
      (𝓝 (ν.toMeasure.real (Ici x ×ˢ Ici y)))) :
    Tendsto μ l (𝓝 ν) := by
  obtain ⟨A,ha,ca,da⟩ := hs.exists_countable_dense_subset
  obtain ⟨B,hb,cb,db⟩ := ht.exists_countable_dense_subset
  refine tendsto_of_countable_piSystem
    ((ca.image2 ca Ico).image2 (cb.image2 cb Ico) Set.prod)
    ?_ ?_ ?_ (NNReal.tendsto_coe.mp hm) ?_
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩ _
    exact ⟨_, inter_mem hs hu, _, inter_mem ht hv, prod_inter_prod.symm⟩
  · rintro _ ⟨_,⟨_,_,_,_,rfl⟩,_,⟨_,_,_,_,rfl⟩,rfl⟩
    exact measurableSet_Ico.prod measurableSet_Ico
  · rintro w hw ⟨x,y⟩ hxy
    obtain ⟨u,hu,v,hv,hsub⟩ := mem_nhds_prod_iff.mp (hw.mem_nhds hxy)
    obtain ⟨s,hs,hsx,hsu⟩ := exists_Ico da hu
    obtain ⟨t,ht,hty,htv⟩ := exists_Ico db hv
    exact ⟨_, ⟨s,hs,t,ht,rfl⟩, prod_mem_nhds hsx hty,
      (prod_mono hsu htv).trans hsub⟩

  let P (s) := Tendsto (fun i => (μ i).toMeasure.real s) l (𝓝 (ν.toMeasure.real s))
  have diff {s t} (sub : t ⊆ s) (mt : MeasurableSet t) (hs : P s) (ht : P t) : P (s \ t) := by
    have e (ρ : FiniteMeasure (ℝ × ℝ)) :=
      measureReal_sdiff (μ := ρ.toMeasure) sub mt
    unfold P
    simp_rw [e]
    exact hs.sub ht
  intro w hw
  suffices P w from NNReal.tendsto_coe.mp this
  rcases eq_empty_or_nonempty w with rfl | ⟨z,hz⟩
  · simp only [P, measureReal_empty]
    exact tendsto_const_nhds
  obtain ⟨_,⟨a,ha',b,hb',rfl⟩,_,⟨c,hc',d,hd',rfl⟩,rfl⟩ := hw
  have ab : a ≤ b := hz.1.1.trans hz.1.2.le
  have cd : c ≤ d := hz.2.1.trans hz.2.2.le
  have stripe (y) (hy : y ∈ T) : P (Ico a b ×ˢ Ici y) := by
    rw [show Ico a b ×ˢ Ici y = Ici a ×ˢ Ici y \ Ici b ×ˢ Ici y by
      rw [prod_sdiff_prod, sdiff_self, Ici_sdiff_Ici]; simp]
    exact diff (prod_mono (Ici_subset_Ici.mpr ab) Subset.rfl)
      (measurableSet_Ici.prod measurableSet_Ici)
      (h _ (ha ha') _ hy) (h _ (ha hb') _ hy)
  change P (Ico a b ×ˢ Ico c d)
  rw [show Ico a b ×ˢ Ico c d = Ico a b ×ˢ Ici c \ Ico a b ×ˢ Ici d by
    rw [prod_sdiff_prod, sdiff_self, Ici_sdiff_Ici]; simp]
  exact diff (prod_mono Subset.rfl (Ici_subset_Ici.mpr cd))
    (measurableSet_Ico.prod measurableSet_Ici)
    (stripe c (hb hc')) (stripe d (hb hd'))

end OAI.MeasureTheory.Langlands.Weak
