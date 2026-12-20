module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral lower limits by finite tests

A weak convergence lemma for measures with scaling along arbitrary filters.
Used on two-flag joint laws.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {l : Filter ι}

/-- Lower limit at least a. -/
def Lower (l : Filter ι) (f : ι → ℝ) (a : ℝ) : Prop :=
  ∀ b < a, ∀ᶠ i in l, b < f i

namespace Lower

variable {a b : ℝ} {f g : ι → ℝ}

lemma of_tendsto (h : Tendsto f l (𝓝 a)) : Lower l f a :=
  fun _ hb => h.eventually (lt_mem_nhds hb)

lemma add (hf : Lower l f a) (hg : Lower l g b) :
    Lower l (fun i => f i + g i) (a + b) := by
  intro c hc
  obtain ⟨d, hd, hd'⟩ := exists_between (sub_lt_iff_lt_add.mpr hc)
  filter_upwards [hf _ hd', hg _ (sub_lt_comm.mp hd)] with i hi hj
  exact (sub_lt_iff_lt_add'.mp hj).trans (add_lt_add_left hi _)

lemma mono (hf : Lower l f a) (h : ∀ᶠ i in l, f i ≤ g i) (h' : b ≤ a) : Lower l g b :=
  fun _ hb => ((hf _ (hb.trans_le h')).and h).mono fun _ hi => hi.1.trans_le hi.2

end Lower

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} {ν : ι → Measure X} [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (ν i)]

variable {k : ι → ℝ} {f g : X → ℝ} {P : Set (Set X)}

/-- If finite tests from P suffice to guarantee that g is at most f
even evaluated at a different point with the same outcomes, we can
bound lower limits. Localized to a measurable set B. -/
lemma lower_integral_tests
    (hk : ∀ᶠ i in l, 0 ≤ k i) (hg : Integrable g μ) (hf : ∀ i, Integrable f (ν i))
    (hun : univ ∈ P) (hmeas : ∀ s ∈ P, MeasurableSet s)
    (hmeet : ∀ s ∈ P, ∀ t ∈ P, s ∩ t ∈ P)
    (D : Finset P) {B : Set X} (hB : MeasurableSet B)
    (hm : ∀ s ∈ P,
      Tendsto (fun i => k i * (ν i).real (s ∩ B)) l (𝓝 (μ.real (s ∩ B))))
    (h : ∀ x ∈ B, ∀ y ∈ B, (∀ s ∈ D, x ∈ s.val ↔ y ∈ s.val) → g x ≤ f y) :
    Lower l (fun i => k i * ∫ x in B, f x ∂(ν i)) (∫ x in B, g x ∂μ) := by
  classical
  induction D using Finset.induction_on generalizing B with
  | empty =>
    obtain ⟨a, hga, haf⟩ : ∃ a, (∀ x ∈ B, g x ≤ a) ∧ ∀ y ∈ B, a ≤ f y := by
      refine ⟨sInf (f '' B), ?_, ?_⟩
      · exact fun x hx => le_csInf (Nonempty.image f ⟨x, hx⟩) (by
          rintro _ ⟨y, hy, rfl⟩
          exact h x hx y hy (by simp))
      · intro y hy
        refine csInf_le ⟨g y, ?_⟩ (mem_image_of_mem f hy)
        rintro _ ⟨z, hz, rfl⟩
        exact h y hy z hz (by simp)
    have ht : Tendsto (fun i => k i * ∫ _ in B, a ∂(ν i)) l (𝓝 (∫ _ in B, a ∂μ)) := by
      simp only [setIntegral_const, smul_eq_mul, ← mul_assoc]
      exact (by simpa only [univ_inter] using (hm univ hun).mul_const a)
    exact (Lower.of_tendsto ht).mono (hk.mono fun i hi => mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (integrable_const _).integrableOn (hf i).integrableOn hB haf) hi)
        (setIntegral_mono_on hg.integrableOn (integrable_const _).integrableOn hB hga)
  | @insert s D _ ih =>
    have hs := hmeas s.val s.prop
    have hi (p) (hp : p ∈ P) :
        Tendsto (fun i => k i * (ν i).real (p ∩ (B ∩ s.val))) l
          (𝓝 (μ.real (p ∩ (B ∩ s.val)))) := by
      rw [inter_comm B, ← inter_assoc]
      exact hm _ (hmeet p hp _ s.prop)
    have hd (p) (hp : p ∈ P) :
        Tendsto (fun i => k i * (ν i).real (p ∩ (B \ s.val))) l
          (𝓝 (μ.real (p ∩ (B \ s.val)))) := by
      have e (m : Measure X) [IsFiniteMeasure m] :
          m.real (p ∩ (B \ s.val)) = m.real (p ∩ B) - m.real (p ∩ (B ∩ s.val)) := by
        rw [← inter_sdiff_assoc, ← inter_assoc, eq_sub_iff_add_eq, add_comm,
          measureReal_inter_add_sdiff hs]
      simp only [e, mul_sub]
      exact (hm _ hp).sub (hi _ hp)
    have l₁ := ih (hB.inter hs) hi (fun x hx y hy hD => h x hx.1 y hy.1 (by
      rw [Finset.forall_mem_insert]
      exact ⟨iff_of_true hx.2 hy.2, hD⟩))
    have l₂ := ih (hB.diff hs) hd (fun x hx y hy hD => h x hx.1 y hy.1 (by
      rw [Finset.forall_mem_insert]
      exact ⟨iff_of_false hx.2 hy.2, hD⟩))
    have e (m : Measure X) (z : X → ℝ) (hz : Integrable z m) :
        ∫ x in B, z x ∂m = (∫ x in B ∩ s.val, z x ∂m) + ∫ x in B \ s.val, z x ∂m :=
      (congrArg (fun A => ∫ x in A, z x ∂m) (inter_union_sdiff B s.val).symm).trans
        (setIntegral_union disjoint_sdiff_inter.symm (hB.diff hs) hz.integrableOn hz.integrableOn)
    simp only [e μ g hg, fun i => e (ν i) f (hf i), mul_add]
    exact l₁.add l₂

variable [TopologicalSpace X] [OpensMeasurableSpace X] [LindelofSpace X]

/-- Near each point, the atom of some finite test set fits in any prescribed
neighborhood and is itself a neighborhood. -/
def Resolves (P : Set (Set X)) : Prop :=
  ∀ x : X, ∀ t ∈ 𝓝 x, ∃ D : Finset P,
    let s := {y | ∀ p ∈ D, x ∈ p.val ↔ y ∈ p.val}
    s ∈ 𝓝 x ∧ s ⊆ t

/-- Fatou bound for continuous nonnegative test functions. -/
lemma lower_integral
    (hun : univ ∈ P) (hmeas : ∀ s ∈ P, MeasurableSet s)
    (hmeet : ∀ s ∈ P, ∀ t ∈ P, s ∩ t ∈ P) (hres : Resolves P)
    (hk : ∀ᶠ i in l, 0 ≤ k i)
    (hm : ∀ s ∈ P, Tendsto (fun i => k i * (ν i).real s) l (𝓝 (μ.real s)))
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hf : Integrable f μ) (hν : ∀ i, Integrable f (ν i)) :
    Lower l (fun i => k i * ∫ x, f x ∂(ν i)) (∫ x, f x ∂μ) := by
  classical
  intro b hb
  obtain ⟨ε, hε, hb'⟩ : ∃ ε : ℝ, 0 < ε ∧ b < ∫ x, f x - ε ∂μ := by
    have ht : Continuous (fun ε : ℝ => ∫ x, f x - ε ∂μ) := by
      simp only [integral_sub hf (integrable_const _), integral_const]
      fun_prop
    exact ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      (((ht.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by simpa using hb)))).exists
  choose D hD using fun x => hres x _ ((hc.tendsto x)
    (Metric.ball_mem_nhds _ (half_pos hε)))
  let s (x : X) := {y | ∀ p ∈ D x, x ∈ p.val ↔ y ∈ p.val}
  have hd (x y) (hy : y ∈ s x) : dist (f y) (f x) < ε / 2 := (hD x).2 hy
  obtain ⟨t, hct, -, ht⟩ := isLindelof_univ.elim_nhds_subcover
    (fun x => interior (s x)) (fun x _ => interior_mem_nhds.mpr (hD x).1)
  have := hct.to_subtype
  let K (c : Finset t) := ⋃ x ∈ c, interior (s x.val)
  have hK (c) : MeasurableSet (K c) :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior).measurableSet
  have hmono : Monotone K := by
    intro c d h
    exact iUnion₂_mono' (fun x hx => ⟨x, h hx, Subset.rfl⟩)
  have hu : ⋃ c, K c = univ := by
    refine iUnion_eq_univ_iff.mpr fun y => ?_
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    exact ⟨{⟨x, hx⟩}, mem_iUnion₂.mpr ⟨⟨x, hx⟩, Finset.mem_singleton_self _, hxy⟩⟩
  have ht' := tendsto_setIntegral_of_monotone hK hmono (hf.sub (integrable_const ε)).integrableOn
  rw [hu, setIntegral_univ] at ht'
  obtain ⟨c, hbc⟩ := (ht'.eventually (lt_mem_nhds hb')).exists
  let g := (K c).indicator (fun x => f x - ε)
  have hbg : b < ∫ x, g x ∂μ := by
    rw [integral_indicator (hK c)]
    exact hbc
  suffices h : Lower l (fun i => k i * ∫ x, f x ∂(ν i)) (∫ x, g x ∂μ) from h b hbg
  rw [← setIntegral_univ (f := g)]
  have e : (fun i => k i * ∫ x, f x ∂(ν i)) =
      (fun i => k i * ∫ x in univ, f x ∂(ν i)) := by simp only [setIntegral_univ]
  rw [e]
  refine lower_integral_tests hk ((hf.sub (integrable_const ε)).indicator (hK c)) hν
    hun hmeas hmeet (c.biUnion (fun x => D x.val)) MeasurableSet.univ
    (fun p hp => by simpa only [inter_univ] using hm p hp) ?_
  intro y _ z _ e
  by_cases hy : y ∈ K c
  · rw [indicator_of_mem hy]
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy
    have hy' : y ∈ s x.val := interior_subset hxy
    have hz' : z ∈ s x.val := fun p hp =>
      (hy' p hp).trans (e _ (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩))
    exact sub_le_comm.mp ((le_abs_self _).trans
      ((dist_triangle (f y) (f x.val) (f z)).trans (by
        rw [dist_comm _ (f z)]
        exact (add_le_add (hd _ _ hy').le (hd _ _ hz').le).trans_eq (add_halves _))))
  · rw [indicator_of_notMem hy]
    exact hn _

end OAI.NumberTheory.BSD.RLim
