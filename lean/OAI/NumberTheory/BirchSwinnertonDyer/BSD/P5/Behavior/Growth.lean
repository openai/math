module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

/-- Caution: "discrete" here also includes closedness/local finiteness. -/
structure IsCubic (E : Set ℂ) : Prop where
  discrete : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ E
  count : (fun R => ((closedBall 0 R ∩ E).ncard : ℝ)) =O[atTop] fun R => R ^ 3

/-- Disk bounds for the potential and absolute mass, allowing a
radius-dependent presentation of the curvature. -/
structure DiskQuadratic (f : ℂ → ℝ) : Prop where
  growth : (fun R => ∫ z in closedBall 0 R, |f z|) =O[atTop] fun R => R ^ 4
  mass : ∃ C : ℝ, ∀ᶠ R in atTop, ∃ μ : Mass,
    HasCurvature f μ ∧ μ.total.real (closedBall 0 R) ≤ C * R ^ 2

structure FiniteGrowth (f : ℂ → ℝ) : Prop extends DiskQuadratic f where
  atomic : Atomic f
  cubic : IsCubic (support (residue f))

variable {f g : ℂ → ℝ} {μ : Mass} {E F K : Set ℂ}

/-- A convenient formulation of growth bounds. -/
lemma bigO_pow {f : ℝ → ℝ} (hf : ∀ R, 0 ≤ f R) (n : ℕ) :
    (f =O[atTop] fun R => R ^ n) ↔ ∃ C : ℝ, ∀ᶠ R in atTop, f R ≤ C * R ^ n := by
  rw [isBigO_iff]
  apply exists_congr
  intro C
  apply eventually_congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [norm_of_nonneg (hf R), norm_of_nonneg (pow_nonneg hR n)]

lemma bigO_of_le {ι : Type*} {u v w : ι → ℝ} {l : Filter ι}
    (hv : v =O[l] w) (hu : ∀ i, 0 ≤ u i) (h : ∀ᶠ i in l, u i ≤ v i) :
    u =O[l] w :=
  (IsBigO.of_bound' <| h.mono fun i hi => by
    rw [norm_of_nonneg (hu i)]; exact hi.trans (le_abs_self _)).trans hv

namespace IsCubic

lemma empty : IsCubic ∅ :=
  ⟨by simp, by simpa using (isBigO_zero (fun R : ℝ => R ^ 3) atTop)⟩

lemma finite_inter (h : IsCubic E) (hK : IsCompact K) : (K ∩ E).Finite := by
  have : Eᶜ ∈ codiscreteWithin K := by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
    exact fun z _ => (h.discrete z).mono fun _ hw => .inl hw
  simpa using hK.finite_sdiff_of_mem_codiscreteWithin this

lemma mono (h : IsCubic E) (hF : F ⊆ E) : IsCubic F := by
  refine ⟨fun z => (h.discrete z).mono fun _ hw h' => hw (hF h'), ?_⟩
  refine bigO_of_le h.count (fun _ => Nat.cast_nonneg _) (Eventually.of_forall fun R => ?_)
  exact Nat.cast_le.mpr (ncard_le_ncard (by gcongr) (h.finite_inter (isCompact_closedBall ..)))

lemma union (h : IsCubic E) (h' : IsCubic F) : IsCubic (E ∪ F) := by
  constructor
  · intro z
    filter_upwards [h.discrete z, h'.discrete z] using by simp +contextual
  refine bigO_of_le (h.count.add h'.count) (fun _ => Nat.cast_nonneg _) ?_
  filter_upwards with R
  rw [inter_union_distrib_left]
  exact_mod_cast ncard_union_le _ _

lemma of_bound (C : ℝ) (h : ∀ᶠ R in atTop, (closedBall 0 R ∩ E).Finite ∧
    ((closedBall 0 R ∩ E).ncard : ℝ) ≤ C * R ^ 3) : IsCubic E := by
  constructor
  · intro z
    obtain ⟨R,⟨hfin,_⟩,hz⟩ := (h.and (eventually_gt_atTop (dist z 0))).exists
    have he : ((closedBall 0 R ∩ E) \ {z})ᶜ ∈ 𝓝 z :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [he, closedBall_mem_nhds_of_mem hz] with w hw hw' hne hE
    exact hw ⟨⟨hw',hE⟩,hne⟩
  · exact (bigO_pow (fun _ => Nat.cast_nonneg _) _).mpr ⟨C,h.mono fun _ hR => hR.2⟩

end IsCubic

namespace DiskQuadratic

lemma of_cubic (h : DiskQuadratic f) (hc : HasCurvature f μ) (hE : IsCubic E)
    (hzero : ∀ z r, 0 < r → closedBall z r ⊆ Eᶜ → μ.eval (closedBall z r) = 0) :
    FiniteGrowth f := by
  obtain ⟨ha,hres⟩ := hc.atomicOn E (fun z _ => hE.discrete z)
    (fun _ _ hr hb => hzero _ _ hr fun _ hw => (hb hw).2)
  exact ⟨h, ha, hE.mono (fun z hz => not_not.mp fun he => hz (hres z ⟨mem_univ _, he⟩))⟩

lemma hasCurvature (h : DiskQuadratic f) : ∃ μ, HasCurvature f μ := by
  obtain ⟨_,_,μ,hμ,_⟩ := h.mass.imp (fun _ he => he.exists)
  exact ⟨μ,hμ⟩

lemma locallyIntegrable (h : DiskQuadratic f) : LocallyIntegrable f :=
  h.hasCurvature.choose_spec.univ_locallyIntegrable

lemma zero : DiskQuadratic 0 := by
  refine ⟨?_, 0, Eventually.of_forall fun _ => ⟨0, .zero isOpen_univ, by simp⟩⟩
  simpa using (isBigO_zero (fun R : ℝ => R^4) atTop)

lemma add (hf : DiskQuadratic f) (hg : DiskQuadratic g) : DiskQuadratic (f+g) := by
  constructor
  · refine bigO_of_le (hf.growth.add hg.growth)
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    filter_upwards with R
    have hK := isCompact_closedBall (0:ℂ) R
    have hfi := hf.locallyIntegrable.integrableOn_isCompact hK
    have hgi := hg.locallyIntegrable.integrableOn_isCompact hK
    rw [← integral_add hfi.abs hgi.abs]
    exact integral_mono (hfi.add hgi).abs (hfi.abs.add hgi.abs) (fun _ => abs_add_le ..)
  · obtain ⟨C,hC⟩ := hf.mass
    obtain ⟨D,hD⟩ := hg.mass
    refine ⟨C+D, ?_⟩
    filter_upwards [hC,hD] with R h₁ h₂
    obtain ⟨μ,hμ,h₁⟩ := h₁
    obtain ⟨ν,hν,h₂⟩ := h₂
    have hK := isCompact_closedBall (0:ℂ) R
    refine ⟨_, hμ.add hν, ?_⟩
    rw [Mass.total_add, measureReal_add_apply (hμ.finite.total hK (subset_univ _)).ne
      (hν.finite.total hK (subset_univ _)).ne, add_mul]
    exact add_le_add h₁ h₂

lemma smul (hf : DiskQuadratic f) (r : ℝ) : DiskQuadratic (r • f) := by
  constructor
  · simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, integral_const_mul]
      using hf.growth.const_mul_left |r|
  · obtain ⟨C,hC⟩ := hf.mass
    refine ⟨|r| * C, ?_⟩
    filter_upwards [hC] with R h₁
    obtain ⟨μ,hμ,h₁⟩ := h₁
    refine ⟨_, hμ.smul r, ?_⟩
    rw [Mass.total_smul, Measure.real, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg r), mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg r)

lemma neg (hf : DiskQuadratic f) : DiskQuadratic (-f) := by
  simpa using hf.smul (-1)

lemma sub (hf : DiskQuadratic f) (hg : DiskQuadratic g) : DiskQuadratic (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma congr (hf : DiskQuadratic f) (he : f =ᵐ[volume] g) : DiskQuadratic g := by
  constructor
  · refine hf.growth.congr ?_ (fun _ => rfl)
    intro R
    exact integral_congr_ae (ae_restrict_of_ae <| he.mono fun _ hw => congrArg abs hw)
  · obtain ⟨C,hC⟩ := hf.mass
    refine ⟨C, ?_⟩
    filter_upwards [hC] with R h₁
    obtain ⟨μ,hμ,h₁⟩ := h₁
    exact ⟨μ,hμ.congr (aeOn_univ.mpr he),h₁⟩

lemma sum {ι : Type*} {I : Finset ι} {F : ι → ℂ → ℝ}
    (h : ∀ i ∈ I, DiskQuadratic (F i)) : DiskQuadratic (∑ i ∈ I, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma residue_mass (hf : DiskQuadratic f) (ha : Atomic f) :
    (fun R => ∑ᶠ z ∈ closedBall 0 R, |residue f z|) =O[atTop] fun R => R ^ 2 := by
  obtain ⟨C,hC⟩ := hf.mass
  refine (bigO_pow (fun R => finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _) _).mpr
    ⟨C, ?_⟩
  filter_upwards [hC] with R h₁
  obtain ⟨μ,hμ,h₁⟩ := h₁
  exact (hμ.le_total ha (isCompact_closedBall ..) (subset_univ _)).trans h₁

lemma of_atomic (ha : Atomic f)
    (hg : (fun R => ∫ z in closedBall 0 R, |f z|) =O[atTop] fun R => R ^ 4)
    (hm : (fun R => ∑ᶠ z ∈ closedBall 0 R, |residue f z|) =O[atTop] fun R => R ^ 2) :
    DiskQuadratic f := by
  obtain ⟨C,hC⟩ := (bigO_pow (fun R =>
    finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _) _).mp hm
  refine ⟨hg, C, ?_⟩
  filter_upwards [hC] with R h₁
  refine ⟨_, ha.hasCurvature isOpen_univ, ?_⟩
  rwa [ha.total_atoms (isCompact_closedBall ..) (subset_univ _)]

end DiskQuadratic

namespace FiniteGrowth

lemma zero : FiniteGrowth 0 := by
  refine ⟨.zero, AtomicOn.zero, IsCubic.empty.mono fun z hz => ?_⟩
  exact (hz AtomicAt.residue_zero).elim

lemma add (hf : FiniteGrowth f) (hg : FiniteGrowth g) : FiniteGrowth (f+g) := by
  refine ⟨hf.toDiskQuadratic.add hg.toDiskQuadratic, hf.atomic.add hg.atomic,
    (hf.cubic.union hg.cubic).mono ?_⟩
  intro z
  contrapose!
  simp only [mem_union, mem_support, not_or, not_not]
  rintro ⟨h₁,h₂⟩
  rw [(hf.atomic.at_point z).residue_add (hg.atomic.at_point z), h₁, h₂, add_zero]

lemma smul (hf : FiniteGrowth f) (r : ℝ) : FiniteGrowth (r • f) := by
  refine ⟨hf.toDiskQuadratic.smul r, hf.atomic.smul r, hf.cubic.mono ?_⟩
  intro z
  contrapose!
  simp only [mem_support, not_not]
  intro h
  rw [(hf.atomic.at_point z).residue_smul, h, mul_zero]

lemma neg (hf : FiniteGrowth f) : FiniteGrowth (-f) := by
  simpa using hf.smul (-1)

lemma sub (hf : FiniteGrowth f) (hg : FiniteGrowth g) : FiniteGrowth (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma congr (hf : FiniteGrowth f) (he : f =ᵐ[volume] g) : FiniteGrowth g :=
  ⟨hf.toDiskQuadratic.congr he, hf.atomic.ae_congr he, hf.atomic.residue_eq he ▸ hf.cubic⟩

lemma sum {ι : Type*} {I : Finset ι} {F : ι → ℂ → ℝ}
    (h : ∀ i ∈ I, FiniteGrowth (F i)) : FiniteGrowth (∑ i ∈ I, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end FiniteGrowth

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
