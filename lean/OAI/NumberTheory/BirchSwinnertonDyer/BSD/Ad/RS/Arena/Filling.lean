module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Fund
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeLSC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.FillProof.FillingProof

/-! # Filling API: projection, measures and lower semicontinuity at fixed level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]

theorem exists_filling [T2Space R] [ConnectedSpace R]
    (a : Arena R Γ) (K : Subgroup Γ) [K.Normal] [K.FiniteIndex] :
    Nonempty (a.Filling K) :=
  FillProof.exists_filling a K

variable {a : Arena R Γ} {K : Subgroup Γ} [K.Normal] (c : a.Filling K)

namespace Filling

lemma continuous_proj : Continuous c.proj :=
  continuous_iff_continuousAt.mpr fun x ↦ (c.ét_proj x).continuousAt

lemma open_proj : IsOpenMap c.proj :=
  fun _ hs ↦ ÉtOn.isOpen_image (fun x _ ↦ c.ét_proj x) hs

lemma preimage_image (s : Set R) :
    c.proj ⁻¹' (c.proj '' s) = saturate K s := by
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨g,hg,rfl⟩ := c.proj_eq.mp e.symm
    exact ⟨⟨g,hg⟩,hy⟩
  · rintro ⟨k,hk⟩
    exact ⟨_,hk,c.period_proj k k.property _⟩

lemma inj_proj {s : Set R} (hs : Slice K s) :
    InjOn c.proj s := by
  intro x hx y hy e
  obtain ⟨g,hg,rfl⟩ := c.proj_eq.mp e
  change _ = (⟨g,hg⟩ : K) • x
  rw [hs hx ⟨g,hg⟩ hy,one_smul]

variable [K.FiniteIndex]

lemma finite_ends : (range c.proj)ᶜ.Finite := by
  rw [c.ends]
  apply (finite_range (fun p : a.Cusp × (Γ ⧸ K) ↦ c.disk p.1 p.2.out 0)).subset
  rintro _ ⟨i,g,rfl⟩
  let q : Γ ⧸ K := QuotientGroup.mk g
  refine ⟨(i,q),(c.center_eq ..).mpr ⟨rfl,0,?_⟩⟩
  simpa [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem (N:=K) (x:=q.out) (y:=g)).mp (by simp [q])

lemma dense_proj [Nonempty R] : DenseRange c.proj := by
  have hc : IsClopen (closure (range c.proj)) :=
    ⟨isClosed_closure,isClosed_compl_iff.mp
      (c.finite_ends.subset (compl_subset_compl.mpr subset_closure)).isClosed⟩
  exact dense_iff_closure_eq.mpr (hc.eq_univ (range_nonempty c.proj).closure)

variable [MeasurableSpace R] [BorelSpace R] [T2Space R] [Countable Γ]

omit [K.FiniteIndex] in
lemma inj_fundK : InjOn c.proj (a.fundK K) := c.inj_proj (a.tiles_fundK K).slice

omit [K.FiniteIndex] in
lemma image_fundK : c.proj '' a.fundK K = range c.proj := by
  refine (image_subset_range ..).antisymm ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk⟩ := (a.tiles_fundK K x).exists
  exact ⟨_,hk,c.period_proj k k.property _⟩

lemma compact_proj {s : Set R} (hs : IsClosed s) {h : ℝ}
    (hh : s ⊆ (a.tail h)ᶜ) (hinv : ∀ x ∈ s, ∀ k : K, k • x ∈ s) :
    IsCompact (c.proj '' s) := by
  have he : c.proj '' (closure (a.fundK K \ a.tail h) ∩ s) = c.proj '' s := by
    refine (image_mono inter_subset_right).antisymm ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,hk⟩ := (a.tiles_fundK K x).exists
    exact ⟨_,⟨subset_closure ⟨hk,hh (hinv x hx k)⟩,hinv x hx k⟩,c.period_proj k k.property _⟩
  rw [← he]
  exact ((a.compact_fundK K h).inter_right hs).image c.continuous_proj

lemma compact_low {h : ℝ} (hh : a.bottom ≤ h) :
    IsCompact (c.proj '' (a.tail h)ᶜ) :=
  c.compact_proj (a.open_tail hh).isClosed_compl .rfl
    fun _ hx k he ↦ hx ((a.smul_mem_tail k).mp he)

variable {M : Type*} [PseudoMetricSpace M]

lemma extend {f : R → M} (hf : ∀ x, NiceAt f x) (hK : IsPeriod K f)
    {h : ℝ} {o : M} (he : ∀ x ∈ a.tail h, f x = o) :
    ∃ F : c.X → M, (∀ y, NiceAt F y) ∧ F ∘ c.proj = f := by
  classical
  let F := fun y ↦ if hy : y ∈ range c.proj then f hy.choose else o
  have hF : F ∘ c.proj = f := by
    funext x
    rw [Function.comp_apply, show F _ = _ from _root_.dite_eq_left (mem_range_self x)]
    obtain ⟨g,hg,e⟩ := c.proj_eq.mp (mem_range_self (f:=c.proj) x).choose_spec.symm
    exact (congrArg f e.symm).trans (hK g hg x)
  refine ⟨F,fun y ↦ ?_,hF⟩
  by_cases hy : y ∈ range c.proj
  · obtain ⟨x,rfl⟩ := hy
    rw [← (c.ét_proj x).niceAt_comp_iff,hF]
    exact hf _
  · refine (niceAt_const (y:=o)).congr ?_
    have hmem := (c.compact_low (le_max_left _ h)).isClosed.isOpen_compl.mem_nhds (x:=y)
      (fun h ↦ hy (image_subset_range _ _ h))
    filter_upwards [hmem] with z hz
    by_cases hz' : z ∈ range c.proj
    · obtain ⟨x,rfl⟩ := hz'
      exact ((congrFun hF x).trans (he x (a.antitone_tail (le_max_right _ _)
        (by_contra fun h ↦ hz ⟨x,h,rfl⟩)))).symm
    · simp only [F,_root_.dite_eq_right hz']

variable [SecondCountableTopology R]

lemma map_mass (d : Charge M) (F : c.X → M) :
    Measure.map c.proj ((d.mass (F ∘ c.proj)).restrict (a.fundK K)) =
      (d.mass F).restrict (range c.proj) := by
  rw [← c.image_fundK]
  exact d.map_restrict (fun x _ ↦ c.ét_proj x) c.inj_fundK F (a.measurable_fundK K)

lemma mass_fundK (d : Charge M) (F : c.X → M) [NullSingletonClass (d.mass F)] :
    d.mass (F ∘ c.proj) (a.fundK K) = d.mass F univ := by
  rw [← d.ét (fun x _ ↦ c.ét_proj x) c.inj_fundK F (a.measurable_fundK K), c.image_fundK]
  rw [← measure_add_measure_compl c.open_proj.isOpen_range.measurableSet, c.finite_ends.measure_zero, add_zero]

/-- Push a periodic measure to the filling. -/
def down (μ : Measure R) : Measure c.X :=
  open scoped Classical in
  if h : AEMeasurable c.proj (μ.restrict (a.fundK K)) then
    Measure.mapₗ (h.mk c.proj) (μ.restrict (a.fundK K)) else 0

omit [K.FiniteIndex] [T2Space R] [Countable Γ] [SecondCountableTopology R] in
/-- With the Borel structure upstairs, the continuous projection is measurable,
so descent is pushforward of the restriction to the fundamental domain. -/
lemma down_eq (μ : Measure R) :
    c.down μ = Measure.map c.proj (μ.restrict (a.fundK K)) := by
  have h : AEMeasurable c.proj (μ.restrict (a.fundK K)) :=
    c.continuous_proj.measurable.aemeasurable
  rw [down, dite_eq_left h, Measure.mapₗ_mk_apply_of_aemeasurable h]

variable {μ : Measure R}

omit [K.FiniteIndex] [T2Space R] [Countable Γ] [SecondCountableTopology R] in
lemma down_range (μ : Measure R) : c.down μ (range c.proj) = μ (a.fundK K) := by
  rw [c.down_eq,Measure.map_apply c.continuous_proj.measurable
    c.open_proj.isOpen_range.measurableSet,preimage_range,Measure.restrict_apply MeasurableSet.univ,
    univ_inter]

lemma down_image (hμ : IsPeriodM K μ) {s : Set R} (hs : Slice K s) (hsm : MeasurableSet s) :
    c.down μ (c.proj '' s) = μ s := by
  rw [c.down_eq,Measure.map_apply c.continuous_proj.measurable
    (ÉtOn.measurable_image (fun x _ ↦ c.ét_proj x) hsm), c.preimage_image,
    Measure.restrict_apply' (a.measurable_fundK K), inter_comm]
  exact (a.tiles_fundK K).measure_inter_saturate hs (a.measurable_fundK K) hsm (hμ.preserving a)

end Filling

variable [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [T2Space R] [ConnectedSpace R] [Countable Γ]
  (a : Arena R Γ) [K.FiniteIndex]
  {μ : Measure R} {ι : Type*} {l : Filter ι} {ν : ι → Measure R}

/-- Lower-semicontinuity at fixed level. -/
lemma total_lsc (hμ : IsPeriodM K μ) (hν : ∀ᶠ i in l, IsPeriodM K (ν i))
    (h : ∀ u, IsOpen u → μ u ≤ liminf (fun i ↦ ν i u) l) :
    a.total μ ≤ liminf (fun i ↦ a.total (ν i)) l := by
  obtain ⟨c⟩ := a.exists_filling K
  have aux : c.down μ (range c.proj) ≤ liminf (fun i ↦ c.down (ν i) (range c.proj)) l := by
    apply measure_lsc_local c.open_proj.isOpen_range
    rintro _ ⟨x,rfl⟩
    obtain ⟨s,hx,hs⟩ := a.exists_slice x
    refine ⟨_,(c.open_proj _ isOpen_interior).mem_nhds
      (mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hx)), ?_⟩
    intro k w _ hw hkw _ hws
    let t := interior s ∩ c.proj ⁻¹' w
    have ht : IsOpen t := isOpen_interior.inter (hw.preimage c.continuous_proj)
    have ht' : Slice K t := (hs.subgroup K).mono (inter_subset_left.trans interior_subset)
    have e : c.proj '' t = w := (image_inter_preimage ..).trans (inter_eq_right.mpr hws)
    apply (measure_mono hkw).trans
    rw [← e, c.down_image hμ ht' ht.measurableSet]
    exact (h t ht).trans_eq (liminf_congr (hν.mono fun i hi ↦
      (c.down_image hi ht' ht.measurableSet).symm))
  rw [c.down_range, ← a.total_mul_index hμ] at aux
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ le_liminf_of_le (h:=?_ )
  filter_upwards [eventually_lt_of_lt_liminf
    ((ENNReal.mul_lt_mul_left (index_ne_zero K) (by simp) hy).trans_le aux), hν] with i hi hi'
  rw [c.down_range, ← a.total_mul_index hi'] at hi
  exact le_of_not_gt fun he ↦ hi.not_ge (mul_le_mul_left he.le _)

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
