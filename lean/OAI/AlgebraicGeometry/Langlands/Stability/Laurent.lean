module

public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI
public import OAI.AlgebraicGeometry.Langlands.Stability.Weight
public import OAI.AlgebraicGeometry.Langlands.Stability.Fits
public import OAI.AlgebraicGeometry.Langlands.Stability.Same

/-! Value charts: consequences of independence and density. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Filter Topology

variable (K : Type) {F L : Type} [NormedField K] [NormedField F] [NormedField L]
  {ι : Type} [Fintype ι] (x : ι → F)

def zmon (e : ι → ℤ) : F := ∏ i, x i ^ e i

lemma zmon_zero : zmon x 0 = 1 := by simp [zmon]

lemma zmon_neg (e) : zmon x (-e) = (zmon x e)⁻¹ := by simp [zmon]

lemma zmon_add (hx : ∀ i, x i ≠ 0) (e f) :
    zmon x (e + f) = zmon x e * zmon x f := by
  unfold zmon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (hx i) _ _

lemma zmon_ne (hx : ∀ i, x i ≠ 0) (e) : zmon x e ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (hx i)

lemma wt_zmon (hx : ∀ i, x i ≠ 0) (e) :
    wt K (zmon x e) = ∑ i, e i • wt K (x i) := by
  unfold zmon
  rw [wt_prod K (fun i _ ↦ zpow_ne_zero _ (hx i))]
  simp only [wt_zpow]

lemma norm_zmon (e) : ‖zmon x e‖ = ∏ i, ‖x i‖ ^ e i := by
  simp [zmon, norm_prod, norm_zpow]

lemma independent_iff (hx : ∀ i, x i ≠ 0) :
    Independent K x ↔ LinearIndependent ℤ (fun i ↦ wt K (x i)) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h e he
    obtain ⟨c, hc⟩ := (wt_eq_zero K _).mp ((wt_zmon K x hx e).trans he)
    rw [norm_zmon] at hc
    exact fun i ↦ congrFun (h.2 c e hc) i
  · intro h
    refine ⟨hx, fun c e he ↦ funext (h e ?_)⟩
    rw [← wt_zmon K x hx, wt_eq_zero]
    exact ⟨c, (norm_zmon x e).trans he⟩

variable {K x}

lemma Independent.inj (h : Independent K x) :
    Function.Injective (fun e ↦ wt K (zmon x e)) := by
  intro e f he
  apply sub_eq_zero.mp
  have he' : wt K (zmon x (e - f)) = 0 := by
    rw [sub_eq_add_neg, zmon_add x h.1, zmon_neg, ← div_eq_mul_inv,
      wt_div K (zmon_ne x h.1 _) (zmon_ne x h.1 _)]
    exact sub_eq_zero.mpr he
  obtain ⟨c, hc⟩ := (wt_eq_zero K _).mp he'
  exact h.2 c _ (by rwa [norm_zmon] at hc)

variable (K x) [NormedAlgebra K F]

def laurent : Subalgebra K F := Algebra.adjoin K (Set.range x ∪ Set.range fun i => (x i)⁻¹)

omit [Fintype ι] in
lemma x_mem_laurent (i) : x i ∈ laurent K x :=
  Algebra.subset_adjoin (.inl ⟨_, rfl⟩)

lemma zmon_mem_laurent (e) : zmon x e ∈ laurent K x := by
  refine prod_mem fun i _ ↦ ?_
  cases e i with
  | ofNat n => simpa using pow_mem (x_mem_laurent K x i) n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem (show (x i)⁻¹ ∈ laurent K x from Algebra.subset_adjoin (.inr ⟨_, rfl⟩)) _

variable {K x}

lemma laurent_expansion (hx : ∀ i, x i ≠ 0) {y : F} (hy : y ∈ laurent K x) :
    ∃ (s : Finset (ι → ℤ)) (a : (ι → ℤ) → K), ∑ i ∈ s, a i • zmon x i = y := by
  classical
  suffices (laurent K x).toSubmodule ≤ Submodule.span K (Set.range (zmon x)) by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (this hy)
    exact ⟨c.support, c, hc⟩
  rw [laurent, Algebra.adjoin_eq_span]
  apply Submodule.span_mono
  let e (i j : ι) : ℤ := if j = i then 1 else 0
  have he (i) : zmon x (e i) = x i := by simp [zmon, e, apply_ite]
  intro z hz
  change z ∈ Submonoid.closure _ at hz
  induction hz using Submonoid.closure_induction with
  | mem z hz =>
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨_, he i⟩
    · exact ⟨-e i, by rw [zmon_neg, he]⟩
  | one => exact ⟨_, zmon_zero x⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨e, rfl⟩ := h
    obtain ⟨f, rfl⟩ := h'
    exact ⟨_, zmon_add x hx e f⟩

lemma ValueChart.dense (h : ValueChart K x) : Dense (adjoin K (Set.range x) : Set F) := by
  apply h.2.mono
  let E := adjoin K (Set.range x)
  change Algebra.adjoin K _ ≤ E.toSubalgebra
  refine Algebra.adjoin_le ?_
  rintro _ (a | ⟨i, rfl⟩)
  · exact subset_adjoin K _ a
  · exact E.inv_mem (subset_adjoin K _ ⟨i, rfl⟩)

variable [IsUltrametricDist F]

lemma Independent.lead (h : Independent K x) {y} (hy : y ∈ laurent K x) (hne : y ≠ 0) :
    ∃ (c : K) (e : ι → ℤ), ‖y - c • zmon x e‖ < ‖y‖ := by
  obtain ⟨s, a, rfl⟩ := laurent_expansion h.1 hy
  obtain ⟨i, hi, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨k, _, _, e⟩ := wt_lead h.inj a hi (norm_pos_iff.mpr hp)
  exact ⟨a k, k, by rwa [nclose e, norm_sub_rev]⟩

lemma ValueChart.of_dense (h : Independent K x) (hd : Dense (adjoin K (Set.range x) : Set F)) :
    ValueChart K x := by
  refine ⟨h, dense_subalgebra (S := laurent K x) hd (Set.range_subset_iff.mpr
    (x_mem_laurent K x)) ?_⟩
  intro y hy hn
  obtain ⟨c, e, he⟩ := h.lead hy hn
  refine ⟨_, ?_, he⟩
  rw [Algebra.smul_def, mul_inv, ← map_inv₀, ← Algebra.smul_def, ← zmon_neg]
  exact Subalgebra.smul_mem _ (zmon_mem_laurent _ _ _) _

lemma ValueChart.lead (h : ValueChart K x) {y : F} (hy : y ≠ 0) :
    ∃ (c : K) (e : ι → ℤ), ‖y - c • zmon x e‖ < ‖y‖ := by
  obtain ⟨z, hz, he⟩ := Metric.mem_closure_iff.mp (h.2 y) _ (norm_pos_iff.mpr hy)
  rw [dist_eq_norm] at he
  have hn := nclose he
  obtain ⟨c, e, he'⟩ := h.1.lead hz (norm_ne_zero_iff.mp (by simpa [hn]))
  exact ⟨c, e, ntri' he (by rwa [← hn])⟩

lemma ValueChart.weight (h : ValueChart K x) (y : F) :
    ∃ e, wt K y = wt K (zmon x e) := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy, zmon_zero, wt]⟩
  obtain ⟨c, e, he⟩ := h.lead hy
  exact ⟨e, (wt_eq K hy (zmon_ne x h.1.1 _)).mpr ⟨c, by rw [← norm_smul, nclose he]⟩⟩

lemma ValueChart.sameRes (h : ValueChart K x) : SameRes K F := by
  intro y hy
  rcases hy.lt_or_eq with hy|hy
  · exact ⟨0, by simpa⟩
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by simp [hy])
  obtain ⟨c, e, he⟩ := h.lead hn
  have hz : e = 0 := by
    apply h.1.inj
    have hw : wt K y = wt K (zmon x e) :=
      (wt_eq K hn (zmon_ne x h.1.1 _)).mpr ⟨c, by rw [← norm_smul, nclose he]⟩
    simpa [← hw, zmon_zero] using wt_congr K (y := (1 : F)) (hy.trans (norm_one).symm)
  exact ⟨c, by simpa [hz, zmon_zero, hy, Algebra.smul_def] using he⟩

variable [NormedAlgebra K L] [NormedAlgebra F L] [IsScalarTower K F L] [IsUltrametricDist L]

lemma ValueChart.approx {A : IntermediateField K L} (h : ValueChart K x) (ha : Hits A) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ y : F, Fits A r (algebraMap F L y) := by
  have hx : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ i, Fits A r (algebraMap F L (x i)) :=
    eventually_all.mpr fun i ↦ ha.fits _
  filter_upwards [eventually_tol, hx] with r hr hi
  apply Fits.of_dense hr h.2
  intro y hy
  obtain ⟨s, a, rfl⟩ := laurent_expansion h.1.1 hy
  rw [map_sum]
  apply Fits.sum hr.1.le
  · intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    apply Fits.smul hr
    unfold zmon
    rw [map_prod]
    apply Fits.prod hr
    intro j _
    rw [map_zpow₀]
    exact (hi j).zpow hr _
  · intro i hm
    rw [← map_sum, norm_algebraMap', norm_algebraMap']
    exact wt_sum_bound h.1.inj a hm

omit [IsUltrametricDist L] in
lemma SameRes.lead {x y : L} (h : SameRes K L)
    (hx : x ≠ 0) (hy : y ≠ 0) (he : wt K x = wt K y) :
    ∃ c : K, ‖x - c • y‖ < ‖x‖ := by
  obtain ⟨c, hc⟩ := (wt_eq K hx hy).mp he
  rw [← norm_smul] at hc
  obtain ⟨d, hd⟩ := h.matching hx hc
  exact ⟨d * c, by rwa [mul_smul]⟩

lemma ValueChart.up [FiniteDimensional F L] (h : ValueChart K x)
    (hc : Cartesian F L) (hr : SameRes K L)
    {y : ι → L} (hy : Independent K y)
    (hs : ∀ z : L, ∃ e, wt K z = wt K (zmon y e)) :
    ValueChart K y := by
  let A := adjoin K (Set.range y)
  have ha : Hits A := by
    intro z hz
    obtain ⟨e, he⟩ := hs z
    obtain ⟨c, hlt⟩ := hr.lead hz (zmon_ne y hy.1 _) he
    refine ⟨_, ?_, hlt⟩
    apply A.toSubalgebra.smul_mem
    exact A.prod_mem fun i _ ↦ zpow_mem (subset_adjoin K (Set.range y) ⟨i, rfl⟩) _
  exact ValueChart.of_dense hy (ha.dense hc (h.approx ha))

end OAI.AlgebraicGeometry.Langlands.Stability
