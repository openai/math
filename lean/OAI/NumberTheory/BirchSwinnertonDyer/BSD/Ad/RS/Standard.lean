module
public import OAI.NumberTheory.BirchSwinnertonDyer.Lip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Config
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Uniform geometry of compact pieces -/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open scoped NNReal

variable {X : Type} [MetricSpace X] [Surface X]

/-- Uniform chart bounds. `K` should be positive, in practice ≥1. -/
structure Standard (c : Chart X) (r : ℝ) (K : ℝ≥0) : Prop where
  domain : closedBall 0 r ⊆ c.source
  lip : LipschitzOnWith K c (closedBall 0 r)
  lip' : LipschitzOnWith K c.symm (c '' closedBall 0 r)
  inner {t} : t ≤ r → ∀ {x}, (K : ℝ) * dist x (c 0) ≤ t → x ∈ c '' closedBall 0 t

namespace Standard
variable {c : Chart X} {r t : ℝ} {K : ℝ≥0}

lemma mono {R : ℝ} {L : ℝ≥0} (h : Standard c R K) (hr : r ≤ R) (hK : K ≤ L) :
    Standard c r L where
  domain := (closedBall_subset_closedBall hr).trans h.domain
  lip := (h.lip.mono (closedBall_subset_closedBall hr)).weaken hK
  lip' := (h.lip'.mono (image_mono (closedBall_subset_closedBall hr))).weaken hK
  inner ht _ hx := h.inner (ht.trans hr) ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hK) dist_nonneg).trans hx)

lemma inner_closed (h : Standard c r K) (hK : 0 < K) (ht : t ≤ r) :
    closedBall (c 0) (t / K) ⊆ c '' closedBall 0 t :=
  fun _ hx ↦ h.inner ht ((le_div_iff₀' (NNReal.coe_pos.mpr hK)).mp hx)


lemma inner_ball (h : Standard c r K) (hK : 0 < K) (ht : t ≤ r) :
    ball (c 0) (t / K) ⊆ c '' ball 0 t := by
  intro x hx
  obtain ⟨s,hs,hst⟩ := exists_between ((lt_div_iff₀' (NNReal.coe_pos.mpr hK)).mp hx)
  exact image_mono (closedBall_subset_ball hst) (h.inner (hst.le.trans ht) hs.le)

lemma outer (h : Standard c r K) (ht : t ≤ r) :
    c '' closedBall 0 t ⊆ closedBall (c 0) (K * t) := by
  rintro _ ⟨z,hz,rfl⟩
  have h0 := (dist_nonneg.trans (mem_closedBall.mp hz)).trans ht
  exact (h.lip.dist_le_mul _ (closedBall_subset_closedBall ht hz) 0 (mem_closedBall_self h0)).trans
    (mul_le_mul_of_nonneg_left hz K.coe_nonneg)

lemma of_inner_all {c : Chart X} {r : ℝ} {K : ℝ≥0}
    (hd : closedBall 0 r ⊆ c.source)
    (hl : LipschitzOnWith K c (closedBall 0 r))
    (hl' : LipschitzOnWith K c.symm (c '' closedBall 0 r))
    (hi : ∀ x, K * dist x (c 0) ≤ r → x ∈ c '' closedBall 0 r) :
    Standard c r K where
  domain := hd
  lip := hl
  lip' := hl'
  inner {t} ht x hx := by
    obtain ⟨z,hz,rfl⟩ := hi x (hx.trans ht)
    have h0 := mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hz)) (x:= (0 : ℂ))
    have h := hl'.dist_le_mul _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ h0)
    rw [c.left_inv (hd hz),c.left_inv (hd h0)] at h
    exact ⟨z,h.trans hx,rfl⟩

end Standard

namespace Patch

def shift (c : Chart X) (z : ℂ) : Chart X := (Patch.affine z 1 one_ne_zero).trans c

variable (c : Chart X)

@[simp] lemma shift_apply (z w : ℂ) : c.shift z w = c (z + w) := by simp [shift]
@[simp] lemma shift_symm_apply (z : ℂ) (x : X) : (c.shift z).symm x = c.symm x - z := by simp [shift]
@[simp] lemma shift_source (z : ℂ) : (c.shift z).source = (z + ·) ⁻¹' c.source := by ext; simp [shift]
@[simp] lemma shift_target (z : ℂ) : (c.shift z).target = c.target := by simp [shift]

variable [GoodMetric X]

lemma uniform_shift {s : Set ℂ} (hs : IsCompact s) {r : ℝ} (hr : 0 < r)
    (hc : cthickening r s ⊆ c.source) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ z ∈ s, Standard (c.shift z) r K := by
  let t := cthickening r s
  have ht : IsCompact t := hs.cthickening
  have hst : s ⊆ interior t := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (closedBall_mem_nhds _ hr) (closedBall_subset_cthickening hz _))
  have hs' := hs.image_of_continuousOn (c.continuousOn.mono (hst.trans (interior_subset.trans hc)))
  obtain ⟨δ,hδ,h⟩ := hs'.exists_cthickening_subset_open
    (c.isOpen_image isOpen_interior (interior_subset.trans hc)) (image_mono hst)
  obtain ⟨K₁,h₁⟩ := (c.hol.mono hc).lipschitz ht

  obtain ⟨K₂,h₂⟩ := (c.symm.hol.mono (show c '' t ⊆ c.symm.source from
    image_subset_iff.mpr fun _ hw ↦ c.map_source (hc hw))).lipschitz
      (ht.image_of_continuousOn (c.continuousOn.mono hc))
  let K := max (max K₁ K₂) (max 1 (r/δ).toNNReal)
  have hK : 1 ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKr : r / δ ≤ K := by
    have : (r/δ).toNNReal ≤ K := (le_max_right ..).trans (le_max_right ..)
    exact Real.toNNReal_le_iff_le_coe.mp this
  replace h₁ := h₁.weaken (show K₁ ≤ K from (le_max_left ..).trans (le_max_left ..))
  replace h₂ := h₂.weaken (show K₂ ≤ K from (le_max_right ..).trans (le_max_left ..))
  refine ⟨K,hK,?_⟩
  intro z hz
  have hz' : z ∈ t := interior_subset (hst hz)
  have hm : MapsTo (z + ·) (closedBall 0 r) t := by
    intro w hw
    exact closedBall_subset_cthickening hz r (by simpa using hw)
  constructor
  · rw [shift_source]
    exact fun _ hw ↦ hc (hm hw)
  · apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    simpa using h₁.dist_le_mul _ (hm hv) _ (hm hw)
  · apply LipschitzOnWith.of_dist_le_mul
    have hs' : c.shift z '' closedBall 0 r ⊆ c '' t := image_subset_iff.mpr fun w hw ↦
      ⟨_,hm hw, (c.shift_apply z w).symm⟩
    intro x hx y hy
    simpa using h₂.dist_le_mul _ (hs' hx) _ (hs' hy)

  · intro r' hr' x hx
    simp only [shift_apply,add_zero] at hx
    have hx' : x ∈ closedBall (c z) δ := by
      have hp : (0:ℝ) < K := NNReal.coe_pos.mpr (zero_lt_one.trans_le hK)
      exact le_of_mul_le_mul_left ((hx.trans hr').trans ((div_le_iff₀ hδ).mp hKr)) hp
    obtain ⟨w,hw,rfl⟩ := h (closedBall_subset_cthickening (mem_image_of_mem _ hz) δ hx')
    replace hw := interior_subset hw
    have hd := (h₂.dist_le_mul _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ hz')).trans hx
    rw [c.left_inv (hc hw), c.left_inv (hc hz')] at hd
    exact ⟨w-z, by simpa [dist_eq_norm_sub] using hd, by simp⟩


end Patch

variable [GoodMetric X]

lemma locally_standard (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, ∃ c : Chart X, c 0 = y ∧ Standard c r K := by
  obtain ⟨c,hc,rfl,_⟩ := exists_chart_ball x (r+1) univ_mem
  obtain ⟨K,_,h⟩ := c.uniform_shift (isCompact_closedBall 0 1) hr
    (by rwa [cthickening_closedBall hr.le zero_le_one])
  refine ⟨K,?_⟩
  filter_upwards [c.image_mem_nhds (hc (by simp; linarith)) (closedBall_mem_nhds _ zero_lt_one)]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨c.shift z,by simp,h z hz⟩

lemma compact_standard {s : Set X} (hs : IsCompact s) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ x ∈ s, ∃ c : Chart X, c 0 = x ∧ Standard c r K := by
  choose K h using fun x : X ↦ locally_standard x hr
  obtain ⟨t,_,ht⟩ := hs.elim_nhds_subcover
    (fun x ↦ {y | ∃ c : Chart X, c 0 = y ∧ Standard c r (K x)}) (fun x _ ↦ h x)
  refine ⟨max 1 (t.sup K), le_max_left .., fun x hx ↦ ?_⟩
  obtain ⟨y,hy,c,hc,h⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨c,hc,h.mono le_rfl ((Finset.le_sup hy).trans (le_max_right ..))⟩
open MeasureTheory

private lemma plane_pack {ι : Type} {A : Finset ι} {p : ι → ℂ} {r d : ℝ}
    (hd : 0 < d) (hr : d ≤ r)
    (hs : (A : Set ι).Pairwise fun i j ↦ d ≤ dist (p i) (p j))
    (hb : ∀ i ∈ A, ∀ j ∈ A, dist (p i) (p j) ≤ r) :
    A.card * d^2 ≤ 9 * r^2 := by
  rcases A.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]; positivity
  let b := volume.real (ball (0:ℂ) 1)
  have hp : 0 < b := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have vol {t : ℝ} (ht : 0 < t) (x : ℂ) : volume.real (ball x t) = t ^ 2 * b := by
    rw [measureReal_def,volume.addHaar_ball x ht.le,Complex.finrank_real_complex,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  have dis : (A : Set ι).PairwiseDisjoint (fun j ↦ ball (p j) (d/2)) :=
    fun _ h₁ _ h₂ h ↦ ball_disjoint_ball (by linarith [hs h₁ h₂ h])
  have sub : ⋃ j ∈ A, ball (p j) (d/2) ⊆ ball (p i) (3*r/2) := by
    refine iUnion₂_subset fun j hj x hx ↦ ?_
    exact (dist_triangle x (p j) (p i)).trans_lt
      (by linarith [mem_ball.mp hx,hb j hj i hi])
  have h := measureReal_mono (μ:=volume) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne), vol (by linarith)] at h
  simp_rw [vol (half_pos hd)] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_le_mul_iff_of_pos_right hp] at h
  linarith

omit [GoodMetric X] in
private lemma Standard.pack {ι : Type} {A : Finset ι} {p : ι → X} {R : ℝ}
    {c : Chart X} {K : ℝ≥0} (h : Standard c R K) (hK : 1 ≤ K)
    (hp : ∀ i ∈ A, p i ∈ c '' closedBall 0 R)
    {r d : ℝ} (hd : 0 < d) (hr : d ≤ r)
    (hs : (A : Set ι).Pairwise fun i j ↦ d ≤ dist (p i) (p j))
    (hb : ∀ i ∈ A, ∀ j ∈ A, dist (p i) (p j) ≤ r) :
    A.card * d^2 ≤ (9 * (K:ℝ)^4) * r^2 := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have kp : (0:ℝ) < K := zero_lt_one.trans_le hK'
  have hr' : d / K ≤ K * r :=
    ((div_le_self hd.le hK').trans hr).trans (le_mul_of_one_le_left (hd.le.trans hr) hK')
  have hs' : (A : Set ι).Pairwise fun i j ↦ d / K ≤ dist (c.symm (p i)) (c.symm (p j)) := by
    intro i hi j hj hij
    obtain ⟨z,hz,hiz⟩ := hp i hi
    obtain ⟨w,hw,hjw⟩ := hp j hj

    have he := hs hi hj hij
    simp only at he
    rw [← hiz,← hjw] at he ⊢
    rw [div_le_iff₀' kp,c.left_inv (h.domain hz), c.left_inv (h.domain hw)]
    exact he.trans (h.lip.dist_le_mul z hz w hw)
  have h0 := plane_pack (p:=c.symm ∘ p) (div_pos hd kp) hr' hs' (fun i hi j hj ↦
    (h.lip'.dist_le_mul _ (hp i hi) _ (hp j hj)).trans
      (mul_le_mul_of_nonneg_left (hb i hi j hj) kp.le))
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos kp)] at h0
  exact h0.trans_eq (by ring)

lemma compact_pack_diam {s : Set X} (hs : IsCompact s) :
    ∃ C > (0 : ℝ), ∀ {r d : ℝ}, 0 < d → d ≤ r →
      ∀ {ι : Type} (A : Finset ι) (p : ι → X), (∀ i ∈ A, p i ∈ s) →
      ((A : Set ι).Pairwise fun i j ↦ d ≤ dist (p i) (p j)) →
      (∀ i ∈ A, ∀ j ∈ A, dist (p i) (p j) ≤ r) →
      A.card * d^2 ≤ C * r^2 := by
  classical
  obtain ⟨K,hK,h⟩ := compact_standard hs zero_lt_one
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover
    (fun c : {c : Chart X // Standard c 1 K} ↦ c.val '' ball 0 1)
    (fun c ↦ c.val.isOpen_image isOpen_ball (ball_subset_closedBall.trans c.prop.domain))
    (by intro x hx
        obtain ⟨c,rfl,hc⟩ := h x hx
        exact mem_iUnion.mpr ⟨⟨c,hc⟩,mem_image_of_mem _ (mem_ball_self zero_lt_one)⟩)
  refine ⟨t.card * (9 * (K:ℝ)^4)+1, by positivity, ?_⟩
  intro r d hd hr ι A p hp hsep hb
  let f (c : {c : Chart X // Standard c 1 K}) := A.filter fun i ↦ p i ∈ c.val '' ball 0 1
  have hA : A ⊆ t.biUnion f := by
    intro i hi
    obtain ⟨c,hc,hic⟩ := mem_iUnion₂.mp (ht (hp i hi))
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hi,hic⟩⟩
  calc A.card * d^2
    _ ≤ (∑ c ∈ t, ((f c).card : ℝ)) * d^2 := by
      gcongr; exact_mod_cast (Finset.card_le_card hA).trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ t, (9 * (K:ℝ)^4) * r^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro c _
      have ha : f c ⊆ A := Finset.filter_subset ..
      exact c.prop.pack hK
        (fun _ hi ↦ image_mono ball_subset_closedBall (Finset.mem_filter.mp hi).2)
        hd hr (fun _ hi _ hj ↦ hsep (ha hi) (ha hj)) (fun _ hi _ hj ↦ hb _ (ha hi) _ (ha hj))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
      gcongr; linarith


lemma compact_pack {s : Set X} (hs : IsCompact s) :
    ∃ C > (0 : ℝ), ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      ∀ {ι : Type} (A : Finset ι) (p : ι → X), (∀ i ∈ A, p i ∈ s) →
      ((A : Set ι).Pairwise fun i j ↦ d ≤ dist (p i) (p j)) →
      A.card * d^2 ≤ C := by
  obtain ⟨C,hC,h⟩ := compact_pack_diam hs
  obtain ⟨R,hR⟩ := Metric.isBounded_iff.mp hs.isBounded
  refine ⟨C * (max R 1)^2, by positivity, fun hd hd' _ A p hp hsep ↦
    h hd (hd'.trans (le_max_right ..)) A p hp hsep ?_⟩
  exact fun _ hi _ hj ↦ (hR (hp _ hi) (hp _ hj)).trans (le_max_left ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
