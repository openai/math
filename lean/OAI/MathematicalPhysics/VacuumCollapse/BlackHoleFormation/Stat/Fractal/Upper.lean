module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Blocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Mass distribution principles; spectrum upper bound

We use dual forms: frequent heavy balls give a Hausdorff upper bound, eventual
heavy balls also a packing upper bound. Frequent light balls give a packing
lower bound, eventual light balls also a Hausdorff lower bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open scoped StableAttractors.Price
open Law

@[expose] public section

inductive Kind
  | h
  | p

def dim (k : Kind) {X : Type} [MetricSpace X] (s : Set X) : ℝ≥0∞ :=
  match k with
  | .h => dimH s
  | .p => dimP s

def often (k : Kind) {ι : Type} (l : Filter ι) (p : ι → Prop) : Prop :=
  match k with
  | .h => ∃ᶠ i in l, p i
  | .p => ∀ᶠ i in l, p i

def Kind.dual : Kind → Kind
  | .h => .p
  | .p => .h

abbrev cost (d r : ℝ) := ENNReal.ofReal r ^ d

/-- The existential quantifier for Hausdorff, universal for packing. -/
def test (k : Kind) (V : Set ℝ) (p : ℝ → Prop) : Prop :=
  match k with
  | .h => ∃ x ∈ V, p x
  | .p => ∀ x ∈ V, p x

end

section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {k : Kind} {d e r : ℝ} {s : Set X}

public theorem often.filter_mono {ι : Type} {l : Filter ι} {p q : ι → Prop}
    (hp : often k l p) (h : ∀ᶠ i in l, p i → q i) : often k l q := by
  cases k
  · exact (hp.and_eventually h).mono (fun _ hi => hi.2 hi.1)
  · exact hp.mp h

/-! ## Countable stability and Lipschitz images -/

theorem pack_finite_mono (h : PackFinite d s) (de : d ≤ e) : PackFinite e s := by
  obtain ⟨δ, δ0, M, hM, h⟩ := h
  refine ⟨min δ 1, lt_min δ0 one_pos, M, hM, fun i _ x r hx hr hd =>
    (ENNReal.tsum_le_tsum ?_).trans (h i x r hx
      (fun a => ⟨(hr a).1, le_of_le_min_left (hr a).2⟩) hd)⟩
  exact fun a => ENNReal.rpow_le_rpow_of_exponent_ge
    (by simpa using le_of_le_min_right (hr a).2) de

theorem pack_upper (hd : 0 ≤ d) (h : PackCover d s) : dimP s ≤ ENNReal.ofReal d :=
  iInf₂_le d ⟨hd, h⟩

theorem cover (h : dimP s < ENNReal.ofReal d) : PackCover d s := by
  obtain ⟨e, h⟩ := iInf_lt_iff.mp h
  obtain ⟨⟨he, t, ht, hst, hf⟩, h⟩ := iInf_lt_iff.mp h
  exact ⟨t, ht, hst, fun u hu => pack_finite_mono (hf u hu)
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg he).mp h).le⟩

public theorem dim_mono (k) {s t : Set X} (h : s ⊆ t) : dim k s ≤ dim k t := by
  cases k
  · exact dimH_mono h
  · refine le_iInf₂ fun d ⟨hd, v, hv, hv', hf⟩ => pack_upper hd ⟨v, hv, h.trans hv', hf⟩

public theorem dim_union_le {ι : Type} [Countable ι] {t : ι → Set X} (h : s ⊆ ⋃ i, t i)
    {D : ℝ≥0∞} (ht : ∀ i, dim k (t i) ≤ D) : dim k s ≤ D := by
  cases k
  · exact (dimH_mono h).trans ((dimH_iUnion _).le.trans (iSup_le ht))
  · by_contra! hf
    obtain ⟨d, hd, hD, hs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hf
    apply hs.not_ge
    choose u hu hs hf using fun i => cover ((ht i).trans_lt hD)
    exact pack_upper hd ⟨⋃ i, u i, countable_iUnion hu,
      h.trans (iUnion_subset fun i => (hs i).trans (sUnion_mono (subset_iUnion _ i))),
      fun v hv => by obtain ⟨i, hv⟩ := mem_iUnion.mp hv; exact hf i v hv⟩

theorem finite_image {C : ℝ≥0} {f : X → Y} {t : Set X}
    (hf : LipschitzOnWith C f s) (hd : 0 ≤ d) (ht : PackFinite d t) :
    PackFinite d (f '' (s ∩ t)) := by
  obtain ⟨δ, δ0, M, hM, h⟩ := ht
  let K : ℝ := 2 * C + 1
  have K0 : 0 < K := by unfold K; positivity
  refine ⟨δ * K, mul_pos δ0 K0, cost d K * M,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top) hM,
    fun ι _ y r hy hr hp => ?_⟩
  choose x hx heq using hy
  have hsep (i j : ι) (ij : i ≠ j) : r i ≤ C * dist (x i) (x j) := by
    apply le_trans _ (hf.dist_le_mul _ (hx i).1 _ (hx j).1)
    rw [heq, heq, dist_comm]
    exact le_of_not_gt fun h => disjoint_left.mp (hp ij)
      (mem_ball.mpr h) (mem_ball_self (hr j).1)
  have hp' : Pairwise (fun i j =>
      Disjoint (ball (x i) (r i / K)) (ball (x j) (r j / K))) := by
    intro i j hij
    apply ball_disjoint_ball
    rw [← add_div, div_le_iff₀ K0]
    exact (add_le_add (hsep i j hij) (hsep j i hij.symm)).trans (by
      rw [dist_comm (x j), ← two_mul, ← mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  apply le_trans _ (mul_le_mul_right (h ι x (fun i => r i / K)
    (fun i => (hx i).2)
    (fun i => ⟨div_pos (hr i).1 K0, (div_le_iff₀ K0).mpr (hr i).2⟩) hp') _)
  rw [← ENNReal.tsum_mul_left]
  exact le_of_eq <| tsum_congr fun i => by
    rw [cost, ← ENNReal.mul_rpow_of_nonneg _ _ hd, ← ENNReal.ofReal_mul K0.le,
      mul_div_cancel₀ _ K0.ne']

public theorem dim_image_le {C : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith C f s) :
    dim k (f '' s) ≤ dim k s := by
  cases k
  · exact hf.dimH_image_le
  · refine le_iInf₂ fun d ⟨hd, t, ht, hst, h⟩ => pack_upper hd ?_
    refine ⟨_, ht.image (fun v => f '' (s ∩ v)), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hxv⟩ := hst hx
      exact ⟨_, mem_image_of_mem _ hv, x, ⟨hx, hxv⟩, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact finite_image hf hd (h _ hv)

/-! ## Mass bounds

The frequent-scale directions (Hausdorff upper and packing lower)
use Vitali covering. For Hausdorff upper, disjoint heavy balls bound
the cost of a cover; for packing lower, a finite packing premeasure in
lower exponent would give covers by light balls with arbitrarily
small total measure.

For eventual-scale directions split by scale of onset; on a fixed
piece one compares measures directly. -/

/-- Placing balls with a property and small radii, Vitali selection gives both
a packing and a covering (at four times the radius). -/
theorem select [SecondCountableTopology X] {δ : ℝ}
    {p : X → ℝ → Prop} (h : ∀ x ∈ s, ∃ r ∈ Ioc 0 δ, p x r) :
    ∃ (ι : Type) (_ : Countable ι) (x : ι → X) (r : ι → ℝ),
      (∀ i, x i ∈ s) ∧ (∀ i, r i ∈ Ioc 0 δ) ∧ (∀ i, p (x i) (r i)) ∧
      Pairwise (fun i j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))) ∧
      s ⊆ ⋃ i, ball (x i) (4 * r i) := by
  choose! r hr hp using h
  obtain ⟨u, hu, hd, hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    s id r δ (fun x hx => (hr x hx).2) 4 (by norm_num)
  refine ⟨u, hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun _ hx => ⟨_, mem_ball_self (hr _ (hu hx)).1⟩), Subtype.val, fun x => r x,
    fun x => hu x.2, fun x => hr _ (hu x.2), fun x => hp _ (hu x.2),
    fun i j hij => hd i.2 j.2 (mt Subtype.ext hij), ?_⟩
  intro x hx
  obtain ⟨y, hy, h⟩ := hc x hx
  exact mem_iUnion.mpr ⟨⟨y, hy⟩, h (mem_ball_self (hr x hx).1)⟩

omit [MetricSpace X] in
theorem slices {p : X → ℝ → Prop} (h : ∀ x ∈ s, ∀ᶠ r in 𝓝[>] 0, p x r) :
    ∃ u : ℕ → Set X, s = (⋃ n, u n) ∧
      (∀ n, ∃ δ > 0, ∀ x ∈ u n, ∀ r ∈ Ioc 0 δ, p x r) := by
  obtain ⟨δ, -, hδ, h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  refine ⟨fun n => {x ∈ s | ∀ r ∈ Ioc 0 (δ n), p x r}, ?_,
    fun n => ⟨_, hδ n, fun _ hx => hx.2⟩⟩
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ _ hx => hx.1)
  obtain ⟨d, hd, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h x hx)
  obtain ⟨n, hn⟩ := (h0.eventually (ge_mem_nhds hd)).exists
  exact mem_iUnion.mpr ⟨n, hx, fun r hr => h ⟨hr.1, hr.2.trans hn⟩⟩

theorem diam4 (x : X) (r : ℝ) :
    ediam (ball x (4 * r)) ≤ ENNReal.ofReal (8 * r) :=
  ediam_le_of_forall_dist_le fun _ hx _ hy => (dist_triangle_right _ _ x).trans
    ((add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le).trans (by linarith))

theorem dim_le [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (hd : 0 ≤ d) {μ : Measure X} (hm : μ univ ≠ ∞)
    (h : ∀ x ∈ s, often k (𝓝[>] 0) fun r => cost d r ≤ μ (ball x r)) :
    dim k s ≤ ENNReal.ofReal d := by
  cases k with
  | p =>
    obtain ⟨u, hu, h⟩ := slices h
    refine pack_upper hd ⟨range u, countable_range _, hu.trans (sUnion_range _).symm |>.le, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨δ, hδ, h⟩ := h n
    refine ⟨δ, hδ, _, hm, fun ι _ x r hx hr hp => ?_⟩
    exact (ENNReal.tsum_le_tsum (fun i => h _ (hx i) _ (hr i))).trans
      ((measure_iUnion hp (fun _ => measurableSet_ball)).symm.le.trans
        (measure_mono (subset_univ _)))
  | h =>
    apply dimH_le_of_hausdorffMeasure_ne_top
    rw [Real.coe_toNNReal d hd]
    obtain ⟨δ, -, hδ, h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have ex n : ∀ x ∈ s, ∃ r ∈ Ioc 0 (δ n), cost d r ≤ μ (ball x r) :=
      fun x hx => ((h x hx).and_eventually (Ioc_mem_nhdsGT (hδ n))).exists.imp
        (fun _ hr => ⟨hr.2, hr.1⟩)
    choose ι hι x r hx hr hb hp hc using fun n => select (ex n)
    have shr : Tendsto (fun n => ENNReal.ofReal (8 * δ n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (h0.const_mul 8)
    suffices μH[d] s ≤ cost d 8 * μ univ from
      (this.trans_lt (lt_top_iff_ne_top.mpr <| ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top) hm)).ne
    apply le_trans (Measure.hausdorffMeasure_le_liminf_tsum d s _ shr _
      (Eventually.of_forall fun n i => (diam4 _ _).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hr n i).2 (by norm_num)))) (Eventually.of_forall hc))
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
    apply le_trans _ (mul_le_mul_right (measure_mono
      (subset_univ (⋃ i, ball (x n i) (r n i)))) _)
    rw [measure_iUnion (hp n) (fun _ => measurableSet_ball), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => le_trans
      (ENNReal.rpow_le_rpow (diam4 _ _) hd) ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hd]
    exact mul_le_mul_right (hb n i) _

theorem lower_H (hd : 0 ≤ d) {μ : OuterMeasure X} (hm : μ s ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ s, ∀ r ∈ Ioc 0 δ, μ (ball x r) ≤ cost d r) :
    ENNReal.ofReal d ≤ dimH s := by
  borelize X
  suffices OuterMeasure.restrict s μ ≤ μH[d].toOuterMeasure by
    have hle := this s
    rw [OuterMeasure.restrict_apply, inter_self] at hle
    apply le_dimH_of_hausdorffMeasure_ne_zero
    rw [Real.coe_toNNReal _ hd]
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hm) hle).ne'
  obtain ⟨η, hη, hηδ⟩ := exists_between (ENNReal.ofReal_pos.mpr hδ)
  change _ ≤ (Measure.mkMetric _).toOuterMeasure
  rw [Measure.mkMetric_toOuterMeasure]
  apply OuterMeasure.le_mkMetric _ _ η hη
  intro t ht
  rw [OuterMeasure.restrict_apply]
  rcases (t ∩ s).eq_empty_or_nonempty with hempty | ⟨x, hx, hxs⟩
  · simp [hempty]
  have htd := ht.trans_lt hηδ
  have hn := (htd.trans ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hn] at htd ⊢
  have tend : Tendsto (cost d) (𝓝[>] (ediam t).toReal) (𝓝 (cost d (ediam t).toReal)) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_ofReal nhdsWithin_le_nhds)
  apply ge_of_tendsto tend
  filter_upwards [Ioc_mem_nhdsGT ((ENNReal.ofReal_lt_ofReal_iff hδ).mp htd)] with r hr
  refine le_trans (measure_mono ?_) (h x hxs r ⟨ENNReal.toReal_nonneg.trans_lt hr.1, hr.2⟩)
  intro y hy
  exact mem_ball.mpr (((dist_edist y x).le.trans
    (ENNReal.toReal_mono hn (edist_le_ediam_of_mem hy.1 hx))).trans_lt hr.1)

theorem null_pack [SecondCountableTopology X] {t : Set X} (hst : s ⊆ t)
    (ht : PackFinite e t) (he : 0 ≤ e) (hed : e < d) {μ : OuterMeasure X}
    (h : ∀ x ∈ s, ∃ᶠ r in 𝓝[>] 0, μ (ball x r) ≤ cost d r) : μ s = 0 := by
  obtain ⟨δ, hδ, M, hM, ht⟩ := ht
  have hd := he.trans hed.le
  have tend : Tendsto (cost (d - e)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.zero_rpow_of_pos (sub_pos.mpr hed)]
    apply (ENNReal.continuous_rpow_const.tendsto _).comp
    simpa using ENNReal.tendsto_ofReal
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi _)))
  have tend := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul tend (Or.inr
    (ENNReal.rpow_ne_top_of_nonneg hd (ENNReal.ofReal_ne_top (r := 4))))) (Or.inr hM)
  rw [mul_zero, zero_mul] at tend
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto tend ?_)
  filter_upwards [Ioc_mem_nhdsGT hδ] with a ha
  have ex : ∀ x ∈ s, ∃ r ∈ Ioc 0 a, μ (ball x (4 * r)) ≤ cost d (4 * r) := by
    intro x hx
    obtain ⟨r, h, hr, hr'⟩ := ((h x hx).and_eventually (Ioc_mem_nhdsGT ha.1)).exists
    refine ⟨r / 4, ⟨by positivity, by linarith⟩, ?_⟩
    rwa [mul_div_cancel₀ _ (by norm_num)]
  obtain ⟨ι, _, x, r, hx, hr, hb, hp, hc⟩ := select ex
  apply le_trans ((measure_mono hc).trans (measure_iUnion_le _))
  apply le_trans _ (mul_le_mul_right (ht ι x r (fun i => hst (hx i))
    (fun i => ⟨(hr i).1, (hr i).2.trans ha.2⟩) hp) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => (hb i).trans ?_
  rw [cost, ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hd,
    mul_assoc]
  refine mul_le_mul_right ?_ _
  nth_rw 1 [← sub_add_cancel d e]
  rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hed.le) he]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hr i).2)
    (sub_nonneg.mpr hed.le)) _

theorem le_dim [SecondCountableTopology X] (hd : 0 ≤ d)
    {μ : OuterMeasure X} (hm : μ s ≠ 0)
    (h : ∀ x ∈ s, often k.dual (𝓝[>] 0) fun r => μ (ball x r) ≤ cost d r) :
    ENNReal.ofReal d ≤ dim k s := by
  cases k with
  | h =>
    obtain ⟨u, rfl, h'⟩ := slices h
    have : ∃ n, μ (u n) ≠ 0 := not_forall.mp (mt measure_iUnion_null hm)
    obtain ⟨n, hn⟩ := this
    obtain ⟨_, hδ, h⟩ := h' n
    exact (lower_H hd hn hδ h).trans (dimH_mono (subset_iUnion _ _))
  | p =>
    by_contra! hlt
    obtain ⟨e, he, hP, hD⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨u, hu, hs, hf⟩ := cover hP
    have := hu.to_subtype
    exact hm (measure_mono_null (show s ⊆ ⋃ t : u, s ∩ t.1 from fun x hx => by
      obtain ⟨t, ht, hxt⟩ := hs hx
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hx, hxt⟩)
      (measure_iUnion_null fun t => null_pack inter_subset_right (hf _ t.2) he
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg he).mp hD) (fun x hx => h x hx.1)))

/-! ## A passive coordinate

The dynamical estimates are one-dimensional. We also read the spectrum in a
product with a passive coordinate. Normalize its measure (point mass or half
length) so that costs multiply exactly, even with one exponent negative.
-/

@[expose] public def Layer (e : ℝ) (v : Set ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν v ≠ 0 ∧
    ∀ y ∈ v, ∀ᶠ r in 𝓝[>] 0, ν (ball y r) = cost e r

variable {u v : Set ℝ}

public theorem Layer.nonempty (h : Layer e v) : v.Nonempty := by
  obtain ⟨_, -, hv, -⟩ := h
  exact nonempty_iff_ne_empty.mpr fun he => hv (by rw [he, measure_empty])

public theorem layer_zero : Layer 0 {0} :=
  ⟨Measure.dirac 0, inferInstance, by simp, by
    rintro y rfl
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Measure.dirac_apply_of_mem (mem_ball_self hr), cost, ENNReal.rpow_zero]⟩

public theorem layer_one (x : ℝ) {a : ℝ} (ha : 0 < a) : Layer 1 (ball x a) := by
  let ν := (2 : ℝ≥0∞)⁻¹ • volume.restrict (ball x a)
  have heq {y r : ℝ} (h : ball y r ⊆ ball x a) : ν (ball y r) = ENNReal.ofReal r := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
      inter_eq_self_of_subset_left h, Real.volume_ball, ENNReal.ofReal_mul (by norm_num)]
    norm_num
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  refine ⟨ν, ?_, by rw [heq Subset.rfl]; positivity, fun y hy => ?_⟩
  · refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_ball]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  · obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr
    rw [heq ((ball_subset_ball hr.2).trans hb), cost, ENNReal.rpow_one]

theorem cost_sum (d e) (hr : 0 < r) : cost (e + d) r = cost d r * cost e r := by
  rw [add_comm]
  exact ENNReal.rpow_add _ _ (by positivity) ENNReal.ofReal_ne_top

theorem layer_upper (hv : Layer e v) (hd : 0 ≤ e + d)
    {μ : Measure ℝ} (hm : μ univ ≠ ∞)
    (h : ∀ x ∈ u, often k (𝓝[>] 0) fun r => cost d r ≤ μ (ball x r)) :
    dim k (u ×ˢ v) ≤ ENNReal.ofReal (e + d) := by
  obtain ⟨ν, _, _, hb⟩ := hv
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hm⟩
  apply dim_le hd (measure_ne_top (μ.prod ν) univ)
  rintro ⟨x, y⟩ hp
  refine (h x hp.1).filter_mono ?_
  filter_upwards [hb y hp.2, self_mem_nhdsWithin] with r hy hr hx
  rw [← ball_prod_same, Measure.prod_prod, cost_sum _ _ hr, hy]
  exact mul_le_mul_left hx _

/-- Lower bound from a coding of a subset by points in a unit interval;
using an outer measure, no measurability proof about the coding is needed. -/
public theorem layer_lower (hv : Layer e v)
    {f : ℝ → ℝ} (hf : MapsTo f (Icc 0 1) u)
    (h : ∀ x ∈ Icc 0 1, often k.dual (𝓝[>] 0) fun r =>
      volume (f ⁻¹' ball (f x) r ∩ Icc 0 1) ≤ cost d r) :
    ENNReal.ofReal (e + d) ≤ dim k (u ×ˢ v) := by
  rcases le_total (e + d) 0 with hd|hd
  · rw [ENNReal.ofReal_of_nonpos hd]; exact bot_le
  obtain ⟨ν, _, hv, hb⟩ := hv
  let μ := OuterMeasure.map (fun p => (f p.1, p.2))
    (((volume.restrict (Icc 0 1)).prod ν).toOuterMeasure)
  have eq (s t) : μ (s ×ˢ t) = volume (f ⁻¹' s ∩ Icc 0 1) * ν t := by
    rw [OuterMeasure.map_apply]
    change ((volume.restrict (Icc 0 1)).prod ν) ((f ⁻¹' s) ×ˢ t) = _
    rw [Measure.prod_prod, Measure.restrict_apply' measurableSet_Icc]
  apply le_trans _ (dim_mono k (prod_mono hf.image_subset Subset.rfl))
  apply le_dim (μ := μ) hd
  · rw [eq, inter_eq_self_of_subset_right (subset_preimage_image _ _)]
    simp [hv]
  rintro ⟨_, y⟩ ⟨⟨x, hx, rfl⟩, hy⟩
  apply (h x hx).filter_mono
  filter_upwards [hb y hy, self_mem_nhdsWithin] with r hy hr hx
  rw [← ball_prod_same, eq, cost_sum _ _ hr, hy]
  exact mul_le_mul_left hx _

public theorem scales {w : ℕ → ℝ} {p : ℝ → Prop}
    (wp : ∀ n, 0 < w n) (wm : ∀ n, w (n + 1) ≤ w n) (wz : Tendsto w atTop (𝓝 0))
    (h : often k atTop fun n => ∀ r ∈ Icc (w (n + 1)) (w n), p r) :
    often k (𝓝[>] 0) p := by
  cases k with
  | h =>
    apply (tendsto_nhdsWithin_iff.mpr ⟨wz, Eventually.of_forall wp⟩).frequently
    exact h.mono fun n hn => hn _ ⟨wm n, le_rfl⟩
  | p =>
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    change ∀ᶠ r in 𝓝[>] 0, p r
    filter_upwards [Ioc_mem_nhdsGT (wp n)] with r hr
    by_contra hnr
    have ge (m : ℕ) (hm : n ≤ m) : r ≤ w m := by
      induction m, hm using Nat.le_induction with
      | base => exact hr.2
      | succ m hm ih => exact le_of_not_ge fun he => hnr (hn m hm r ⟨he, ih⟩)
    exact hr.1.not_ge (ge_of_tendsto wz (eventually_atTop.mpr ⟨n, ge⟩))

end

/-! ## Using machine tiles -/

open Machine

variable {M : Machine} {P : Profile} {a : M.state}
  {k : Kind} {e d : ℝ} {I J V : Set ℝ}

public lemma test.mono {p q : ℝ → Prop} (h : test k V p) (f : ∀ c ∈ V, p c → q c) :
    test k V q := by
  cases k
  · obtain ⟨c, hc, hp⟩ := h
    exact ⟨c, hc, f _ hc hp⟩
  · exact fun c hc => f _ hc (h c hc)

public lemma test.witness {p : ℝ → Prop} (h : test k V p) (ne : V.Nonempty) :
    ∃ c ∈ V, p c := by
  cases k
  · exact h
  · obtain ⟨_, hc⟩ := ne
    exact ⟨_, hc, h _ hc⟩

lemma visits {x : ℝ} {p : ℕ → Prop} (hx : x ∈ Icc 0 1)
    (h : test k (M.cluster a x) fun c =>
      ∃ U ∈ 𝓝 c, ∀ᶠ n in atTop, M.read a n x / n ∈ U → p n) :
    often k atTop p := by
  cases k with
  | h =>
    obtain ⟨_, hc, U, hU, hp⟩ := h
    exact ((mapClusterPt_iff_frequently.mp hc U hU).and_eventually hp).mono
      (fun _ hn => hn.2 hn.1)
  | p =>
    change ∀ᶠ n in atTop, _
    by_contra! bad
    let L := atTop ⊓ 𝓟 {n | ¬ p n}
    have : L.NeBot := frequently_iff_neBot.mp bad
    let f := fun n => M.read a n x / n
    obtain ⟨C, hC⟩ := M.bounded_avg a hx
    have : map f L ≤ 𝓟 (Icc (-C) C) :=
      le_principal_iff.mpr
        (mem_map.mpr ((hC.filter_mono inf_le_left).mono fun _ hn => abs_le.mp hn))
    obtain ⟨c, _, hc⟩ := isCompact_Icc.exists_clusterPt this
    obtain ⟨U, hU, hp⟩ := h c (MapClusterPt.mono hc inf_le_left)
    exact mapClusterPt_iff_frequently.mp hc U hU
      (mem_inf_principal.mpr (hp.mono fun _ hn bad hf => bad (hn hf)))

public lemma walk {X : Type} (p : ℕ → X → Prop) (r : ℕ → X → X → Prop)
    {x : X} (hp : p 0 x) (h : ∀ n y, p n y → ∃ z, p (n+1) z ∧ r n y z) :
    ∃ f : ℕ → X, f 0 = x ∧ (∀ n, p n (f n)) ∧ ∀ n, r n (f n) (f (n+1)) := by
  choose g hg hr using h
  let f : (n : ℕ) → {x // p n x} := Nat.rec ⟨x, hp⟩ (fun n y => ⟨_, hg n _ y.2⟩)
  exact ⟨fun n => (f n).1, rfl, fun n => (f n).2, fun n => hr _ _ (f n).2⟩

public lemma widths_small (M : Machine) :
    Tendsto (fun n : ℕ => (1 - M.p) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one M.q_pos.le M.q_lt

public lemma widths_shrink {t : ℕ → ℕ} {w : ℕ → M.Tile} (ht : Tendsto t atTop atTop)
    (hw : ∀ n, w n ∈ M.tiles a (t n)) :
    Tendsto (fun n => (w n).width) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((widths_small M).comp ht)
    (fun n => (w n).pos.le) (fun n => (tile_bounds (hw n)).2)

public lemma width_le {w : M.Tile} {n : ℕ} (hw : w ∈ M.tiles a n) :
    w.width ≤ 1 :=
  (tile_bounds hw).2.trans (pow_le_one₀ M.q_pos.le M.q_lt.le)

/-! ## Dimension upper bounds via block pressure

Cover a compact set of costs by finitely many neighborhoods with pressure
bounds. Make a single finite measure heavy throughout all the corresponding
tiles (whose d-weights are summable). This handles Hausdorff and packing
simultaneously via the upper mass principles.
-/

lemma atoms (T : ℕ → Finset M.Tile) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, ∑ w ∈ T n, w.width ^ d ≤ Real.exp (-δ * n)) :
    ∃ μ : Measure ℝ, μ univ ≠ ∞ ∧ ∀ n, ∀ w ∈ T n, cost d w.width ≤ μ {w.left} := by
  let A (w : M.Tile) := cost d w.width • Measure.dirac w.left
  let ν n := ∑ w ∈ T n, A w
  have pos (w : M.Tile) := Real.rpow_nonneg w.pos.le d
  have summable : Summable (fun n => ∑ w ∈ T n, w.width ^ d) := by
    apply (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))).of_norm_bounded_eventually_nat
    filter_upwards [h] with n hn
    rwa [← Real.exp_nat_mul, mul_comm,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun w _ => pos w))]
  refine ⟨Measure.sum ν, ?_, ?_⟩
  · have eq n : ν n univ = ENNReal.ofReal (∑ w ∈ T n, w.width ^ d) := by
      rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg (fun w _ => pos w)]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        exact ENNReal.ofReal_rpow_of_pos w.pos
    simpa only [Measure.sum_apply ν MeasurableSet.univ, eq] using summable.tsum_ofReal_ne_top
  · intro n w hw
    have : A w ≤ Measure.sum ν :=
      le_trans (Finset.single_le_sum (fun _ _ => bot_le) hw) (Measure.le_sum ν n)
    simpa [A] using this {w.left}

variable {c : ℝ} {μ ν : Measure ℝ}

/-- The measure has suitable atoms whenever reading near c. -/
def Ready (a : M.state) (d : ℝ) (μ : Measure ℝ) (c : ℝ) : Prop :=
  ∃ U ∈ 𝓝 c, ∀ᶠ n in atTop, ∀ w ∈ M.tiles a n, ∀ x ∈ w.cell,
    M.read a n x / n ∈ U → cost d w.width ≤ μ {w.left}

lemma Ready.mono (h : Ready a d μ c) (le : μ ≤ ν) : Ready a d ν c := by
  obtain ⟨_, hU, h⟩ := h
  exact ⟨_, hU, h.mono fun _ hn _ hw _ hx hx' => (hn _ hw _ hx hx').trans (le _)⟩

lemma compact_atoms (b : M.Blocks P) (a : M.state) (cp : IsCompact V)
    (sub : V ⊆ P.band) (cut : ∀ c ∈ V, P.curve c < d) :
    ∃ μ : Measure ℝ, μ univ ≠ ∞ ∧ ∀ c ∈ V, Ready a d μ c := by
  refine cp.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, by simp, fun _ hc => hc.elim⟩
  · rintro _ _ sub ⟨_, hm, h⟩
    exact ⟨_, hm, fun _ hc => h _ (sub hc)⟩
  · rintro _ _ ⟨μ, hm, h⟩ ⟨ν, hm', h'⟩
    refine ⟨μ + ν, by rw [Measure.add_apply]; exact ENNReal.add_ne_top.mpr ⟨hm, hm'⟩, ?_⟩
    rintro _ (hc | hc)
    · exact (h _ hc).mono (le_add_of_nonneg_right bot_le)
    · exact (h' _ hc).mono (le_add_of_nonneg_left bot_le)
  intro c hc
  obtain ⟨ε, hε, δ, hδ, h⟩ := b.upper _ (sub hc) _ (cut _ hc)
  obtain ⟨μ, hm, h⟩ := atoms (fun n => M.goodTiles a n c ε) hδ (h.mono fun _ hn => hn a)
  refine ⟨ball c (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hε)),
    μ, hm, fun _ hc' => ⟨_, isOpen_ball.mem_nhds hc', ?_⟩⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((M.C + |M.score a|) / (ε / 2)))] with n hn hn' w hw x hx hx'
  apply h n
  refine Finset.mem_filter.mpr ⟨hw, show |M.gain a w / n - c| < ε from ?_⟩
  rw [gain]
  rw [mem_ball, Real.dist_eq] at hx'
  price only [hn, (div_le_iff₀ (half_pos hε)).mp hn', hx', read_close hw hx]

lemma path (a : M.state) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ w : ℕ → M.Tile, (∀ n, w n ∈ M.tiles a n ∧ x ∈ (w n).cell) ∧
      ∀ n, (w (n+1)).width ∈ Icc ((w n).width * M.p) (w n).width := by
  obtain ⟨u, hu, hxu⟩ := M.covers a 0 hx
  refine (walk
    (fun n w => w ∈ M.tiles a n ∧ x ∈ w.cell)
    (fun _ w v => v.width ∈ Icc (w.width * M.p) w.width) ⟨hu, hxu⟩ ?_).imp
      (fun _ h => h.2)
  rintro n w ⟨hw, hx⟩
  obtain ⟨y, hy, rfl⟩ := w.exists_into hx
  obtain ⟨_, hv, hyv⟩ := M.covers w.state 1 hy
  refine ⟨_, ⟨join_mem hw hv, (w.join_cell _).mpr hyv⟩, ?_⟩
  rw [Tile.join_width]
  exact ⟨mul_le_mul_of_nonneg_left (by simpa using (tile_bounds hv).1) w.pos.le,
    mul_le_of_le_one_right w.pos.le (width_le hv)⟩

/-- Upper bound in terms of frequent (Hausdorff) or eventual (packing)
visits near a compact set of low-profile costs. -/
public theorem upper (b : M.Blocks P) (hd : 0 ≤ d) (hed : 0 ≤ e + d)
    (hJ : Layer e J) (hI : I ⊆ Icc 0 1)
    (cp : IsCompact V) (sub : V ⊆ P.band) (cut : ∀ c ∈ V, P.curve c < d)
    (hits : ∀ x ∈ I, test k (M.cluster a x) (· ∈ V)) :
    dim k (I ×ˢ J) ≤ ENNReal.ofReal (e + d) := by
  obtain ⟨μ, hm, ready⟩ := compact_atoms b a cp sub cut
  let C := 2 / M.p
  have Cpos : 0 < C := div_pos (by norm_num) M.p_pos
  refine layer_upper (μ := cost d C • μ) hJ hed ?_ ?_
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd ENNReal.ofReal_ne_top) hm
  intro x hx
  obtain ⟨w, hw, step⟩ := path a (hI hx)
  have shrink := widths_shrink tendsto_id (fun n => (hw n).1)
  apply scales (w := fun n => C * (w n).width) (fun n => mul_pos Cpos (w n).pos)
    (fun n => mul_le_mul_of_nonneg_left (step n).2 Cpos.le)
    (by simpa using shrink.const_mul C)
  refine visits (hI hx) ((hits x hx).mono fun c _ hc => ?_)
  obtain ⟨_, hU, h⟩ := ready c hc
  refine ⟨_, hU, h.mono fun n hn hx' r hr => ?_⟩
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hr.2) hd).trans ?_
  rw [ENNReal.ofReal_mul Cpos.le, ENNReal.mul_rpow_of_nonneg _ _ hd, Measure.smul_apply,
    smul_eq_mul]
  refine mul_le_mul_right ((hn _ (hw n).1 _ (hw n).2 hx').trans (measure_mono ?_)) _
  rw [singleton_subset_iff, mem_ball, Real.dist_eq]
  obtain ⟨h1, h2⟩ := (hw n).2
  rw [Tile.right] at h2
  apply lt_of_lt_of_le _ hr.1
  unfold C
  rw [div_mul_eq_mul_div, lt_div_iff₀ M.p_pos]
  price only [M.p_pos, (w n).pos, h1, h2, (step n).1]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Fractal
