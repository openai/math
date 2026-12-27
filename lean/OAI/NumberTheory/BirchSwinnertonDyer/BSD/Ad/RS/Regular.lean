module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Fund
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.LipMix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare

/-! # Regular fields on an arena
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

open Bornology

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

section
variable {R : Type} [TopologicalSpace R] [Surface R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  {f : R → M} {g : R → N} {s : Set R}

lemma dir_mass_prod_le (hf : ∀ x, NiceAt f x) (hg : ∀ x, NiceAt g x) (hs : MeasurableSet s) :
    (dir (M × N)).mass (fun x ↦ (f x,g x)) s ≤ (dir M).mass f s + (dir N).mass g s := by
  change (cost _).mass _ ≤ (cost f + cost g).mass s
  refine (Cost.attained_cost (fun x _ ↦ (hf x).prodMk (hg x))).le
    ((Cost.ready_cost (fun x _ ↦ hf x)).add (Cost.ready_cost fun x _ ↦ hg x)) hs ?_
  intro x _ y _
  rw [cost_dsq,Cost.add_dsq,cost_dsq,cost_dsq,Prod.dist_eq]
  change max (dist (f x) (f y)) (dist (g x) (g y)) ^ 2 ≤ _
  rcases max_choice (dist (f x) (f y)) (dist (g x) (g y)) with e|e <;> rw [e] <;> nlinarith
end


/-- Lipschitz on bounded sets. -/
def LipBdd (p : M → N) : Prop :=
  ∀ s, Bornology.IsBounded s → ∃ L, LipschitzOnWith L p s

lemma lipBdd {p : M → N} {L : ℝ≥0} (hp : LipschitzWith L p) : LipBdd p :=
  fun _ _ ↦ ⟨_,hp.lipschitzOnWith⟩

lemma mix_lipBdd [Busemann M] :
    LipBdd (fun p : ℝ × (M × M) ↦ mix p.1 p.2.1 p.2.2) := by
  intro s hs
  let f := fun p : ℝ × (M × M) ↦ p.2.1
  let g := fun p : ℝ × (M × M) ↦ p.2.2
  have hh := LipschitzWith.prod_snd (α:=ℝ) (β:=M × M)
  have hf : LipschitzWith 1 f := by simpa [Function.comp_def] using LipschitzWith.prod_fst.comp hh
  have hg : LipschitzWith 1 g := by simpa [Function.comp_def] using LipschitzWith.prod_snd.comp hh
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp ((hf.isBounded_image hs).union (hg.isBounded_image hs))
  exact ⟨_,lipschitzOn_mix LipschitzWith.prod_fst.lipschitzOnWith hf.lipschitzOnWith
    hg.lipschitzOnWith (fun x hx ↦ (hC (Or.inl ⟨_,hx,rfl⟩)
      (Or.inr ⟨_,hx,rfl⟩)).trans (show C ≤ (C.toNNReal : ℝ) by simp))⟩

lemma lipBdd_proper {p : M → N} [ProperSpace M] (hp : ∀ x, LipAt p x) : LipBdd p := by
  intro s hs
  obtain ⟨_,h⟩ := lipschitz_compact hs.isCompact_closure (fun x _ ↦ hp x)
  exact ⟨_,h.mono subset_closure⟩

lemma bounded_of_dist_le {ι : Type*} {f : ι → M} {g : ι → N} (hf : Bornology.IsBounded (range f))
    {L : ℝ≥0} (h : ∀ x y, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    Bornology.IsBounded (range g) := by
  obtain ⟨C,hC⟩ := isBounded_range_iff.mp hf
  exact isBounded_range_iff.mpr ⟨_,fun x y ↦ (h x y).trans
    (mul_le_mul_of_nonneg_left (hC x y) L.coe_nonneg)⟩

omit [MetricSpace M] [MetricSpace N] in
lemma FinPeriod.both {R Γ : Type} [Group Γ] [MulAction Γ R] {f : R → M} {g : R → N}
    (hf : FinPeriod Γ f) (hg : FinPeriod Γ g) :
    ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsPeriod K f ∧ IsPeriod K g := by
  obtain ⟨_,_,_,h⟩ := hf.prodMk hg
  exact ⟨_,inferInstance,inferInstance,h.comp Prod.fst,h.comp Prod.snd⟩

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  [T2Space R] [Countable Γ]
  {a : Arena R Γ} {K : Subgroup Γ} [K.Normal] [K.FiniteIndex]

variable {f : R → M} {g : R → N} {L : ℝ≥0}

namespace Reg

lemma finite_fundK (hf : a.Reg f) (hK : IsPeriod K f) :
    (dir M).mass f (a.fundK K) < ∞ :=
  (a.total_lt_top (hK.mass a _)).mp hf.finite

lemma of_dist_le (hf : a.Reg f) (h : ∀ x y, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    a.Reg g := by
  obtain ⟨K,_,_,hK⟩ := hf.per
  have hKg : IsPeriod K g := hK.of_eq fun x y he ↦ dist_le_zero.mp (by simpa [he] using h x y)
  refine ⟨fun x ↦ (hf.nice x).of_dist_le (.of_forall fun ⟨_,_⟩ ↦ h _ _),
    bounded_of_dist_le hf.bound h, hKg.finPeriod, (a.total_lt_top (hKg.mass a _)).mpr ?_⟩
  exact (dir_le (a.measurable_fundK K) (fun x _ ↦ hf.nice x) (fun x _ y _ ↦ h x y)).trans_lt
    (ENNReal.mul_lt_top (by simp) (hf.finite_fundK hK))

lemma post (hf : a.Reg f) {p : M → N} (hp : LipschitzWith L p) :
    a.Reg (p ∘ f) :=
  hf.of_dist_le fun _ _ ↦ hp.dist_le_mul ..

lemma post_bdd (hf : a.Reg f) {p : M → N} (hp : LipBdd p) : a.Reg (p ∘ f) := by
  obtain ⟨_,h⟩ := hp _ hf.bound
  exact hf.of_dist_le fun x y ↦ h.dist_le_mul _ (mem_range_self x) _ (mem_range_self y)

lemma const (m : M) : a.Reg (fun _ ↦ m) :=
  ⟨fun _ ↦ niceAt_const, isBounded_range_iff.mpr ⟨0,by simp⟩, .of_inv fun _ _ ↦ rfl, by simp [dir_const]⟩

lemma pre_smul (hf : a.Reg f) (u : Γ) : a.Reg (f ∘ (u • ·)) where
  nice x := (a.ét_smul u x).niceAt_comp_iff.mpr (hf.nice _)
  bound := hf.bound.subset (range_comp_subset_range ..)
  per := hf.per.pre_smul u
  finite := by rw [Charge.pre_smul a, a.total_map_smul (hf.per.mass a _)]; exact hf.finite

protected lemma prodMk (hf : a.Reg f) (hg : a.Reg g) :
    a.Reg (fun x ↦ (f x,g x)) where
  nice x := (hf.nice x).prodMk (hg.nice x)
  bound := (hf.bound.prod hg.bound).subset (range_subset_iff.mpr
    fun x ↦ ⟨mem_range_self x,mem_range_self x⟩)
  per := hf.per.prodMk hg.per
  finite := by
    obtain ⟨K,_,_,hK,hK'⟩ := hf.per.both hg.per
    rw [a.total_lt_top ((hK.prodMk hK').mass a _)]
    exact (dir_mass_prod_le hf.nice hg.nice (a.measurable_fundK K)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf.finite_fundK hK, hg.finite_fundK hK'⟩)

protected lemma dist (hf : a.Reg f) {g : R → M} (hg : a.Reg g) :
    a.Reg (fun x ↦ dist (f x) (g x)) :=
  (hf.prodMk hg).post LipschitzWith.dist

protected lemma mix [Busemann M] (hf : a.Reg f) {g : R → M} (hg : a.Reg g)
    {t : R → ℝ} (ht : a.Reg t) :
    a.Reg (fun x ↦ mix (t x) (f x) (g x)) :=
  (ht.prodMk (hf.prodMk hg)).post_bdd mix_lipBdd

end Reg

section
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

lemma lip_update [DecidableEq ι] (i : ι) :
    LipschitzWith 1 (fun p : (∀ j, X j) × X i ↦ Function.update p.1 i p.2) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one,one_mul, dist_pi_le_iff dist_nonneg, Prod.dist_eq]
  intro j
  by_cases he : j = i
  · subst j; simp
  · simpa [he] using le_max_of_le_left (dist_le_pi_dist p.1 q.1 j)

lemma Reg.pi [Nonempty R] {f : ∀ i, R → X i} (hf : ∀ i, a.Reg (f i)) :
    a.Reg (fun x i ↦ f i x) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ g : R → ∀ i, X i, a.Reg g ∧ ∀ i ∈ s, ∀ x, g x i = f i x by
    obtain ⟨g,hg,he⟩ := h .univ
    exact (show g = _ from funext fun x ↦ funext fun i ↦ he i (Finset.mem_univ i) x) ▸ hg
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.const (fun i ↦ f i (Classical.arbitrary R)),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,(hg.prodMk (hf i)).post (lip_update i), fun j hj x ↦ ?_⟩
    by_cases h : j = i
    · subst j; simp
    · simpa [h] using he j ((Finset.mem_insert.mp hj).resolve_left h) x

end

omit [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [T2Space R] [Countable Γ] in
lemma sheet_strip_inj {h : ℝ} (hh : a.bottom ≤ h) (i : a.Cusp) (g : Γ) :
    InjOn (fun z ↦ g • a.tube i z) (a.strip i h) :=
  fun _ hz _ hw he ↦ a.strip_inj hh i hz hw (MulAction.injective g he)

omit [K.Normal] in
lemma mass_tail (a : Arena R Γ) (c : Charge M) (f : R → M) {h : ℝ}
    (hh : a.bottom + 1 ≤ h) :
    c.mass f (a.fundK K ∩ a.tail h) =
      ∑' q : Γ ⧸ K, ∑' i, c.mass (fun z ↦ f (q.out • a.tube i z)) (a.strip i h) := by
  rw [a.measure_tail _ _ hh]
  have hh' : a.bottom ≤ h := by linarith
  exact tsum_congr fun q ↦ tsum_congr fun i ↦ c.ét
    (fun _ hz ↦ a.ét_sheet _ _ (hh'.trans_lt hz.1)) (sheet_strip_inj hh' ..) _ (a.measurable_strip i)

omit [SecondCountableTopology R] in
lemma bounded_low (hf : FinPeriod Γ f) (hc : Continuous f) (h : ℝ) :
    Bornology.IsBounded (f '' (a.tail h)ᶜ) := by
  obtain ⟨K,_,_,hK⟩ := hf
  apply ((a.compact_fundK K h).image hc).isBounded.subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨k,hk⟩ := (a.tiles_fundK K x).exists
  exact ⟨_,subset_closure ⟨hk,fun he ↦ hx ((a.smul_mem_tail k).mp he)⟩, hK k k.property _⟩

lemma reg_of_locally_constant_tail [ConnectedSpace R]
    (hn : ∀ x, NiceAt f x) (hf : FinPeriod Γ f) {h : ℝ}
    (he : ∀ x ∈ a.tail h, ∀ᶠ y in 𝓝 x, f y = f x) :
    a.Reg f := by
  have hc := continuous_of_nice hn
  obtain ⟨K,_,_,hK⟩ := hf
  refine ⟨hn, ?_, hK.finPeriod, (a.total_lt_top (hK.mass a _)).mpr ?_⟩
  · by_cases hb : range f ⊆ f '' (a.tail h)ᶜ
    · exact (bounded_low hK.finPeriod hc h).subset hb
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := not_subset.mp hb
    have hcl : IsClopen {y | f y = f x} := by
      refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_⟩
      filter_upwards [he y (by_contra fun he ↦ hx ⟨y,he,hy⟩)] with z hz using hz.trans hy
    exact isBounded_singleton (x:=f x) |>.subset
      (range_subset_iff.mpr fun _ ↦ (hcl.eq_univ ⟨x,rfl⟩).symm.subset trivial)
  · let t := a.tail (max h a.bottom)
    have ht : MeasurableSet t := (a.open_tail (le_max_right h _)).measurableSet
    have het : (dir M).mass f t = 0 := by
      apply nonpos_iff_eq_zero.mp
      apply (dir_le_local (f:=f) (k:=0) ht (fun x _ ↦ hn x) ?_).trans (by simp)
      intro x hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (he x (a.antitone_tail (le_max_left ..) hx))]
        with y hy using by simp [hy]
    rw [← measure_inter_add_sdiff _ ht, measure_mono_null inter_subset_right het, zero_add]
    exact (measure_mono subset_closure).trans_lt
      (dir_mass_lt_top (a.compact_fundK ..) (fun x _ ↦ hn x))

lemma reg_noCusp [ConnectedSpace R] [IsEmpty a.Cusp] (hn : ∀ x, NiceAt f x)
    (hf : FinPeriod Γ f) : a.Reg f :=
  reg_of_locally_constant_tail hn hf (h:=0) (by rintro _ ⟨i,_⟩; exact isEmptyElim i)


/-! ### Vanishing capacity of ends -/

variable (a)

/-- Tails at the nth step. -/
def H (n : ℕ) : ℝ := a.bottom + 1 + n
def T (n : ℕ) : Set R := a.tail (a.H n)

/-- Rises from zero beyond H+1 to one over length n+1. -/
def cutoff (n : ℕ) (x : R) : ℝ :=
  clip ((a.height x - (a.H n + 1)) / (n + 1))

section
omit [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [T2Space R] [Countable Γ]

lemma lb_H (n : ℕ) : a.bottom + 1 ≤ a.H n := by unfold H; simp
lemma lt_H (n : ℕ) : a.bottom < a.H n := by linarith [a.lb_H n]
lemma tendsto_H : Tendsto a.H atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

lemma open_T (n : ℕ) : IsOpen (a.T n) := a.open_tail (a.lt_H n).le

lemma mem_T (n : ℕ) (x : R) : x ∈ a.T n ↔ a.H n < a.height x :=
  a.mem_tail_iff (by linarith [a.lb_H n])

lemma period_cutoff (n : ℕ) (K : Subgroup Γ) : IsPeriod K (a.cutoff n) := by
  intro g _ x
  simp [cutoff]

def ramp (n : ℕ) (t : ℝ) : ℝ := clip ((t - (a.H n + 1)) / (n + 1))

lemma ramp_lip (n : ℕ) : LipschitzWith ((n : ℝ≥0) + 1)⁻¹ (a.ramp n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitz_clip.dist_le_mul _ _).trans ?_
  rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  simp [Real.dist_eq, ← div_eq_inv_mul]

lemma ramp_zero (n : ℕ) {t : ℝ} (h : t ≤ a.H n + 1) : a.ramp n t = 0 := by
  have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show 0 ≤ (n:ℝ) + 1 by positivity)
  simp [ramp,clip,this]

lemma ramp_one (n : ℕ) {t : ℝ} (h : a.H n + 1 + (n + 1) ≤ t) : a.ramp n t = 1 := by
  have : 1 ≤ (t - (a.H n + 1)) / (n + 1) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  simp [ramp,clip,this]

end

section
omit [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [Countable Γ]

lemma cutoff_zero {n : ℕ} {x : R} (hx : x ∉ a.T n) :
    a.cutoff n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  rw [a.mem_T,not_lt] at hx
  filter_upwards [a.continuous_height.continuousAt.eventually
    (ge_mem_nhds (show a.height x < a.H n + 1 by linarith))] with y hy
  exact a.ramp_zero _ hy

omit [T2Space R] in
lemma cutoff_one (n : ℕ) : ∃ h, ∀ x ∈ a.tail h, a.cutoff n x = 1 :=
  ⟨_,fun _ hx ↦ a.ramp_one n ((a.mem_tail_iff (by linarith [a.lb_H n])).mp hx).le⟩

lemma nice_cutoff (n : ℕ) (x : R) : NiceAt (a.cutoff n) x :=
  (a.ramp_lip n).lipAt.comp_nice (a.nice_height x)


omit [T2Space R] in
private lemma ramp_bound (i : a.Cusp) (n : ℕ) :
    (dir ℝ).mass (fun z : ℂ ↦ a.ramp n z.im) (a.strip i (a.H n)) ≤
      ENNReal.ofReal (2 * a.width i / (n+1)) := by
  let f := fun z : ℂ ↦ a.ramp n z.im
  let d := a.H n + 1 + (n+1)
  let U := {z : ℂ | d < z.im}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hz : (dir ℝ).mass f U = 0 := by
    rw [(dir ℝ).congr (g:=fun _ ↦ 1) hu.measurableSet (fun z hz ↦
      mem_of_superset (hu.mem_nhds hz) (fun _ hw ↦ a.ramp_one n (le_of_lt hw))), dir_const]
    rfl
  rw [← measure_inter_add_sdiff _ hu.measurableSet, measure_mono_null inter_subset_right hz,
    zero_add]
  have hf : LipschitzWith ((n : ℝ≥0) + 1)⁻¹ f := LipschitzWith.of_dist_le_mul fun z w ↦
    ((a.ramp_lip n).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_im_le_norm (z-w)) (by positivity))
  apply (dir_mass_bound_lip ((a.measurable_strip i).diff hu.measurableSet)
    (fun _ _ ↦ univ_mem) hf.lipschitzOnWith).trans
  have he : a.strip i (a.H n) \ U = Complex.measurableEquivRealProd ⁻¹'
      (Ico 0 (a.width i) ×ˢ Ioc (a.H n) d) := by
    ext z
    change ((_ < _ ∧ _) ∧ ¬ d < _) ↔ z.re ∈ _ ∧ _ < z.im ∧ z.im ≤ d
    rw [not_lt]; tauto
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ioc, sub_zero,
    show (↑(((n:ℝ≥0)+1)⁻¹) : ℝ≥0∞) = ENNReal.ofReal ((n:ℝ)+1)⁻¹ by
      rw [← ENNReal.ofReal_coe_nnreal]; simp,
    ← ENNReal.ofReal_mul (a.width_pos i).le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  unfold d
  nlinarith [a.width_pos i]

omit [T2Space R] in
private lemma sheet_bound (i : a.Cusp) (n : ℕ) (g : Γ) :
    (dir ℝ).mass (fun z : ℂ ↦ a.cutoff n (g • a.tube i z)) (a.strip i (a.H n)) ≤
      ENNReal.ofReal (2 * a.width i / (n+1)) := by
  apply le_trans _ (ramp_bound a i n)
  refine ((dir ℝ).congr (a.measurable_strip i) (fun z hz ↦ ?_)).le
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz.1)] with w hw
  change a.H n < w.im at hw
  rw [cutoff,a.height_smul,a.height_tube i ((a.lt_H n).trans hw),
    max_eq_right (by linarith [a.lb_H n])]
  rfl

end

private lemma tendsto_sum {ι : Type} [Finite ι] {u : ℕ → ι → ℝ≥0∞}
    (h : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' i, u n i) atTop (𝓝 0) := by
  let := Fintype.ofFinite ι
  simpa [tsum_fintype] using tendsto_finsetSum .univ (fun i _ ↦ h i)

lemma cutoff_tendsto (K : Subgroup Γ) [K.FiniteIndex] :
    Tendsto (fun n ↦ (dir ℝ).mass (a.cutoff n) (a.fundK K ∩ a.T n)) atTop (𝓝 0) := by
  simp_rw [T, a.mass_tail _ _ (a.lb_H _)]
  refine tendsto_sum fun q ↦ tendsto_sum fun i ↦ ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ ↦ zero_le) (fun n ↦ sheet_bound a i n q.out)
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
