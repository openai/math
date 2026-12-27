module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Increment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

/-!
# Scalar quotes for marks and facets

Asymptotic rank formula.
-/

abbrev Chart (d J : Type) := Board J (Item d)
abbrev Vec (J : Type) := J → ℚ

open H

variable {J : Type} [Fintype J]
variable {a T δ : ℝ} {B : Basis d}

def top (a δ : ℝ) (W : Chart d J) (x : Plane d) :=
  Rank.bulk W Prod.fst (fun i => Item.score δ x i.2) a

def rate (B : Basis d) (a T δ : ℝ) (W : Chart d J) :=
  ∫ x, top a δ W x ∂B.nu T

omit [Fintype J] in section

@[fun_prop] theorem continuous_top (W : Chart d J) : Continuous (top a δ W) := by
  unfold top Rank.bulk
  fun_prop

private theorem integrable_bounded (w : Plane d) (h : ℝ) {f : Plane d → ℝ}
    (hm : Measurable f) (h0 : ∀ᶠ x in 𝓝 0, f x = 0)
    (hf : ∀ x, ‖f x‖ ≤ max (dot w x + h) 0) : Integrable f (B.nu T) := by
  refine B.integrable _ _ hm h0 ⟨‖dotL w‖ + |h|, fun x => (hf x).trans (max_le ?_ ?_)⟩
  · have h1 : dot w x ≤ ‖dotL w‖ * ‖x‖ :=
      (le_abs_self _).trans ((dotL w).le_opNorm x)
    linarith only [h1, le_abs_self h, norm_nonneg (dotL w),
      mul_nonneg (abs_nonneg h) (norm_nonneg x)]
  · positivity

theorem integrable_top (B : Basis d) (ha : 0 < a) (T : ℝ) (W : Chart d J) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Integrable (top a δ W) (B.nu T) := by
  filter_upwards [(eventually_all_finset W).mpr (fun i _ => Item.bonus_lt ha i.2)]
    with δ hi
  apply Rank.integrable
  intro i him
  apply integrable_bounded (i.2.pos δ) (i.2.bonus δ - a) (by fun_prop)
  · have : Item.score δ 0 i.2 < a := by simpa [Item.score] using hi i him
    filter_upwards [(Item.continuous_score ..).continuousAt.eventually (gt_mem_nhds this)]
      with x hx using max_eq_right (sub_nonpos.mpr hx.le)
  · intro x
    rw [Real.norm_of_nonneg (le_max_right ..), ← add_sub_assoc]
    exact le_rfl

end

namespace Peak

def Active (δ : ℝ) (x : Plane d) (l : ℝ) : Item d → Prop
| .mark L => l < L.level x
| .facet C => if δ = 0 then C.b ≤ C.u x else C.b + δ*l < C.u x

def span (δ : ℝ) (W : Chart d J) (x : Plane d) (l : ℝ) :=
  Submodule.span ℚ (Prod.fst '' {i ∈ W | Active δ x l i.2})

section
variable (a δ : ℝ) (W : Chart d J) (v : Vec J) (L : Form) (x : Plane d) (l : ℝ)

def Hit := a < x.1 + δ^2*l ∧ l < L.level x ∧ v ∉ span δ W x l
def delta : ℝ := if Hit a δ W v L x l then 1 else 0
def fee := ∫ z, delta a δ W v L x z

end

omit [Fintype J] in section
variable {x : Plane d} {l : ℝ}

lemma span_le {W : Chart d J} {S : Submodule ℚ (Vec J)} :
    span δ W x l ≤ S ↔ ∀ i ∈ W, Active δ x l i.2 → i.1 ∈ S := by
  simp [span, Submodule.span_le, Set.subset_def]

lemma mem_span {W : Chart d J} {v : Vec J} {i : Item d} (h : (v,i) ∈ W)
    (hi : Active δ x l i) : v ∈ span δ W x l :=
  (span_le.mp le_rfl) _ h hi

lemma span_anti (hd : 0 ≤ δ) (W : Chart d J) (x : Plane d) :
    Antitone (span δ W x) := by
  intro b c h
  rw [span_le]
  rintro ⟨_,i⟩ hm hi
  apply mem_span hm
  cases i
  · exact lt_of_le_of_lt h hi
  · rename_i C
    simp only [Active] at hi ⊢
    split_ifs at * <;> first | assumption | exact lt_of_le_of_lt (by gcongr) hi

lemma delta_meas (hd : 0 ≤ δ) (a : ℝ) (W : Chart d J) (v : Vec J)
    (L : Form) (x : Plane d) : Measurable (delta a δ W v L x) := by
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet ({l | a < x.1+δ^2*l} ∩ (Set.Iio (L.level x) ∩ {l | v ∉ span δ W x l}))
  refine (measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_Iio.inter (IsUpperSet.ordConnected ?_).measurableSet)
  exact fun b c h hb hc => hb (span_anti hd W x h hc)

lemma active_iff (hd : 0 < δ) (i : Item d) :
    Active δ x l i ↔ x.1 + δ^2*l < Item.score δ x i := by
  cases i with
  | mark L =>
    rw [Item.score_mark, add_lt_add_iff_left,
      mul_lt_mul_iff_right₀ (by positivity : 0 < δ^2)]; rfl
  | facet C =>
    rw [Item.score_facet,add_lt_add_iff_left, pow_two, mul_assoc, mul_lt_mul_iff_right₀ hd]
    simp [Active,hd.ne',lt_sub_iff_add_lt']

end

variable {W : Chart d J} {v : Vec J} {h : ℝ} {L : Form}

lemma fee_eq (hd : 0 < δ) (x : Plane d) : fee a δ W v L x =
    (top a δ (insert (v,.mark L) W) x - top a δ W x) / δ^2 := by
  unfold fee top
  rw [Rank.bulk_sub]
  have trans (f : ℝ → ℝ) :
      (∫ r, f r) / δ^2 = ∫ l, f (x.1 + δ^2*l) := by
    have h' := volume.integral_comp_smul_of_nonneg (fun z => f (x.1+z)) (δ^2)
      (hR := sq_nonneg _)
    rw [integral_add_left_eq_self] at h'
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, div_eq_inv_mul] using h'.symm
  rw [trans]
  refine integral_congr_ae (ae_of_all _ fun l => ?_)
  dsimp only
  rw [Rank.slice_sub]
  refine if_congr ?_ rfl rfl
  simp only [Hit,span,Rank.active,← active_iff hd]
  rfl

theorem fee_cont (hd : 0 < δ) : Continuous (fee a δ W v L) := by
  simp_rw [show fee a δ W v L = _ from funext (fee_eq hd)]
  fun_prop

omit [Fintype J] in section

def Base (W : Chart d J) (v : Vec J) (h : ℝ) :=
  v ∈ Submodule.span ℚ {w | ∃ b ≥ h, (w,.mark ⟨0,b⟩) ∈ W}

omit [Fintype d] in
lemma base (hv : (v,.mark ⟨0,h⟩) ∈ W) : Base W v h :=
  Submodule.subset_span ⟨_,le_rfl,hv⟩

lemma window (ha : 0 < a) (hb : Base W v h) (L : Form) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x l, Hit a δ W v L x l → a/2 < x.1 ∧ l ∈ Set.Ico h L.h := by
  have c1 : Continuous fun d : ℝ => 1 - d^2 * max L.c 0 := by fun_prop
  have c2 : Continuous fun d : ℝ => a/2 + d^2 * (-(max L.c 0)*(a/2) + L.h) := by fun_prop
  filter_upwards [c1.continuousAt.eventually (lt_mem_nhds (a := 0) (by simp)),
    c2.continuousAt.eventually (gt_mem_nhds (a := a) (by simpa using half_lt_self ha))]
    with d h1 h2
  rintro x l ⟨h3,h4,h5⟩
  have hl : a / 2 < x.1 := by
    rw [← mul_lt_mul_iff_right₀ h1]
    unfold Form.level at h4
    linarith only [h2,h3,mul_le_mul_of_nonneg_left h4.le (sq_nonneg d)]
  refine ⟨hl, le_of_not_gt fun hh => h5 ?_,
    h4.trans_le (L.level_le ((half_pos ha).trans hl).le)⟩
  unfold Base at hb
  refine (Submodule.span_le (p := span d W x l)).mpr ?_ hb
  rintro w ⟨b,hb',h⟩
  exact mem_span h (by simpa [Active] using hh.trans_le hb')

lemma active_limit (i : Item d) :
    ∀ᵐ x ∂volume, ∀ l, ∀ᶠ δ in 𝓝[>] (0:ℝ), Active δ x l i ↔ Active 0 x l i := by
  cases i with
  | mark => exact ae_of_all _ fun _ _ => Eventually.of_forall fun _ => Iff.rfl
  | facet C =>
    filter_upwards [C.u.ae_ne C.b] with x hx l
    have h : Continuous fun d : ℝ => C.b + d * l := by fun_prop
    rcases hx.lt_or_gt with hlo|hhi
    · filter_upwards [h.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hlo)),
        self_mem_nhdsWithin] with d hd (hp : 0 < d)
      simp [Active,hlo.not_ge,hp.ne',hd.not_gt]
    · filter_upwards [h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hhi)),
        self_mem_nhdsWithin] with d hd (hp : 0 < d)
      simp [Active,hhi.le,hp.ne',hd]

lemma delta_limit :
    ∀ᵐ x ∂volume, ∀ l, Tendsto (fun δ => delta a δ W v L x l)
      (𝓝[>] (0:ℝ)) (𝓝 (delta a 0 W v L x l)) := by
  have hr : ∀ᵐ x : Plane d ∂volume, x.1 ≠ a := by simpa using (Dir.r (d := d)).ae_ne a
  filter_upwards [(eventually_all_finset W).mpr fun i _ => active_limit i.2,hr]
    with x hx hr l
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), a < x.1 + δ^2*l ↔ a < x.1 := by
    have h : Continuous fun δ : ℝ => x.1 + δ^2*l := by fun_prop
    rcases hr.lt_or_gt with hr | hr
    · filter_upwards [h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hr))] with δ hd
      exact iff_of_false hd.not_gt hr.not_gt
    · simp only [hr,iff_true]
      exact h.continuousWithinAt.eventually (lt_mem_nhds (by simpa using hr))
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [(eventually_all_finset W).mpr (fun i hi => hx i hi l),ht] with δ he ht
  have : span δ W x l = span 0 W x l := by
    unfold span
    congr 2
    ext i
    exact and_congr_right (he i)
  simp [delta,Hit,this,ht]

end

def strip (h k : ℝ) : ℝ → ℝ := (Set.Ico h k).indicator fun _ => 1

lemma strip_int (h k : ℝ) : Integrable (strip h k) := by
  rw [strip, integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const measure_Ico_lt_top.ne

lemma strip_integral (h k : ℝ) : ∫ l, strip h k l = max (k-h) 0 := by
  rw [strip,integral_indicator measurableSet_Ico,setIntegral_const]
  simp [Measure.real, ENNReal.toReal_ofReal']

omit [Fintype J] in section

lemma delta_norm (ha : 0 < a) (hb : Base W v h) (L : Form) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x l, ‖delta a δ W v L x l‖ ≤ strip h L.h l := by
  filter_upwards [window ha hb L] with δ hd x l
  unfold delta strip
  split
  · rename_i e
    simp [(hd _ _ e).2]
  · simp [Set.indicator_nonneg]

lemma fee_limit (ha : 0 < a) (hb : Base W v h) (L : Form) :
    ∀ᵐ x ∂volume, Tendsto (fun δ => fee a δ W v L x)
      (𝓝[>] (0:ℝ)) (𝓝 (fee a 0 W v L x)) := by
  filter_upwards [delta_limit (a := a) (W := W) (v := v) (L := L)] with x hx
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (strip_int h L.h) (ae_of_all _ hx)
  · filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
    exact (delta_meas hd.le ..).aestronglyMeasurable
  · filter_upwards [(delta_norm ha hb L).filter_mono nhdsWithin_le_nhds] with δ hd
    exact ae_of_all _ (hd x)

lemma fee_bound (ha : 0 < a) (hb : Base W v h) (L : Form) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x, ‖fee a δ W v L x‖ ≤
      (region (a/2) ∅).indicator (fun _ => max (L.h-h) 0) x := by
  filter_upwards [window ha hb L, delta_norm ha hb L] with δ hw hn x
  by_cases hx : x ∈ region (a/2) ∅
  · rw [Set.indicator_of_mem hx, ← strip_integral]
    exact norm_integral_le_of_norm_le (strip_int ..) (ae_of_all _ (hn x))
  rw [Set.indicator_of_notMem hx]
  simp only [region_empty] at hx
  have e (l) : ¬ Hit a δ W v L x l := fun he => hx (hw _ _ he).1
  simp [fee,delta,e]

end

lemma fee_int (B : Basis d) (ha : 0 < a) (hb : Base W v h) (L : Form) :
    Integrable (fee a 0 W v L) (lam d) := by
  refine Integrable.mono' ?_ ?_ (ae_of_all _ (fee_bound ha hb L).self_of_nhds)
  · rw [integrable_indicator_iff (measurable_region ..)]
    exact integrableOn_const (lam_region_lt _ B (half_pos ha)).ne
  · refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ))
      (f := fun δ => if 0 < δ then fee a δ W v L else 0) ?_ ?_
    · intro δ; split
      · exact (fee_cont ‹_›).aestronglyMeasurable
      · exact aestronglyMeasurable_zero
    · apply (withDensity_absolutelyContinuous ..).ae_le
      filter_upwards [fee_limit ha hb L] with x hx
      apply hx.congr'
      filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
      simp [hd]

theorem int_limit (B : Basis d) (ha : 0 < a) (hb : Base W v h) (L : Form) (hT : 0 < T) :
    Tendsto (fun δ => ∫ x, fee a δ W v L x ∂B.nu T)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, fee a 0 W v L x ∂B.nu T)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    ((region (a/2) ∅).indicator (fun _ => max (L.h-h) 0))
    ?_ ?_ ?_ ((B.ac _ hT).ae_le (fee_limit ha hb L))
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    exact (fee_cont hd).aestronglyMeasurable
  · filter_upwards [(fee_bound ha hb L).filter_mono nhdsWithin_le_nhds]
    exact fun _ hn => ae_of_all _ hn
  · refine integrable_bounded 0 (L.h-h)
      (measurable_const.indicator (measurable_region ..)) ?_ ?_
    · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (half_pos ha))]
        with x hx
      simp [hx.not_gt]
    · intro x
      by_cases hx : x ∈ region (a/2) ∅
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (le_max_right ..)]
        simp
      · rw [Set.indicator_of_notMem hx]
        simp

end Peak

/-! ## Scales and limit -/

structure Scale (d : Type) where
  T : ℝ
  δ : ℝ
  sites : Finset (Site d)
  tpos : 0 < T
  dpos : 0 < δ

namespace Scale

def fixPos (x : ℝ) := if 0 < x then x else 1

theorem fixPos_pos (x : ℝ) : 0 < fixPos x := by unfold fixPos; split <;> simp [*]

theorem fixPos_id {x : ℝ} (hx : 0 < x) : fixPos x = x := _root_.ite_eq_left hx

def of (T δ : ℝ) (k : Finset (Site d)) : Scale d :=
  ⟨fixPos T, fixPos δ, k, fixPos_pos _, fixPos_pos _⟩

end Scale

def fine : Filter (Scale d) :=
  map (fun p => Scale.of p.1 p.2.1 p.2.2)
    (atTop.curry ((𝓝[>] (0 : ℝ)).curry atTop))

omit [Fintype d] in section


theorem fine_iff {p : Scale d → Prop} :
    (∀ᶠ s in fine, p s) ↔ ∀ᶠ T in atTop, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ k in atTop, p (Scale.of T δ k) := Iff.rfl

theorem fine_site (x : Site d) : ∀ᶠ s in fine, x ∈ s.sites := by
  rw [fine_iff]
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    (eventually_ge_atTop {x}).mono fun _ hk => hk (Finset.mem_singleton_self x)

instance : (fine (d := d)).NeBot := by
  rw [Filter.neBot_iff]
  intro hf
  have h : ∀ᶠ _ in fine (d := d), False := by rw [hf]; simp
  obtain ⟨_,h⟩ := (fine_iff.mp h).exists
  obtain ⟨_,h⟩ := h.exists
  exact h.exists.choose_spec

theorem fine_scales {p : ℝ → ℝ → Prop}
    (h : ∀ᶠ T in atTop, ∀ᶠ δ in 𝓝[>] (0 : ℝ), p T δ) :
    ∀ᶠ s in fine (d := d), p s.T s.δ := by
  rw [fine_iff]
  filter_upwards [h, eventually_gt_atTop 0] with T h ht
  filter_upwards [h, self_mem_nhdsWithin] with δ h hd
  filter_upwards with k
  simpa only [Scale.of, Scale.fixPos_id ht, Scale.fixPos_id hd]

theorem fine_T : Tendsto Scale.T (fine (d := d)) atTop :=
  tendsto_def.2 fun s h => fine_scales (d := d) (p := fun T _ => T ∈ s)
    ((eventually_mem_set.mpr h).mono fun _ hx => Eventually.of_forall fun _ => hx)

theorem fine_δ : Tendsto Scale.δ (fine (d := d)) (𝓝[>] 0) :=
  tendsto_def.2 fun s h => fine_scales (d := d) (p := fun _ δ => δ ∈ s) (Eventually.of_forall fun _ => h)

end

def factor (s : Scale d) := s.δ^2 * factorC d

theorem factor_pos (B : Basis d) (s : Scale d) : 0 < factor s :=
  mul_pos (pow_pos s.dpos _) B.pos

def bill (B : Basis d) (a : ℝ) (s : Scale d) (W : Chart d J) :=
  rate B a s.T s.δ W / factor s

omit [Fintype d] in
theorem fine_limit {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {b : ℝ}
    (hf : ∀ T : ℝ, 0 < T → Tendsto (f T) (𝓝[>] 0) (𝓝 (g T)))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun s => f s.T s.δ) (fine (d := d)) (𝓝 b) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨u,hu,ho,hb⟩ := mem_nhds_iff.mp hs
  refine fine_scales (d := d) (p := fun T δ => f T δ ∈ s) ?_
  filter_upwards [hg.eventually (ho.eventually_mem hb), eventually_gt_atTop 0] with T h ht
  exact (hf T ht).eventually (mem_of_superset (ho.mem_nhds h) hu)

def due (a : ℝ) (W : Chart d J) (v : Vec J) (L : Form) :=
  ∫ x, Peak.fee a 0 W v L x ∂lam d

theorem bill_limit (B : Basis d) (ha : 0 < a)
    {W : Chart d J} {v : Vec J} {h : ℝ} (hb : Peak.Base W v h) (L : Form) :
    Tendsto (fun s => bill B a s (insert (v,.mark L) W) - bill B a s W)
      fine (𝓝 (due a W v L)) := by
  let V := insert (v,.mark L) W
  have hlim : Tendsto
      (fun s : Scale d => (rate B a s.T s.δ V - rate B a s.T s.δ W)/s.δ^2)
      fine (𝓝 (factorC d * due a W v L)) := by
    refine fine_limit (f := fun T δ => (rate B a T δ V - rate B a T δ W)/δ^2)
      ?_ (B.converge _ (Peak.fee_int B ha hb L))
    intro T ht
    apply (Peak.int_limit B ha hb L ht).congr'
    filter_upwards [integrable_top B ha T V, integrable_top B ha T W,self_mem_nhdsWithin]
      with δ hv hw hd
    unfold rate
    simp_rw [Peak.fee_eq hd]
    rw [integral_div, integral_sub hv hw]
  replace hlim := hlim.div_const (factorC d)
  rw [mul_div_cancel_left₀ _ B.pos.ne'] at hlim
  apply hlim.congr
  intro s
  unfold bill factor
  rw [← sub_div, div_div]

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
