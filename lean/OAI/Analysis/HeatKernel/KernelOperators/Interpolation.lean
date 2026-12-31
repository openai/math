module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Interpolation used in the Leray bound

The operators we need to estimate are regularized at a positive time. Thus it suffices
to get estimates for continuous outputs (in the target Lp a priori).

Assuming L² contractivity and an L∞ → BMO estimate (here deduced from a simple
off-diagonal estimate), we prove a good-λ inequality between **square tails**
`tail μ u t = ∫ {‖u‖ > t}, ‖u‖²`. Its proof only needs the Vitali lemma. Then we
obtain the Lp estimate, p > 2, by layer cake.
-/

namespace OAI.Analysis

public noncomputable section

open _root_.MeasureTheory Metric Filter Set
open scoped ENNReal Topology

namespace HeatKernel.KernelOperators.Interpolation

variable {E X : Type*} [NormedAddCommGroup E] [MeasurableSpace X]
variable {μ : Measure X} {u v : X → E} {t : ℝ}

def cut (t : ℝ) (x : E) : ℝ :=
  if t < ‖x‖ then ‖x‖ ^ 2 else 0

def tail (μ : Measure X) (u : X → E) (t : ℝ) : ℝ :=
  ∫ y, cut t (u y) ∂μ

lemma cut_nonneg (t : ℝ) (x : E) : 0 ≤ cut t x := by
  unfold cut; split <;> positivity

lemma cut_le (t : ℝ) (x : E) : cut t x ≤ ‖x‖ ^ 2 := by
  unfold cut; split
  · exact le_rfl
  · positivity

lemma cut_meas {g : X → ℝ} (hg : AEMeasurable g μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun y => cut (g y) (u y)) μ := by
  have hm := (hu.norm.pow 2).indicator₀ (nullMeasurableSet_lt hg hu.norm.aemeasurable)
  refine hm.congr (Eventually.of_forall fun y => ?_)
  simp only [indicator, mem_ofPred, Pi.pow_apply, cut]

lemma square (hu : MemLp u 2 μ) : Integrable (fun y => ‖u y‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (by simpa using hu) (by decide)

lemma cut_integrable (hu : MemLp u 2 μ) (t : ℝ) :
    Integrable (fun y => cut t (u y)) μ :=
  (square hu).mono' (cut_meas aemeasurable_const hu.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (Real.norm_of_nonneg (cut_nonneg ..)).trans_le (cut_le ..))

lemma cut_add (t : ℝ) (x y : E) : cut (2 * t) (x + y) ≤ 4 * (cut t x + ‖y‖ ^ 2) := by
  have hn := cut_nonneg t x
  rw [cut]
  split
  next ht =>
    rcases le_total ‖x‖ ‖y‖ with h | h
    · have he : ‖x + y‖ ≤ 2 * ‖y‖ := (norm_add_le ..).trans (by rw [two_mul]; gcongr)
      refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
      linarith only [hn]
    · have he : ‖x + y‖ ≤ 2 * ‖x‖ := (norm_add_le ..).trans (by rw [two_mul]; gcongr)
      refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
      rw [cut, ite_eq_left (by linarith only [ht, he])]
      linarith only [sq_nonneg ‖y‖]
  · positivity

lemma tail_add (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (t : ℝ) :
    tail μ (u + v) (2 * t) ≤ 4 * (tail μ u t + ∫ y, ‖v y‖ ^ 2 ∂μ) := by
  rw [tail, tail, ← integral_add (cut_integrable hu t) (square hv), ← integral_const_mul]
  exact integral_mono (cut_integrable (hu.add hv) _)
    (((cut_integrable hu t).add (square hv)).const_mul _) (fun _ => cut_add ..)

section Layer

variable {q c : ℝ}

lemma cut_layer (hq : 0 < q) (hc : 0 < c) (x : E) :
    IntegrableOn (fun t => t ^ (q - 1) * cut (c * t) x) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ (q - 1) * cut (c * t) x) = (c ^ q * q)⁻¹ * ‖x‖ ^ (q + 2) := by
  let r := ‖x‖ / c
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) hc.le
  have he : (fun t => t ^ (q - 1) * cut (c * t) x) =
      (Iio r).indicator (fun t => t ^ (q - 1) * ‖x‖ ^ 2) := by
    ext t
    simp only [cut, indicator, mem_Iio, r, lt_div_iff₀' hc, mul_ite, mul_zero]
  have hn : -1 < q - 1 := by linarith only [hq]
  rw [he]
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    refine Integrable.mul_const ?_ _
    exact (intervalIntegral.intervalIntegrable_rpow' hn).1.mono_set Ioo_subset_Ioc_self
  · rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl hn), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero,
      Real.div_rpow (norm_nonneg _) hc.le,
      Real.rpow_add_of_nonneg (norm_nonneg _) hq.le (by norm_num), Real.rpow_two]
    ring

lemma tail_layer [SFinite μ] (hq : 0 < q) (hc : 0 < c) (hu : AEStronglyMeasurable u μ)
    (hi : Integrable (fun y => ‖u y‖ ^ (q + 2)) μ) :
    IntegrableOn (fun t => t ^ (q - 1) * tail μ u (c * t)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), t ^ (q - 1) * tail μ u (c * t)) =
      (c ^ q * q)⁻¹ * ∫ y, ‖u y‖ ^ (q + 2) ∂μ := by
  have H : Integrable (Function.uncurry fun t y => t ^ (q - 1) * cut (c * t) (u y))
      ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff' ?_).mpr ⟨Eventually.of_forall (fun y => (cut_layer hq hc (u y)).1),
      (hi.const_mul ((c ^ q * q)⁻¹)).congr (Eventually.of_forall fun y => ?_)⟩
    · refine AEStronglyMeasurable.mul ?_ (cut_meas ?_ hu.comp_snd)
      · exact (measurable_fst.pow_const _).aestronglyMeasurable
      · exact aemeasurable_const.mul measurable_fst.aemeasurable
    · refine (cut_layer hq hc _).2.symm.trans (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (cut_nonneg ..))).symm
  simp_rw [tail, ← integral_const_mul]
  refine ⟨H.integral_prod_left, ?_⟩
  rw [integral_integral_swap H]
  simp_rw [(cut_layer hq hc _).2]

end Layer

/-- Compare global integrals by comparing local integrals; on the left overlaps allowed. -/
lemma cover_integral {ι : Type*} [Countable ι] (s t : ι → Set X)
    (ht : ∀ i, MeasurableSet (t i)) (hd : Pairwise (Function.onFun Disjoint t))
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hc : ∀ x ∉ ⋃ i, s i, f x = 0)
    (h : ∀ i, ∫ x in s i, f x ∂μ ≤ ∫ x in t i, g x ∂μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  refine le_trans ?_ (setIntegral_le_integral (s := ⋃ i, t i) hg (Eventually.of_forall hg0))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hc,
      ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg0),
      ofReal_integral_eq_lintegral_ofReal hf.restrict (Eventually.of_forall hf0),
      ofReal_integral_eq_lintegral_ofReal hg.restrict (Eventually.of_forall hg0),
      lintegral_iUnion ht hd]
  refine (lintegral_iUnion_le ..).trans (ENNReal.tsum_le_tsum fun i => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hf.restrict (Eventually.of_forall hf0),
      ← ofReal_integral_eq_lintegral_ofReal hg.restrict (Eventually.of_forall hg0)]
  exact ENNReal.ofReal_le_ofReal (h i)

section Vitali

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [BorelSpace X] [Measure.IsAddHaarMeasure μ]

def BMO (μ : Measure X) (u : X → E) (b : ℝ) : Prop :=
  ∀ x r, 0 < r → ∃ m : E,
    ∫ y in ball x r, ‖u y - m‖ ^ 2 ∂μ ≤ μ.real (ball x r) * b

omit [BorelSpace X] in
lemma vol_pos (μ : Measure X) [Measure.IsAddHaarMeasure μ] (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne

lemma vol_mul {a : ℝ} (ha : 0 < a) (x y : X) (r : ℝ) :
    μ.real (ball x (a * r)) = a ^ Module.finrank ℝ X * μ.real (ball y r) := by
  rw [measureReal_def, measureReal_def, μ.addHaar_ball_mul_of_pos x ha,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), μ.addHaar_ball_center y]

omit [BorelSpace X] in
/-- On a ball where average cut is small, large values can be charged to the oscillation. -/
lemma local_tail {θ : ℝ} (ht : 0 < t) (hθ : θ ≤ 1) (hu : MemLp u 2 μ)
    (hb : BMO μ u (θ * t ^ 2))
    (x : X) (r : ℝ) (hr : 0 < r)
    (hs : (∫ y in ball x r, cut t (u y) ∂μ) ≤ μ.real (ball x r) * t ^ 2) :
    (∫ y in ball x r, cut (8 * t) (u y) ∂μ) ≤ 4 * (μ.real (ball x r) * (θ * t ^ 2)) := by
  obtain ⟨m, hm⟩ := hb x r hr
  let ν := μ.restrict (ball x r)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let v : X → E := fun _ => m
  have hv : MemLp v 2 ν := memLp_const _
  have hν : MemLp u 2 ν := hu.restrict _
  have hvol := vol_pos μ x hr
  have hlow : cut (2 * t) m ≤ 8 * t ^ 2 := by
    have h := tail_add hν (hv.sub hν) t
    rw [add_sub_cancel, tail] at h
    simp only [v, ν, Pi.sub_apply, setIntegral_const, smul_eq_mul, norm_sub_rev m] at h
    apply le_of_mul_le_mul_left _ hvol
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hs hm) (by norm_num)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hθ
      (mul_nonneg hvol.le (sq_nonneg t))]
  have hz : cut (4 * t) m = 0 := by
    rw [cut, ite_eq_right]
    intro hh
    rw [cut, ite_eq_left (by linarith only [ht, hh])] at hlow
    linarith only [hlow, pow_lt_pow_left₀ hh (by positivity) (by decide : 2 ≠ 0), sq_nonneg t]
  have h := tail_add hv (hν.sub hv) (4 * t)
  rw [add_sub_cancel, show 2 * (4 * t) = 8 * t by ring,
      tail, tail, show (fun y => cut (4 * t) (v y)) = fun _ => 0 from funext fun _ => hz,
      integral_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hm (by norm_num))

/-- Stopping radii. -/
lemma stopping [Nontrivial X] (ht : 0 < t) (hu : MemLp u 2 μ) (hc : Continuous u) :
    ∃ R, ∀ x, t < ‖u x‖ → ∃ r, 0 < r ∧ r ≤ R ∧
      μ.real (ball x r) * t ^ 2 ≤ (∫ y in ball x r, cut t (u y) ∂μ) ∧
      (∫ y in ball x (4 * r), cut t (u y) ∂μ) ≤ μ.real (ball x (4 * r)) * t ^ 2 := by
  have hi := cut_integrable hu t
  have hlim : Tendsto
      (fun r : ℝ => r ^ Module.finrank ℝ X * μ.real (ball 0 1) * t ^ 2) atTop atTop :=
    ((tendsto_pow_atTop Module.finrank_pos.ne').atTop_mul_const
      (vol_pos μ _ one_pos)).atTop_mul_const (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_atTop (tail μ u t)))
  refine ⟨R, fun x hx => ?_⟩
  let S := {r | 0 < r ∧ μ.real (ball x r) * t ^ 2 ≤ ∫ y in ball x r, cut t (u y) ∂μ}
  have hbound : R ∈ upperBounds S := by
    rintro r ⟨hr, he⟩
    by_contra! h
    have hlt := hR r h.le
    rw [← vol_mul hr x, mul_one] at hlt
    exact hlt.not_ge (he.trans (setIntegral_le_integral hi
      (Eventually.of_forall fun _ => cut_nonneg ..)))
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp (hc.norm.continuousAt (Ioi_mem_nhds hx))
  have hsS : s ∈ S := by
    refine ⟨hs, ?_⟩
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      hi.integrableOn measurableSet_ball (fun y hy => ?_)
    have hy' : t < ‖u y‖ := hs' hy
    rw [cut, ite_eq_left hy']
    gcongr
  have hb : BddAbove S := ⟨R, hbound⟩
  have hhalf : sSup S / 4 < sSup S := by linarith only [hs, le_csSup hb hsS]
  obtain ⟨r, hr, hr'⟩ := exists_lt_of_lt_csSup ⟨s, hsS⟩ hhalf
  refine ⟨r, hr.1, hbound hr, hr.2, ?_⟩
  by_contra! h
  have hmem : 4 * r ∈ S := ⟨mul_pos (by norm_num) hr.1, h.le⟩
  linarith only [hr', le_csSup hb hmem]

lemma bmo_tail [Nontrivial X] {θ : ℝ} (ht : 0 < t) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1)
    (hu : MemLp u 2 μ) (hc : Continuous u) (hb : BMO μ u (θ * t ^ 2)) :
    tail μ u (8 * t) ≤ (4 * 4 ^ Module.finrank ℝ X) * θ * tail μ u t := by
  let K := (4 * 4 ^ Module.finrank ℝ X) * θ
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨R, hR⟩ := stopping ht hu hc
  let S : Set X := {x | t < ‖u x‖}
  choose! r hr hr' hsmall hlarge using hR
  obtain ⟨I, hI, hd, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id r R hr' 4 (by norm_num)
  have : Countable I := (hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x hx => ⟨x, mem_ball_self (hr x (hI hx))⟩)).to_subtype
  rw [tail, tail, ← integral_const_mul]
  refine cover_integral (fun x : I => ball (x : X) (4 * r x)) (fun x => ball (x : X) (r x))
    (fun _ => measurableSet_ball) (fun {x y} h => hd x.2 y.2 (h ∘ Subtype.ext))
    (cut_integrable hu _) ((cut_integrable hu t).const_mul K)
    (fun _ => cut_nonneg ..) (fun _ => mul_nonneg hK (cut_nonneg ..)) ?_ ?_
  · intro x hx
    rw [cut, ite_eq_right]
    intro h
    have hxS : t < ‖u x‖ := by linarith only [h, ht]
    obtain ⟨y, hy, hs⟩ := hcov x hxS
    exact hx (mem_iUnion.mpr ⟨⟨y, hy⟩, hs (mem_ball_self (hr x hxS))⟩)
  · intro x
    have hx := hI x.2
    rw [integral_const_mul]
    refine (local_tail ht hθ hu hb _ _ (mul_pos (by norm_num) (hr _ hx)) (hlarge _ hx)).trans ?_
    rw [vol_mul (by norm_num) _ (x : X)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsmall _ hx) hK)
    exact le_of_eq (by ring)

end Vitali

lemma truncate (hu : MemLp u 2 μ) (ht : 0 ≤ t) :
    ∃ v w, v + w = u ∧ MemLp v 2 μ ∧ MemLp w 2 μ ∧
      (∀ x, ‖v x‖ ≤ t) ∧ (∫ x, ‖w x‖ ^ 2 ∂μ) = tail μ u t := by
  let s := {x | t < ‖u x‖}
  have hs : NullMeasurableSet s μ :=
    nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.norm.aemeasurable
  have hi {S} (hS : NullMeasurableSet S μ) : MemLp (S.indicator u) 2 μ :=
    hu.mono (hu.aestronglyMeasurable.indicator₀ hS)
      (Eventually.of_forall fun _ => norm_indicator_le_norm_self ..)
  refine ⟨_, _, (add_comm ..).trans (indicator_self_add_compl s u), hi hs.compl, hi hs, ?_, ?_⟩
  · intro x
    by_cases h : t < ‖u x‖
    · simpa [s, h]
    · simpa [s, h] using le_of_not_gt h
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : t < ‖u x‖ <;> simp [cut, s, h]

lemma oscillation {s : Set X} (hs : MeasurableSet s) (hs' : μ s ≠ ∞)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (m : E)
    {a : ℝ} (h : ∀ x ∈ s, ‖u x - m‖ ≤ ‖v x‖ + a) :
    (∫ x in s, ‖u x - m‖ ^ 2 ∂μ) ≤
      2 * ((∫ x, ‖v x‖ ^ 2 ∂μ) + μ.real s * a ^ 2) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs'.lt_top⟩
  have hvi := square hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (setIntegral_le_integral (s := s) hvi (Eventually.of_forall fun _ => sq_nonneg _))
    le_rfl) (by norm_num))
  rw [← smul_eq_mul (a := μ.real s), ← setIntegral_const,
      ← integral_add hvi.restrict (integrable_const _), ← integral_const_mul]
  refine setIntegral_mono_on (square ((hu.restrict s).sub (memLp_const m)))
    ((hvi.restrict.add (integrable_const _)).const_mul _) hs (fun x hx => ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2).trans ?_
  linarith only [sq_nonneg (‖v x‖ - a)]

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [BorelSpace X] [Measure.IsAddHaarMeasure μ]
variable {F : Type*} [NormedAddCommGroup F]

/-- An additive L² contraction with continuous outputs and off-diagonal control. -/
structure Good (μ : Measure X) (T : (X → E) → (X → F)) (A : ℝ) : Prop where
  add {u v : X → E} : MemLp u 2 μ → MemLp v 2 μ → T (u + v) = T u + T v
  cont {u : X → E} : MemLp u 2 μ → Continuous (T u)
  mem {u : X → E} : MemLp u 2 μ → MemLp (T u) 2 μ
  bound {u : X → E} : MemLp u 2 μ → (∫ x, ‖T u x‖ ^ 2 ∂μ) ≤ ∫ x, ‖u x‖ ^ 2 ∂μ
  off {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) {u : X → E} (hu : MemLp u 2 μ)
      (hm : ∀ y, ‖u y‖ ≤ M) (x : X) (hz : ∀ y ∈ ball x (2 * r), u y = 0) :
    ∀ y ∈ ball x r, ‖T u y - T u x‖ ≤ A * M

variable {T : (X → E) → (X → F)} {A : ℝ}

lemma Good.bmo (h : Good μ T A) (hu : MemLp u 2 μ) {M : ℝ} (hm : ∀ y, ‖u y‖ ≤ M) :
    BMO μ (T u) (2 * (2 ^ Module.finrank ℝ X + A ^ 2) * M ^ 2) := by
  intro x r hr
  let s := ball x (2 * r)
  let v := s.indicator u
  let w := sᶜ.indicator u
  have hs : MeasurableSet s := measurableSet_ball
  have hv : MemLp v 2 μ := hu.indicator hs
  have hw : MemLp w 2 μ := hu.indicator hs.compl
  have he : T v + T w = T u := (h.add hv hw).symm.trans (congrArg T (indicator_self_add_compl s u))
  have ho := h.off hr ((norm_nonneg _).trans (hm x)) hw
    (fun y => (norm_indicator_le_norm_self ..).trans (hm y)) x
    (fun _ hy => indicator_of_notMem (not_not.mpr hy) _)
  refine ⟨T w x, (oscillation measurableSet_ball measure_ball_lt_top.ne
    (h.mem hu) (h.mem hv) _ (a := A * M) ?_).trans ?_⟩
  · intro y hy
    rw [← he, Pi.add_apply, add_sub_assoc]
    exact (norm_add_le ..).trans (add_le_add le_rfl (ho y hy))
  · have hv' : (∫ y, ‖T v y‖ ^ 2 ∂μ) ≤ μ.real s * M ^ 2 := by
      refine (h.bound hv).trans ?_
      have hz : ∀ y ∉ s, ‖v y‖ ^ 2 = 0 := fun y hy => by simp [v, hy]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (square hv).restrict (integrableOn_const measure_ball_lt_top.ne)
        hs (fun y _ => pow_le_pow_left₀ (norm_nonneg _)
          ((norm_indicator_le_norm_self ..).trans (hm y)) _)
    refine (mul_le_mul_of_nonneg_left (add_le_add hv' le_rfl)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [vol_mul (by norm_num) x x]
    ring

variable [Nontrivial X]

lemma Good.lambda {θ δ D : ℝ}
    (hD : D = 16 * (4 * 4 ^ Module.finrank ℝ X))
    (hθ0 : 0 < θ) (hθ : θ ≤ 1) (hδ : 0 < δ)
    (he : 2 * (2 ^ Module.finrank ℝ X + A ^ 2) * δ ^ 2 = θ)
    (h : Good μ T A) (hu : MemLp u 2 μ) (ht : 0 < t) :
    tail μ (T u) (16 * t) ≤
      (D * θ) * tail μ (T u) (1 / 2 * t) + (D * θ + 4) * tail μ u (δ * t) := by
  obtain ⟨v, w, hvw, hv, hw, hm, hs⟩ := truncate hu (mul_pos hδ ht).le
  have hsum : T v + T w = T u := (h.add hv hw).symm.trans (congrArg T hvw)
  have hb := h.bmo hv hm
  rw [mul_pow, ← mul_assoc, he] at hb
  have hws := (h.bound hw).trans_eq hs
  have hvt : tail μ (T v) t ≤ 4 * (tail μ (T u) (1 / 2 * t) + tail μ u (δ * t)) := by
    have hl := tail_add (h.mem hu) (h.mem hw).neg (1 / 2 * t)
    have hdiff : T u + - T w = T v := by rw [← hsum, add_neg_cancel_right]
    simp only [hdiff, show 2 * (1 / 2 * t) = t by ring, Pi.neg_apply, norm_neg] at hl
    exact hl.trans (by gcongr)
  have hl := tail_add (h.mem hv) (h.mem hw) (8 * t)
  rw [hsum, show 2 * (8 * t) = 16 * t by ring] at hl
  have hv' := (bmo_tail ht hθ0.le hθ (h.mem hv) (h.cont hv) hb).trans
    (mul_le_mul_of_nonneg_left hvt (by positivity))
  refine hl.trans ((mul_le_mul_of_nonneg_left (add_le_add hv' hws)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_)
  rw [hD]
  ring

lemma power_bound (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    (A : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : (X → E) → (X → F)}, Good μ T A →
      ∀ {u}, MemLp u 2 μ →
        Integrable (fun x => ‖u x‖ ^ (q + 2)) μ →
        Integrable (fun x => ‖T u x‖ ^ (q + 2)) μ →
        (∫ x, ‖T u x‖ ^ (q + 2) ∂μ) ≤ C * ∫ x, ‖u x‖ ^ (q + 2) ∂μ := by
  let B : ℝ := 2 * (2 ^ Module.finrank ℝ X + A ^ 2)
  let D : ℝ := 16 * (4 * 4 ^ Module.finrank ℝ X)
  let k (c : ℝ) := (c ^ q * q)⁻¹
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hk (c : ℝ) (hc : 0 < c) : 0 < k c := by unfold k; positivity
  obtain ⟨θ, hθ0, hθ⟩ := exists_between
    (lt_min zero_lt_one (div_pos (hk 16 (by norm_num)) (mul_pos hD (hk (1 / 2) (by norm_num)))))
  let δ := Real.sqrt (θ / B)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : B * δ ^ 2 = θ := by unfold δ; rw [Real.sq_sqrt (by positivity)]; field_simp
  rw [lt_min_iff, lt_div_iff₀ (mul_pos hD (hk _ (by norm_num)))] at hθ
  have hp : 0 < k 16 - D * θ * k (1 / 2) := by
    rw [sub_pos, mul_comm D θ, mul_assoc]
    exact hθ.2
  refine ⟨((D * θ + 4) * k δ) / (k 16 - D * θ * k (1 / 2)),
    div_pos (mul_pos (by positivity) (hk δ hδ)) hp, ?_⟩
  intro T h u hu hi hi'
  have l := tail_layer hq (by norm_num : (0 : ℝ) < 16) (h.mem hu).aestronglyMeasurable hi'
  have r := tail_layer hq (by norm_num : (0 : ℝ) < 1 / 2) (h.mem hu).aestronglyMeasurable hi'
  have s := tail_layer hq hδ hu.aestronglyMeasurable hi
  rw [div_mul_eq_mul_div, le_div_iff₀' hp, sub_mul, sub_le_iff_le_add',
      mul_assoc (D * θ), mul_assoc (D * θ + 4)]
  unfold k
  rw [← l.2, ← r.2, ← s.2, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (r.1.const_mul _) (s.1.const_mul _)]
  refine setIntegral_mono_on l.1 ((r.1.const_mul _).add (s.1.const_mul _))
    measurableSet_Ioi (fun t ht => ?_)
  rw [mul_left_comm (D * θ), mul_left_comm (D * θ + 4), ← mul_add]
  exact mul_le_mul_of_nonneg_left (h.lambda rfl hθ0 hθ.1.le hδ he hu ht)
    (Real.rpow_nonneg (le_of_lt ht) _)

/-- Lp interpolation, uniform over operators satisfying `Good` with the same constant.
The output must be known to belong to Lp; this is convenient for regularized operators. -/
theorem estimate (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    (A : ℝ) {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : (X → E) → (X → F)}, Good μ T A →
      ∀ {u}, MemLp u 2 μ → MemLp u p μ → MemLp (T u) p μ →
        eLpNorm (T u) p μ ≤ ENNReal.ofReal C * eLpNorm u p μ := by
  have hp0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hp).ne'
  obtain ⟨B, hB, hb⟩ : ∃ B : ℝ, 0 < B ∧ ∀ {T : (X → E) → (X → F)}, Good μ T A →
      ∀ {u}, MemLp u 2 μ → MemLp u p μ → MemLp (T u) p μ →
        (∫ x, ‖T u x‖ ^ p.toReal ∂μ) ≤ B * ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
    rcases hp.eq_or_lt with rfl | hl
    · refine ⟨1, zero_lt_one, fun {T} h _ hu _ _ => ?_⟩
      simpa using h.bound hu
    · have hl' : 2 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp').mpr hl
      obtain ⟨B, hB, hb⟩ := power_bound μ E F A (sub_pos.mpr hl')
      rw [sub_add_cancel] at hb
      exact ⟨B, hB, fun h _ hu hi hj => hb h hu
        (hi.integrable_norm_rpow hp0 hp') (hj.integrable_norm_rpow hp0 hp')⟩
  refine ⟨B ^ p.toReal⁻¹, by positivity, ?_⟩
  intro T h u hu hi hj
  rw [hi.eLpNorm_eq_integral_rpow_norm hp0 hp', hj.eLpNorm_eq_integral_rpow_norm hp0 hp',
      ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hB.le (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
    (hb h hu hi hj) (by positivity))

end HeatKernel.KernelOperators.Interpolation

end

end OAI.Analysis
