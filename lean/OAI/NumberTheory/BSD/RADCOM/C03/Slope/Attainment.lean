module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv

/-!
# Greatest and least optimizers

Given closedness and rank completeness on intervals. We prove attainment
first at differentiability points, then everywhere by monotone limits.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology DistRank

lemma hasDerivAt_of_sides {f : ℝ → ℝ} {t v : ℝ}
    (hl : HasDerivWithinAt f v (Iio t) t)
    (hr : HasDerivWithinAt f v (Ioi t) t) :
    HasDerivAt f v t := by
  have := hasDerivWithinAt_iff_tendsto_slope.mp (hl.union hr)
  rw [hasDerivAt_iff_tendsto_slope]
  rwa [Iio_union_Ioi, sdiff_eq, inter_self] at this

lemma countable_not_diff {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) :
    {x | ¬ DifferentiableAt ℝ f x}.Countable := by
  let a x := derivWithin f (Iio x) x
  let b x := derivWithin f (Ioi x) x
  have hi (x : ℝ) : x ∈ interior (univ : Set ℝ) := by simp
  have disj {x y} (hxy : x < y) : Disjoint (Ioo (a x) (b x)) (Ioo (a y) (b y)) := by
    refine disjoint_left.mpr fun z hz hz' ↦ hz.2.not_ge ?_
    exact (h.rightDeriv_le_slope_of_mem_interior (hi x) trivial hxy).trans
      ((h.slope_le_leftDeriv_of_mem_interior trivial (hi y) hxy).trans hz'.1.le)
  apply PairwiseDisjoint.countable_of_isOpen (s := fun x ↦ Ioo (a x) (b x))
  · intro x _ y _ ne
    rcases ne.lt_or_gt with l | g
    · exact disj l
    · exact (disj g).symm
  · exact fun _ _ ↦ isOpen_Ioo
  · intro x hx
    refine nonempty_Ioo.mpr ((h.leftDeriv_le_rightDeriv_of_mem_interior (hi x)).lt_of_ne fun he ↦ ?_)
    have hl := h.hasDerivWithinAt_leftDeriv_of_mem_interior (hi x)
    rw [he] at hl
    exact hx (hasDerivAt_of_sides hl
      (h.hasDerivWithinAt_rightDeriv_of_mem_interior (hi x))).differentiableAt

open MeasureTheory in
lemma dense_diff {f : ℝ → ℝ} (h : ConvexOn ℝ univ f) :
    Dense {x | DifferentiableAt ℝ f x} :=
  Measure.dense_of_ae (μ := volume) (ae_iff.mpr ((countable_not_diff h).measure_zero volume))

lemma tendsto_second_diff {f : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    Tendsto (fun a ↦ (f (t+a) + f (t-a) - 2*f t) / a) (𝓝[>] 0) (𝓝 0) := by
  have hs := hd.hasDerivAt.tendsto_slope_zero
  have hn : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[<] 0) := by simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  have h := (hs.mono_left (nhdsGT_le_nhdsNE _)).sub ((hs.mono_left (nhdsLT_le_nhdsNE _)).comp hn)
  rw [sub_self] at h
  refine h.congr fun a ↦ ?_
  simp only [Function.comp_apply, inv_neg, smul_eq_mul, sub_eq_add_neg]
  ring

lemma exists_small_second_diff {f : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ f t) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ f (t+a) + f (t-a) - 2*f t < a * ε :=
  let ⟨a, he, hp⟩ := (((tendsto_second_diff hd).eventually (gt_mem_nhds hε)).and
    (eventually_mem_nhdsWithin)).exists
  ⟨a, hp, (div_lt_iff₀' hp).mp he⟩

namespace Deg

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable {D : Deg L ℝ} {x y : L} {s t : ℝ}

lemma Feasible.exists_seq_score_tendsto (h : D.Feasible) (t : ℝ) :
    ∃ u : ℕ → L, (∀ n, D.Reg (u n)) ∧ Tendsto (fun n ↦ D.score t (u n)) atTop (𝓝 (D.H t)) := by
  have ne : (D.score t '' {x | D.Reg x}).Nonempty := Nonempty.image _ h.nonempty
  have bd : BddAbove (D.score t '' {x | D.Reg x}) := by
    refine ⟨D.H t, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact h.score_le_H t hz
  obtain ⟨v, _, hv, hv'⟩ := exists_seq_tendsto_sSup ne bd
  choose u hu eq using hv'
  exact ⟨u, hu, hv.congr fun n ↦ (eq n).symm⟩

lemma Sortable.stable (h : D.Sortable) (hd : DifferentiableAt ℝ D.H t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y⦄, D.Reg x → D.Reg y →
      D.H t - D.score t x ≤ δ → D.H t - D.score t y ≤ δ → d1 x y < ε := by
  obtain ⟨a, ha, hlt⟩ := exists_small_second_diff hd (half_pos hε)
  refine ⟨a * ε / 4, by positivity, fun x y hx hy h1 h2 ↦ (mul_lt_mul_iff_right₀ ha).mp ?_⟩
  linear_combination h.d1_le hx hy t a + hlt + h1 + h2

lemma Sortable.opt_unique [Strict L] (h : D.Sortable) (hd : DifferentiableAt ℝ D.H t)
    (hx : D.Opt t x) (hy : D.Opt t y) : x = y := by
  refine d1_eq_zero.mp ((le_of_forall_gt_imp_ge_of_dense ?_).antisymm (d1_nonneg ..))
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h.stable hd hε
  exact (hs hx.1 hy.1 (by simpa [hx.2] using hδ.le) (by simpa [hy.2] using hδ.le)).le

variable [MetricSpace L] [DistRank L] [IicComplete L]

namespace ClosedLaw
variable (h : D.ClosedLaw)
include h

private lemma exists_opt_diff (hd : DifferentiableAt ℝ D.H t) : ∃ x, D.Opt t x := by
  obtain ⟨u, hu, tu⟩ := h.exists_seq_score_tendsto t
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hs⟩ := h.stable hd hε
    have he : ∀ᶠ n in atTop, D.H t - D.score t (u n) ≤ δ := by
      have td := (tendsto_const_nhds (x := D.H t)).sub tu
      rw [sub_self] at td
      exact td.eventually (ge_mem_nhds hδ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    exact ⟨N, fun m hm n hn ↦ by rw [DistRank.eq]; exact hs (hu m) (hu n) (hN m hm) (hN n hn)⟩
  obtain ⟨b, hb⟩ := h.host
  obtain ⟨x, tx⟩ := IicComplete.cauchy_tendsto hc (Eventually.of_forall fun n ↦ hb (hu n))
  exact ⟨x, h.opt_limit tx tendsto_const_nhds (Eventually.of_forall hu) tu⟩

private lemma hi_spec (t : ℝ) :
    D.Opt t (D.hi t) ∧
    (∀ y, D.Opt t y → y ≤ D.hi t) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] t, ∀ y, D.Opt s y → dist y (D.hi t) < ε) := by
  obtain ⟨s, hs, hsd, ts⟩ := (dense_diff h.convexOn_H).exists_seq_strictMono_tendsto t
  choose u hu using fun n ↦ h.exists_opt_diff (hsd n).2
  have mono : Antitone u := antitone_iff_forall_lt.mpr fun _ _ l ↦
    h.opt_le (hu _) (hu _) (hs l)
  obtain ⟨x, tx⟩ := IicComplete.antitone mono
  have hx : D.Opt t x := h.isClosed_opt.mem_of_tendsto
    (ts.prodMk_nhds tx) (Eventually.of_forall hu)
  have hi (y) (hy : D.Opt t y) : y ≤ x :=
    ge_of_tendsto' tx fun n ↦ h.opt_le (hu n) hy (hsd n).1
  have he : D.Opt t (D.hi t) ∧ ∀ y, D.Opt t y → len y ≤ len (D.hi t) := by
    apply Classical.epsilon_spec (p := fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x)
    exact ⟨x, hx, fun y hy ↦ len_mono (hi y hy)⟩
  have eq : D.hi t = x :=
    eq_of_len_eq (hi _ he.1) ((len_mono (hi _ he.1)).antisymm (he.2 x hx))
  rw [eq]
  refine ⟨hx, hi, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp tx ε hε).exists
  rw [eventually_nhdsWithin_iff]
  filter_upwards [lt_mem_nhds (show s n < t from (hsd n).1)] with r hr hrt y hy
  rw [dist_comm] at hn ⊢
  exact (dist_mono_left (h.opt_le hy hx hrt) (h.opt_le (hu n) hy hr)).trans_lt hn

private lemma lo_spec (t : ℝ) :
    D.Opt t (D.lo t) ∧
    (∀ y, D.Opt t y → D.lo t ≤ y) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] t, ∀ y, D.Opt s y → dist y (D.lo t) < ε) := by
  obtain ⟨s, hs, hsd, ts⟩ := (dense_diff h.convexOn_H).exists_seq_strictAnti_tendsto t
  choose u hu using fun n ↦ h.exists_opt_diff (hsd n).2
  have mono : Monotone u := monotone_iff_forall_lt.mpr fun _ _ l ↦
    h.opt_le (hu _) (hu _) (hs l)
  obtain ⟨b, hb⟩ := h.host
  have bd : BddAbove (range u) := ⟨b, by rintro _ ⟨n, rfl⟩; exact hb (hu n).1⟩
  obtain ⟨x, tx⟩ := IicComplete.monotone mono bd
  have hx : D.Opt t x := h.isClosed_opt.mem_of_tendsto
    (ts.prodMk_nhds tx) (Eventually.of_forall hu)
  have lo (y) (hy : D.Opt t y) : x ≤ y :=
    le_of_tendsto' tx fun n ↦ h.opt_le hy (hu n) (hsd n).1
  have he : D.Opt t (D.lo t) ∧ ∀ y, D.Opt t y → len (D.lo t) ≤ len y := by
    apply Classical.epsilon_spec (p := fun x ↦ D.Opt t x ∧ ∀ y, D.Opt t y → len x ≤ len y)
    exact ⟨x, hx, fun y hy ↦ len_mono (lo y hy)⟩
  have eq : D.lo t = x :=
    (eq_of_len_eq (lo _ he.1) ((len_mono (lo _ he.1)).antisymm (he.2 x hx))).symm
  rw [eq]
  refine ⟨hx, lo, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp tx ε hε).exists
  rw [eventually_nhdsWithin_iff]
  filter_upwards [gt_mem_nhds (show t < s n from (hsd n).1)] with r hr hrt y hy
  exact (dist_mono_right (h.opt_le hy (hu n) hr) (h.opt_le hx hy hrt)).trans_lt hn

lemma hi_opt (t : ℝ) : D.Opt t (D.hi t) := (h.hi_spec t).1
lemma lo_opt (t : ℝ) : D.Opt t (D.lo t) := (h.lo_spec t).1
lemma hi_reg (t : ℝ) : D.Reg (D.hi t) := (h.hi_opt t).1
lemma lo_reg (t : ℝ) : D.Reg (D.lo t) := (h.lo_opt t).1

lemma le_hi (hx : D.Opt t x) : x ≤ D.hi t := (h.hi_spec t).2.1 x hx
lemma lo_le (hx : D.Opt t x) : D.lo t ≤ x := (h.lo_spec t).2.1 x hx
lemma lo_le_hi (t : ℝ) : D.lo t ≤ D.hi t := h.lo_le (h.hi_opt t)
lemma lo_hi (hst : s < t) : D.hi t ≤ D.lo s := h.opt_le (h.lo_opt s) (h.hi_opt t) hst

lemma antitone_hi : Antitone D.hi :=
  antitone_iff_forall_lt.mpr fun _ _ hst ↦ (h.lo_hi hst).trans (h.lo_le_hi _)
lemma antitone_lo : Antitone D.lo :=
  antitone_iff_forall_lt.mpr fun _ _ hst ↦ (h.lo_le_hi _).trans (h.lo_hi hst)

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma opt_left (tz : Tendsto z l (𝓝[<] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.hi t)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ ((tz.eventually ((h.hi_spec t).2.2 ε hε)).and hp).mono
    fun _ h ↦ h.1 _ h.2

lemma opt_right (tz : Tendsto z l (𝓝[>] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.lo t)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ ((tz.eventually ((h.lo_spec t).2.2 ε hε)).and hp).mono
    fun _ h ↦ h.1 _ h.2

lemma hi_left (t : ℝ) : Tendsto D.hi (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.opt_left tendsto_id (Eventually.of_forall h.hi_opt)
lemma hi_right (t : ℝ) : Tendsto D.hi (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.opt_right tendsto_id (Eventually.of_forall h.hi_opt)
lemma lo_left (t : ℝ) : Tendsto D.lo (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.opt_left tendsto_id (Eventually.of_forall h.lo_opt)
lemma lo_right (t : ℝ) : Tendsto D.lo (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.opt_right tendsto_id (Eventually.of_forall h.lo_opt)

lemma secant_bounds (hst : s < t) :
    len (D.hi t) ≤ (D.H s - D.H t)/(t-s) ∧ (D.H s - D.H t)/(t-s) ≤ len (D.lo s) := by
  rw [le_div_iff₀' (sub_pos.mpr hst), div_le_iff₀' (sub_pos.mpr hst)]
  constructor
  · linear_combination h.tangent_of_opt (h.hi_opt t) s
  · linear_combination h.tangent_of_opt (h.lo_opt s) t

lemma H_secant_left (t : ℝ) :
    Tendsto (fun s ↦ (D.H s - D.H t)/(t-s)) (𝓝[<] t) (𝓝 (len (D.hi t))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.lo_left t).len
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).1
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).2

lemma H_secant_right (t : ℝ) :
    Tendsto (fun s ↦ (D.H t - D.H s)/(s-t)) (𝓝[>] t) (𝓝 (len (D.lo t))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.hi_right t).len tendsto_const_nhds
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).1
  · exact eventually_mem_nhdsWithin.mono fun _ hst ↦ (h.secant_bounds hst).2

lemma hasDerivWithinAt_H_left (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.hi t)) (Iio t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono t sdiff_subset)
  exact (h.H_secant_left t).neg.congr fun s ↦ by rw [slope_def_field, ← div_neg, neg_sub]

lemma hasDerivWithinAt_H_right (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.lo t)) (Ioi t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono t sdiff_subset)
  exact (h.H_secant_right t).neg.congr fun s ↦ by rw [slope_def_field, ← neg_div, neg_sub]

lemma differentiableAt_H_iff : DifferentiableAt ℝ D.H t ↔ D.hi t = D.lo t := by
  refine ⟨fun hd ↦ h.opt_unique hd (h.hi_opt t) (h.lo_opt t), fun he ↦ ?_⟩
  have hl := h.hasDerivWithinAt_H_left t
  rw [he] at hl
  exact (hasDerivAt_of_sides hl (h.hasDerivWithinAt_H_right t)).differentiableAt

lemma hasDerivAt_H (hd : DifferentiableAt ℝ D.H t) (hx : D.Opt t x) :
    HasDerivAt D.H (-len x) t := by
  have hl := h.hasDerivWithinAt_H_left t
  have hr := h.hasDerivWithinAt_H_right t
  rw [h.opt_unique hd (h.hi_opt t) hx] at hl
  rw [h.opt_unique hd (h.lo_opt t) hx] at hr
  exact hasDerivAt_of_sides hl hr

end ClosedLaw

namespace Good
variable (h : D.Good)
include h

lemma hi_opt (t : ℝ) : D.Opt t (D.hi t) :=
  h.closedLaw.hi_opt t

lemma lo_opt (t : ℝ) : D.Opt t (D.lo t) :=
  h.closedLaw.lo_opt t

lemma hi_reg (t : ℝ) : D.Reg (D.hi t) :=
  h.closedLaw.hi_reg t

lemma lo_reg (t : ℝ) : D.Reg (D.lo t) :=
  h.closedLaw.lo_reg t

lemma le_hi (hx : D.Opt t x) : x ≤ D.hi t :=
  h.closedLaw.le_hi hx

lemma lo_le (hx : D.Opt t x) : D.lo t ≤ x :=
  h.closedLaw.lo_le hx

lemma lo_le_hi (t : ℝ) : D.lo t ≤ D.hi t :=
  h.closedLaw.lo_le_hi t

lemma lo_hi (hst : s < t) : D.hi t ≤ D.lo s :=
  h.closedLaw.lo_hi hst

lemma antitone_hi : Antitone D.hi :=
  h.closedLaw.antitone_hi

lemma antitone_lo : Antitone D.lo :=
  h.closedLaw.antitone_lo

variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma opt_left (tz : Tendsto z l (𝓝[<] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.hi t)) :=
  h.closedLaw.opt_left tz hp

lemma opt_right (tz : Tendsto z l (𝓝[>] t)) (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 (D.lo t)) :=
  h.closedLaw.opt_right tz hp

lemma hi_left (t : ℝ) : Tendsto D.hi (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.closedLaw.hi_left t

lemma hi_right (t : ℝ) : Tendsto D.hi (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.closedLaw.hi_right t

lemma lo_left (t : ℝ) : Tendsto D.lo (𝓝[<] t) (𝓝 (D.hi t)) :=
  h.closedLaw.lo_left t

lemma lo_right (t : ℝ) : Tendsto D.lo (𝓝[>] t) (𝓝 (D.lo t)) :=
  h.closedLaw.lo_right t

lemma secant_bounds (hst : s < t) :
    len (D.hi t) ≤ (D.H s - D.H t)/(t-s) ∧ (D.H s - D.H t)/(t-s) ≤ len (D.lo s) :=
  h.closedLaw.secant_bounds hst

lemma H_secant_left (t : ℝ) :
    Tendsto (fun s ↦ (D.H s - D.H t)/(t-s)) (𝓝[<] t) (𝓝 (len (D.hi t))) :=
  h.closedLaw.H_secant_left t

lemma H_secant_right (t : ℝ) :
    Tendsto (fun s ↦ (D.H t - D.H s)/(s-t)) (𝓝[>] t) (𝓝 (len (D.lo t))) :=
  h.closedLaw.H_secant_right t

lemma hasDerivWithinAt_H_left (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.hi t)) (Iio t) t :=
  h.closedLaw.hasDerivWithinAt_H_left t

lemma hasDerivWithinAt_H_right (t : ℝ) :
    HasDerivWithinAt D.H (-len (D.lo t)) (Ioi t) t :=
  h.closedLaw.hasDerivWithinAt_H_right t

lemma differentiableAt_H_iff : DifferentiableAt ℝ D.H t ↔ D.hi t = D.lo t :=
  h.closedLaw.differentiableAt_H_iff

lemma hasDerivAt_H (hd : DifferentiableAt ℝ D.H t) (hx : D.Opt t x) :
    HasDerivAt D.H (-len x) t :=
  h.closedLaw.hasDerivAt_H hd hx

end Good
end Deg
end OAI.NumberTheory.BSD.RADCOM
