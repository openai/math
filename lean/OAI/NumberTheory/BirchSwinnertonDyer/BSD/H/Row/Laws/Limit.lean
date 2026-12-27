module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Laws.Kernel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Moments
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Swap

/-!
# Limiting law and transposition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Filter Topology MeasureTheory

/-! ## Weak passage under uniform exponential moment bounds -/

namespace BSD.H.Row.Laws

variable {s d : ℝ}

private lemma mild_call (s) : Ad.Mild (fun x => |x|^2) (call s) := by
  refine .square (by fun_prop) 0 (exp s) (fun x => ?_)
  rw [abs_of_nonneg (call_nonneg ..),zero_add,abs_abs]
  have u := add_one_le_exp (call s x)
  rw [exp_call] at u
  rcases le_max_iff.mp u with h|h
  · exact le_trans (by linarith : call s x ≤ 0) (by positivity)
  · linarith

private lemma sq_chip (d) : (fun x => chip d x ^ 2) = chip (d/2) := by
  funext x
  rw [chip,chip,← Real.rpow_mul_natCast (abs_nonneg _)]
  simp [div_eq_mul_inv,mul_comm]

private lemma sq_abs' : (fun x => |x|^2) = chip (1/2) := by simpa using sq_chip 1

variable {ι : Type*}

/-- Along t → ∞, some μ. Uniform moments eventually (one order at a
time) imply convergence of all moments and integrated positive tails.
We state directly with `coupon` for the latter: its integral converges
to the integral of `call`. -/
theorem passage (l : Ultrafilter ι) {t : ι → ℝ} (ht : Tendsto t l atTop)
    (μ : ι → ProbabilityMeasure ℝ)
    (mom : ∀ d, 0 < d → ∃ B, ∀ᶠ i in l, Integrable (chip d) (μ i) ∧ (∫ x, chip d x ∂μ i) ≤ B) :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ d, 0 < d → Integrable (chip d) ν ∧
        Tendsto (fun i => ∫ x, chip d x ∂μ i) l (𝓝 (∫ x, chip d x ∂ν))) ∧
      (∀ s, Integrable (call s) ν ∧
        Tendsto (fun i => ∫ x, coupon s (t i) x ∂μ i) l (𝓝 (∫ x, call s x ∂ν))) := by
  obtain ⟨B,hb⟩ := mom 1 zero_lt_one
  rw [show chip 1 = abs by exact funext chip_one] at hb
  have hcmp := Ad.isCompact_momentBall continuous_abs (fun x : ℝ => abs_nonneg x)
    (fun r => by simp_rw [abs_le]; exact isCompact_Icc) B
  obtain ⟨ν,-,lim⟩ := hcmp.ultrafilter_le_nhds (l.map μ) (le_principal_iff.mpr hb)
  have weak : Tendsto μ l (𝓝 ν) := lim
  have pass (f : ℝ → ℝ) {d : ℝ} (hd : 0 < d) (h : Ad.Mild (chip d) f) :
      Integrable f ν ∧ (∀ᶠ i in l, Integrable f (μ i)) ∧
        Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
    obtain ⟨_,hb⟩ := mom d hd
    exact ⟨h.integrable (Ad.moment_closed (continuous_chip hd) (chip_nonneg d) weak hb).1,
      hb.mono (fun _ hi => h.integrable hi.1),
      h.tendsto (continuous_chip hd) (chip_nonneg d) weak hb⟩
  refine ⟨ν, fun d hd => ?_, fun s => ?_⟩
  · have mild := Ad.Mild.square (continuous_chip hd) 0 1
      (g := chip d) (fun _ => by simp)
    rw [sq_chip] at mild
    obtain ⟨i,-,c⟩ := pass _ (half_pos hd) mild
    exact ⟨i,c⟩
  · have mild := mild_call s
    rw [sq_abs'] at mild
    obtain ⟨i,j,c⟩ := pass _ (by norm_num) mild
    refine ⟨i,coupon_tendsto ht (B := max 1 B) (hb.mono fun _ k => ?_) j c⟩
    exact ⟨by simp, k.1, k.2.trans (le_max_right ..)⟩

end BSD.H.Row.Laws

/-! ## From swapped weights to the limiting law -/

namespace BSD.H.Row.Laws

/-- One separation. The law is coded in exponential coordinates,
`|x|=W^t`. -/
structure Quote (t : ℝ) (P f : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : Prop where
  int (s) : Integrable (coupon s t) μ
  eq (s) : ∫ x, coupon s t x ∂μ = P s
  pay : ∀ d, 0 < d → d < t → f d ≤ ∫ x, chip d x ∂μ

variable {t : ℝ}

private lemma chip_pow {w : ℝ} (hw : 0 ≤ w) (d : ℝ) :
    chip d (w ^ t) = w ^ (t/d) := by
  rw [chip, abs_of_nonneg (by positivity), ← Real.rpow_mul hw, div_eq_mul_inv]

private lemma coupon_pow (ht : 0 < t) (s) {w : ℝ} (hw : 0 ≤ w) :
    coupon s t (w^t) = t * (max (exp (s/t) * w) 1 - 1) := by
  rcases hw.eq_or_lt with h|h
  · simp [coupon,← h, Real.zero_rpow ht.ne']
  have m (x : ℝ) : max x 0 / t = max (x/t) (0/t) :=
    (show Monotone (· / t) from fun _ _ le => div_le_div_of_nonneg_right le ht.le).map_max
  rw [coupon, call_eq _ (by positivity), abs_of_nonneg (by positivity), log_rpow h,
    m, exp_monotone.map_max, zero_div, exp_zero,
    add_div, mul_div_cancel_left₀ _ ht.ne', exp_add,exp_log h]

lemma Quote.make (ht : 0 < t)
    {P f : ℝ → ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (nn : ∀ᵐ w ∂μ, 0 ≤ w) (hi : Integrable (fun w => w) μ)
    (h : ∀ s, P s = t * ((∫ w, max (exp (s/t) * w) 1 ∂μ) - 1))
    (pay : ∀ d, 0 < d → d < t → f d ≤ ∫ w, w ^ (t/d) ∂μ) :
    ∃ ν, Quote t P f ν := by
  have m : AEMeasurable (fun w : ℝ => w ^ t) μ := by fun_prop
  have ma (s) : Integrable (fun w => max (exp (s/t)*w) 1) μ :=
    (hi.const_mul _).sup (integrable_const _)
  let ν : ProbabilityMeasure ℝ := ⟨_, (Measure.isProbabilityMeasure_map_iff m).mpr inferInstance⟩
  have mc (s) : AEStronglyMeasurable (coupon s t) ν := by unfold coupon; fun_prop
  refine ⟨ν,?_,?_,?_⟩
  · intro s
    apply (integrable_map_measure (mc s) m).mpr
    exact (((ma s).sub (integrable_const _)).const_mul t).congr
      (nn.mono fun _ hw => (coupon_pow ht s hw).symm)
  · intro s
    refine (integral_map m (mc s)).trans ?_
    rw [integral_congr_ae (nn.mono (fun _ hw => coupon_pow ht s hw)), integral_const_mul,
      integral_sub (ma s) (integrable_const _), h]
    simp
  · intro d hd hdt
    refine (pay d hd hdt).trans_eq (Eq.symm ?_)
    refine (integral_map m (continuous_chip hd).aestronglyMeasurable).trans ?_
    exact integral_congr_ae (nn.mono (fun _ hw => chip_pow hw d))

lemma collect {p : ℝ → ℝ → ℝ} {f l : ℝ → ℝ}
    (q : ∀ t, 0 < t → ∃ μ, Quote t (p t) f μ)
    (bound : ∀ d t, 0 < d → d < t → ∀ s, p t s ≤ d * exp (s/d) * f d)
    (lim : ∀ s, Tendsto (fun t => p t s) atTop (𝓝 (l s))) :
    ∃ ν : ProbabilityMeasure ℝ, Reads ν 1 l ∧
      ∀ d, 0 < d → f d ≤ ∫ x, chip d x ∂ν := by
  have : Nonempty (ProbabilityMeasure ℝ) := ⟨(q 1 zero_lt_one).choose⟩
  choose! μ h using q
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have le : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  refine Exists.elim (passage u (tendsto_id'.mpr le) μ ?_) (fun ν ⟨mom,calls⟩ => ?_)
  swap
  · refine ⟨ν, ⟨by simp,fun s => ⟨(calls s).1,?_⟩⟩,fun d hd => ?_⟩
    · refine tendsto_nhds_unique_of_eventuallyEq (calls s).2 ((lim s).mono_left le) ?_
      filter_upwards [le (eventually_gt_atTop 0)] with t ht
      exact (h t ht).eq s
    · refine ge_of_tendsto (mom d hd).2 ?_
      filter_upwards [le (eventually_gt_atTop d)] with t ht
      exact (h t (hd.trans ht)).pay d hd ht
  · intro d hd
    refine ⟨∫ s, covering d f s, ?_⟩
    filter_upwards [le (eventually_gt_atTop (2*d))] with t ht
    have tp : 0 < t := (by positivity : 0 < 2*d).trans ht
    have k := h t tp
    have i (s) : Integrable (call s) (μ t) := by
      refine (k.int s).mono' (by fun_prop) (.of_forall (fun x => ?_))
      rw [Real.norm_of_nonneg (call_nonneg ..)]
      exact call_le_coupon tp s x
    refine bound_moment hd f i (fun r hr rd s => ?_)
    refine (integral_mono (i s) (k.int s) (call_le_coupon tp s)).trans ?_
    exact (k.eq s).trans_le (bound _ _ hr (rd.trans_lt ht) s)

end BSD.H.Row.Laws

/-! ## The limiting law -/

namespace BSD.H.Row.Laws

open Flat
open Mat hiding pull pull_one
open Band Plane
open scoped Classical

variable {J K : Type} [Field K] {A B C : Shape J} {m : Hub J K} {g : Lot J} {e : Axis}
variable {p q : Plane m A} {u v : Plane m B} {a : Mat B A K} {d : ℝ}

abbrev l (e : Axis) (g : Lot J) (p : Plane m A) (a : Mat B A K) (u : Plane m B) :=
  curve e g (sheet p) a (sheet u)

variable (h : Opp e g u v) (hp : Aligned e g p) (ha : m.Limited a)
include h hp ha

/-- First-order coefficient of the stack. -/
lemma limit (s : ℝ) :
    First (fun t => Q e g t (u ⊔ shift s (act a p)) v) (g.size m B)
      (l e g p a u s) := by
  rw [l,curve, raise_sheet, gain.sheets (hp.shift s).frayed h.aligned.frayed ha,
    act_shift, sub_eq_add_neg, show -V e g u = V (rev e) g v by linarith [h.opposite]]
  exact (separation (h.full.sup ((hp.good.act h.fits ha).shift s)) h.flip.full).first

private lemma law_pos (hn : 0 < g.size m B) :
    ∃ ν : ProbabilityMeasure ℝ, Reads ν 1 (fun s => l e g p a u s / g.size m B) ∧
      ∀ d, 0 < d → R e d (act a p) v ≤ ∫ x, chip d x ∂ν := by
  have k := hp.good.act h.fits ha
  apply collect (p := fun t s => t * (Q e g t (u ⊔ shift s (act a p)) v - g.size m B)
    / g.size m B)
  · intro t ht
    obtain ⟨μ,prob,nn,hi,-,rate,pay⟩ := h.swap hn k ht
    refine Quote.make ht μ nn hi (fun s => ?_) pay
    rw [Q_size ht h.fits hn, rate, div_eq_iff hn.ne']
    ring
  · intro d t hd hdt s
    apply (div_le_iff₀ hn).mpr
    refine (Q_move hd hdt.le (h.left.sup (k.shift s)) h.right).trans ?_
    have le := Q_sup hd h.left (k.shift s) h.right
    rw [Q_shift hd,h.equal hd,Q_size (p := act a p) (q := v) hd h.fits hn] at le
    linarith only [mul_le_mul_of_nonneg_left le hd.le]
  · exact fun s => (limit h hp ha s).tendsto.div_const _

/-- A law in total target-row units, giving the upper Mellin bound. -/
theorem law :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Reads μ (g.size m B) (l e g p a u) ∧
      ∀ d, 0 < d → Q e g d (act a p) v ≤ ∫ x, chip d x ∂μ := by
  rcases (h.fits.nonneg (m := m)).eq_or_lt with hn | hn
  · have z (d) (hd : 0 < d) := Q_null hd (hp.good.act h.fits ha) h.right hn.symm
    refine ⟨0, inferInstance, ⟨by simp [← hn], fun s => ⟨by simp,?_⟩⟩, fun d hd => by simp [z d hd]⟩
    rw [integral_zero_measure]
    have le := curve.sharp hp.frayed h ha zero_lt_one s
    rw [z 1 zero_lt_one, mul_zero] at le
    exact (curve.nonneg hp.frayed.ready h.aligned.frayed.ready ha s).antisymm le
  obtain ⟨ν,k,q⟩ := law_pos h hp ha hn
  let c : NNReal := ⟨_,hn.le⟩
  refine ⟨c • (ν : Measure ℝ), inferInstance, ⟨?_,fun s => ?_⟩, fun d hd => ?_⟩
  · simp [c]; rfl
  · refine ⟨(k.calls s).1.smul_measure_nnreal,?_⟩
    rw [integral_smul_nnreal_measure,(k.calls s).2, NNReal.smul_def,smul_eq_mul]
    exact mul_div_cancel₀ _ hn.ne'
  · rw [Q_size hd h.fits hn, integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (q d hd) hn.le

theorem ceiling (hd : 0 < d) :
    Q e g d (act a p) v ≤ earnings e g d (sheet p) a (sheet u) := by
  obtain ⟨μ,fin,r,pay⟩ := law h hp ha
  exact (pay d hd).trans_eq
    (r.moment hd (curve.integrable hp.frayed.ready h.aligned.frayed.ready ha hd)).2

/-- On an affine ray, compare a first-order coefficient to the intercept. -/
theorem ray {n b c : ℝ}
    (lr : ∀ s : ℝ, 0 ≤ s → l e g p a u s = s*n+b)
    (k : First (fun t => Q e g t (act a p) v) n c) :
    c ≤ b := by
  obtain ⟨μ,fin,r,pay⟩ := law h hp ha
  exact k.le (r.expand lr (fun _ hd => (r.moment hd
    (curve.integrable hp.frayed.ready h.aligned.frayed.ready ha hd)).1)) pay

end BSD.H.Row.Laws

/-! ## Transposition: equality of integrated tails -/

namespace BSD.H.Row.Laws

open Flat
open Mat hiding pull pull_one
open Band Plane
open scoped Classical

variable {J K : Type} [Field K] {A B C : Shape J} {m : Hub J K} {g : Lot J} {e : Axis}
variable {p q : Plane m A} {u v : Plane m B} {a : Mat B A K} {d : ℝ}

/-- For the stack on the transposed side. Grading calculation of
the gain via `loss`, with pull along the vertical concatenation. -/
lemma stack (hp : Aligned e g p) (hu : Aligned e g u) (ha : m.Limited a) (s) :
    l e g p (rows 1 a) (p.sum u) s =
      max s 0 * g.size m A + l e g p a u (min s 0) := by
  have k := hp.frayed.ready
  have j := hu.frayed.ready
  unfold l curve
  rw [sheet_sum,
    gain.loss (k.raise _) (k.blocks j) ((m.limited_one _).rows ha),
    pull_rows, pull_one,
    gain.loss (k.raise _) j ha, ← inf_assoc]
  rcases le_total 0 s with h|h
  · rw [min_eq_right h, max_eq_left h, k.raise_zero,
      inf_eq_right.mpr (k.raise_zero.ge.trans (k.raise_le h)),k.value_raise]
    ring
  · rw [min_eq_left h, max_eq_right h, zero_mul,zero_add,
      inf_eq_left.mpr ((k.raise_le h).trans k.raise_zero.le)]

private lemma compare (hp : Opp e g p q) (hu : Opp e g u v) (ha : m.Limited a) :
    l e g p a u 0 ≤ l (rev e) g v a.tr q 0 := by
  refine ray (hu.sum hp).flip hu.flip.aligned ((m.limited_one B).rows ha.tr) ?_
    ((limit hu hp.aligned ha 0).congr ?_)
  · intro s hs
    rw [stack hu.flip.aligned hp.flip.aligned ha.tr,max_eq_left hs,min_eq_right hs]
  · intro t ht
    rw [shift_zero,Q_rev ht,Q_act' ht,tr_rows,tr_one,tr_tr]
    simp [Plane.sum]

private lemma cash (hp : Aligned e g p) (s) :
    l e g p (m.cash s • a) u 0 = l e g p a u s := by
  rw [l,curve,hp.frayed.ready.raise_zero,gain.cash]
  rfl

theorem transpose (hp : Opp e g p q) (hu : Opp e g u v) (ha : m.Limited a) (s) :
    l e g p a u s = l (rev e) g v a.tr q s := by
  rw [← cash hp.aligned, ← cash hu.flip.aligned, ← tr_smul]
  apply le_antisymm (compare hp hu (ha.cash s))
  simpa using compare hu.flip hp.flip (ha.cash s).tr

/-- Evaluates the second earnings using truncation of the law of the first. -/
lemma merge (hp : Aligned e g p) (hu : Aligned e g u) (ha : m.Limited a)
    (hd : 0 < d) :
    earnings e g d (sheet p) a (sheet u) ≤
      earnings e g d (sheet (u ⊔ act a p)) 1 (sheet u) := by
  obtain ⟨q,k⟩ := hp
  obtain ⟨v,i⟩ := hu
  have r := k.aligned.frayed.ready
  have t := i.aligned.frayed.ready
  have hc := (m.limited_one B).cols ha
  obtain ⟨μ,fin,rd,-⟩ := law i k.aligned ha
  calc
    _ ≤ earnings e g d (sheet (u.sum p)) (cols 1 a) (sheet u) := by
      refine rd.merge (g := l e g (u.sum p) (cols 1 a) u) (fun s => ?_) hd
        (curve.integrable r t ha hd)
        (curve.integrable (i.sum k).aligned.frayed.ready t hc hd)
      rw [transpose (i.sum k) i hc, tr_cols, tr_one,
        stack i.flip.aligned k.flip.aligned ha.tr, transpose k i ha]
    _ = _ := by
      rw [← one_mm (cols _ _), earnings.out,
        sheet_sum,push_cols,push_one,sheet_sup_act u p ha]

end BSD.H.Row.Laws

end OAI.NumberTheory.BirchSwinnertonDyer
