module

public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Growth


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale] {x y : RepresentativeSequence ℝ} {a b : 𝓡} {r s : ℝ}

/-! ### Square root -/

private lemma sqrt_aux (hx : Represents x a) :
    let z := DCol.lift (fun i => Real.sqrt (x i))
    Represents (fun i => Real.sqrt (x i)) z ∧ 0 ≤ z ∧ z^2 = max a 0 := by
  intro z
  have e : Represents (fun i => Real.sqrt (x i)) z := by
    apply DCol.represents_lift
    apply (hx.abs.add Represents.one).poly.mono
    filter_upwards with i
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |x i| + 1)]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (x i), le_abs_self (x i)]
  exact ⟨e, Represents.zero.le e (Eventually.of_forall fun _ => Real.sqrt_nonneg _),
    Represents.eq_of_eq (e.pow 2) (hx.max Represents.zero)
      (Eventually.of_forall fun _ => Real.sq_sqrt')⟩

lemma csqrt_nonneg (a : 𝓡) : 0 ≤ csqrt a := (sqrt_aux (represents_reprSeq a)).2.1

lemma sq_csqrt' (a : 𝓡) : csqrt a ^ 2 = max a 0 := (sqrt_aux (represents_reprSeq a)).2.2

lemma sq_csqrt (h : 0 ≤ a) : csqrt a ^ 2 = a := (sq_csqrt' a).trans (max_eq_left h)

lemma Represents.csqrt (hx : Represents x a) : Represents (fun i => Real.sqrt (x i)) (csqrt a) := by
  obtain ⟨h, h₁, h₂⟩ := sqrt_aux hx
  rwa [← (sq_eq_sq₀ h₁ (csqrt_nonneg a)).mp (h₂.trans (sq_csqrt' a).symm)]

lemma csqrt_le_left (hb : 0 ≤ b) : csqrt a ≤ b ↔ a ≤ b ^ 2 := by
  rw [← sq_le_sq₀ (csqrt_nonneg _) hb, sq_csqrt', max_le_iff, and_iff_left (sq_nonneg b)]

@[simp] lemma csqrt_pos : 0 < csqrt a ↔ 0 < a := by
  simp [← not_le, csqrt_le_left le_rfl]

lemma csqrt_le_csqrt (h : a ≤ b) : csqrt a ≤ csqrt b := by
  rw [csqrt_le_left (csqrt_nonneg _), sq_csqrt']
  exact h.trans (le_max_left ..)

lemma csqrt_fixed (x : ℝ) : csqrt (fixed x) = fixed (Real.sqrt x) :=
  (represents_fixed x).csqrt.eq (represents_fixed _)

@[simp] lemma csqrt_zero : csqrt 0 = 0 := by simpa using csqrt_fixed 0

@[simp] lemma csqrt_one : csqrt 1 = 1 := by simpa using csqrt_fixed 1

lemma csqrt_sq_eq_abs (a : 𝓡) : csqrt (a ^ 2) = |a| :=
  (sq_eq_sq₀ (csqrt_nonneg _) (abs_nonneg a)).mp
    ((sq_csqrt (sq_nonneg a)).trans (sq_abs a).symm)

lemma norm_csqrt (ha : 0 ≤ a) : ‖csqrt a‖ = Real.sqrt ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), ← norm_pow, sq_csqrt ha,
    Real.sq_sqrt (norm_nonneg a)]

lemma ni_csqrt : NearlyInternal csqrt :=
  ⟨fun _ => Real.sqrt, fun _ _ _ hx => hx.csqrt⟩

/-! ### Logarithm -/

private lemma ev_abs_pos (hx : Represents x a) (ha : a ≠ 0) : Ev i, 0 < |x i| :=
  Represents.zero.lt hx.abs (abs_pos.mpr ha)

private lemma log_aux (hx : Represents x a) (ha : a ≠ 0) :
    Represents (fun i => Real.log (x i)) (DCol.lift (fun i => Real.log (x i))) := by
  apply DCol.represents_lift
  apply (hx.abs.add (hx.abs.inv (abs_ne_zero.mpr ha))).poly.mono
  filter_upwards [ev_abs_pos hx ha] with i hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |x i| + |x i|⁻¹ by positivity),
    ← Real.log_abs]
  have hi' := Real.log_le_sub_one_of_pos (inv_pos.mpr hi)
  rw [Real.log_inv] at hi'
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hi, inv_pos.mpr hi]⟩

private lemma log_unique_le (hx : Represents x a) (hy : Represents y a) (ha : a ≠ 0) :
    DCol.lift (fun i => Real.log (x i)) ≤ DCol.lift (fun i => Real.log (y i)) := by
  rw [← sub_nonpos, show (0 : 𝓡) = |a| / |a| - 1 by rw [div_self (abs_ne_zero.mpr ha), sub_self]]
  apply ((log_aux hx ha).sub (log_aux hy ha)).le
    ((hx.abs.div hy.abs (abs_ne_zero.mpr ha)).sub Represents.one)
  filter_upwards [ev_abs_pos hx ha, ev_abs_pos hy ha] with i hi hj
  simpa only [Real.log_div hi.ne' hj.ne', Real.log_abs] using
    Real.log_le_sub_one_of_pos (div_pos hi hj)

lemma Represents.clog (hx : Represents x a) (ha : a ≠ 0) :
    Represents (fun i => Real.log (x i)) (clog a) := by
  rw [AsymptoticField.clog, ite_eq_right ha,
    (log_unique_le (represents_reprSeq a) hx ha).antisymm
      (log_unique_le hx (represents_reprSeq a) ha)]
  exact log_aux hx ha

lemma niOn_clog : NearlyInternalOn clog ({0}ᶜ : Set 𝓡) :=
  ⟨fun _ => Real.log, fun _ _ ha hx => hx.clog ha⟩

@[simp] lemma clog_zero : clog 0 = 0 := by simp [clog]

lemma clog_fixed (x : ℝ) : clog (fixed x) = fixed (Real.log x) := by
  by_cases h : x = 0
  · simp [h]
  have : fixed x ≠ 0 := by simpa using fixed_injective.ne h
  exact ((represents_fixed x).clog this).eq (represents_fixed _)

@[simp] lemma clog_one : clog 1 = 0 := by simpa using clog_fixed 1

lemma clog_mul (ha : a ≠ 0) (hb : b ≠ 0) : clog (a * b) = clog a + clog b := by
  obtain ⟨x, hx⟩ := exists_represents a
  obtain ⟨y, hy⟩ := exists_represents b
  apply Represents.eq_of_eq ((hx.mul hy).clog (mul_ne_zero ha hb)) ((hx.clog ha).add (hy.clog hb))
  filter_upwards [hx.ev_ne_zero ha, hy.ev_ne_zero hb] with i hi hj
  exact Real.log_mul hi hj

@[simp] lemma clog_inv (a : 𝓡) : clog a⁻¹ = -clog a := by
  by_cases h : a = 0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero]
  rw [← clog_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, clog_one]

@[simp] lemma clog_abs (a : 𝓡) : clog |a| = clog a := by
  by_cases h : a = 0
  · simp [h]
  obtain ⟨x, hx⟩ := exists_represents a
  exact Represents.eq_of_eq (hx.abs.clog (abs_ne_zero.mpr h)) (hx.clog h)
    (Eventually.of_forall fun _ => Real.log_abs _)

lemma clog_div (ha : a ≠ 0) (hb : b ≠ 0) : clog (a / b) = clog a - clog b := by
  rw [div_eq_mul_inv, clog_mul ha (inv_ne_zero hb), clog_inv, sub_eq_add_neg]

lemma clog_le_sub_one_of_pos (ha : 0 < a) : clog a ≤ a - 1 := by
  obtain ⟨x, hx⟩ := exists_represents a
  apply (hx.clog ha.ne').le (hx.sub Represents.one)
  filter_upwards [Represents.zero.lt hx ha] with i hi
  exact Real.log_le_sub_one_of_pos hi

lemma clog_lt_clog (ha : 0 < a) (h : a < b) : clog a < clog b := by
  rw [← sub_neg, ← clog_div ha.ne' (ha.trans h).ne']
  exact (clog_le_sub_one_of_pos (div_pos ha (ha.trans h))).trans_lt
    (sub_neg.mpr ((div_lt_one (ha.trans h)).mpr h))

lemma clog_le_clog (ha : 0 < a) (h : a ≤ b) : clog a ≤ clog b := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (clog_lt_clog ha h).le

lemma clog_nonneg (ha : 1 ≤ a) : 0 ≤ clog a := by
  simpa using clog_le_clog one_pos ha

lemma clog_pos (ha : 1 < a) : 0 < clog a := by
  simpa using clog_lt_clog one_pos ha

lemma clog_cpowN (r : ℝ) : clog (cpowN r) = fixed r * clog (cpowN 1) := by
  apply Represents.eq_of_eq ((represents_cpowN r).clog (cpowN_pos r).ne')
    ((represents_fixed r).mul ((represents_cpowN 1).clog (cpowN_pos _).ne'))
  filter_upwards with i
  have e : scalePower r i = (scalePower 1 i) ^ r := by rw [scalePower_one]; rfl
  rw [e, Real.log_rpow (scalePower_pos ..)]

private lemma abs_lt_cpow {a : 𝓡} (h : ‖a‖ < Real.exp r) : |a| < cpowN r :=
  col_abs_lt (cpowN_pos _).le (by rwa [norm_cpowN])

lemma clog_lt_clog_cpowN (ha : a ≠ 0) (h : ‖a‖ < Real.exp r) :
    clog a < clog (cpowN r) := by
  simpa using clog_lt_clog (abs_pos.mpr ha) (abs_lt_cpow h)

lemma fixed_lt_clog_cpowN (x : ℝ) (hr : 0 < r) : fixed x < clog (cpowN r) := by
  have h : 0 < fixed (Real.exp x) := by simpa using fixed_lt.mpr (Real.exp_pos x)
  have := clog_lt_clog_cpowN h.ne'
    ((norm_fixed_le _).trans_lt (Real.one_lt_exp_iff.mpr hr))
  simpa [clog_fixed] using this

/-! ### Exponential domain -/

lemma ExpOK.mono (hb : ExpOK b) (h : a ≤ b) : ExpOK a := by
  obtain ⟨r, hr⟩ := hb
  exact ⟨r, h.trans hr⟩

lemma ExpOK.of_nonpos (ha : a ≤ 0) : ExpOK a := ⟨0, by simpa⟩

lemma ExpOK.fixed (x : ℝ) : ExpOK (fixed x) :=
  ⟨1, (fixed_lt_clog_cpowN x one_pos).le⟩

lemma ExpOK.one : ExpOK 1 := by simpa using ExpOK.fixed 1

lemma ExpOK.zero : ExpOK 0 := ExpOK.of_nonpos le_rfl

lemma ExpOK.add (ha : ExpOK a) (hb : ExpOK b) : ExpOK (a + b) := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  refine ⟨r+s, ?_⟩
  rw [cpowN_add, clog_mul (cpowN_pos _).ne' (cpowN_pos _).ne']
  exact add_le_add hr hs

lemma ExpOK.exists_lt (ha : ExpOK a) : ∃ r, a < clog (cpowN r) := by
  obtain ⟨r, hr⟩ := ha.add ExpOK.one
  exact ⟨r, (lt_add_of_pos_right _ one_pos).trans_le hr⟩

lemma isOpen_expOK : IsOpen {a : 𝓡 | ExpOK a} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨r, hr⟩ := ExpOK.exists_lt ha
  exact mem_of_superset (gt_mem_nhds hr) fun b hb => ⟨r, (show b < _ from hb).le⟩

lemma ExpOK.fixed_mul (ha : ExpOK a) (hr : 0 ≤ r) : ExpOK (AsymptoticField.fixed r * a) := by
  obtain ⟨s, hs⟩ := ha
  refine ⟨r * s, ?_⟩
  rw [clog_cpowN, AsymptoticField.fixed_mul, mul_assoc, ← clog_cpowN]
  exact mul_le_mul_of_nonneg_left hs (by simpa using fixed_le.mpr hr)

lemma expOK_clog (a : 𝓡) : ExpOK (clog a) := by
  by_cases h : a = 0
  · simpa [h] using ExpOK.zero
  exact ⟨‖a‖, (clog_lt_clog_cpowN h
    ((lt_add_of_pos_right _ one_pos).trans_le (Real.add_one_le_exp _))).le⟩

lemma expOK_neg_clog (a : 𝓡) : ExpOK (-clog a) := by
  simpa using expOK_clog a⁻¹

lemma norm_clog_cpowN_one : ‖clog (cpowN 1)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra! h
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ Real.exp r < ‖clog (cpowN 1)‖ := by
      obtain ⟨r, hr, hr'⟩ := exists_between (Real.log_pos h)
      exact ⟨r, hr, (Real.exp_lt_exp.mpr hr').trans_eq
        (Real.exp_log (one_pos.trans h))⟩
    have h₁ : 0 ≤ clog (cpowN r) := by simpa using (fixed_lt_clog_cpowN 0 hr).le
    have h₂ := clog_le_sub_one_of_pos (cpowN_pos r)
    have h₃ := norm_mono h₁ (h₂.trans (sub_le_self _ zero_le_one))
    rw [norm_cpowN, clog_cpowN, norm_mul, norm_fixed hr.ne', one_mul] at h₃
    exact h₃.not_gt hr'
  · have h : 1 ≤ clog (cpowN 1) := by simpa using (fixed_lt_clog_cpowN 1 one_pos).le
    simpa using norm_mono zero_le_one h

lemma ExpOK.norm_le (ha : ExpOK a) (ha' : 0 ≤ a) : ‖a‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := ha
  apply (norm_mono ha' hr).trans
  rw [clog_cpowN, norm_mul, norm_clog_cpowN_one, mul_one]
  exact norm_fixed_le _

lemma norm_clog_le (a : 𝓡) : ‖clog a‖ ≤ 1 := by
  rcases le_total 0 (clog a) with h | h
  · exact (expOK_clog a).norm_le h
  · simpa using (expOK_neg_clog a).norm_le (neg_nonneg.mpr h)

/-! ### Exponential -/

private lemma exp_aux (hx : Represents x a) (ha : ExpOK a) :
    Represents (fun i => Real.exp (x i)) (DCol.lift (fun i => Real.exp (x i))) := by
  apply DCol.represents_lift
  obtain ⟨r, hr⟩ := ha.exists_lt
  apply (represents_cpowN r).poly.mono
  filter_upwards [hx.lt ((represents_cpowN r).clog (cpowN_pos _).ne') hr] with i hi
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
    abs_of_pos (scalePower_pos ..)]
  simpa [Real.exp_log (scalePower_pos ..)] using (Real.exp_lt_exp.mpr hi).le

omit [Scale] in
private lemma tangent_bound (x y : ℝ) : Real.exp x * ((y - x) + 1) ≤ Real.exp y := by
  calc
    _ ≤ Real.exp x * Real.exp (y - x) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_sub_cancel]

private lemma exp_unique_le (hx : Represents x a) (hy : Represents y a) (ha : ExpOK a) :
    DCol.lift (fun i => Real.exp (x i)) ≤ DCol.lift (fun i => Real.exp (y i)) := by
  have h := ((exp_aux hx ha).mul ((hy.sub hx).add Represents.one)).le (exp_aux hy ha)
    (Eventually.of_forall fun _ => tangent_bound _ _)
  simpa using h

lemma Represents.cexp (hx : Represents x a) (ha : ExpOK a) :
    Represents (fun i => Real.exp (x i)) (cexp a) := by
  rw [AsymptoticField.cexp,
    (exp_unique_le (represents_reprSeq a) hx ha).antisymm
      (exp_unique_le hx (represents_reprSeq a) ha)]
  exact exp_aux hx ha

lemma niOn_cexp : NearlyInternalOn cexp {a : 𝓡 | ExpOK a} :=
  ⟨fun _ => Real.exp, fun _ _ ha hx => hx.cexp ha⟩

lemma cexp_nonneg (a : 𝓡) : 0 ≤ cexp a := by
  unfold cexp
  by_cases h : PolyGrowth (fun i => Real.exp (reprSeq a i))
  · exact Represents.zero.le (DCol.represents_lift h)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  · simp [DCol.lift, h]

lemma cexp_fixed (x : ℝ) : cexp (fixed x) = fixed (Real.exp x) :=
  ((represents_fixed x).cexp (ExpOK.fixed x)).eq (represents_fixed _)

@[simp] lemma cexp_zero : cexp 0 = 1 := by simpa using cexp_fixed 0

lemma cexp_add (ha : ExpOK a) (hb : ExpOK b) : cexp (a + b) = cexp a * cexp b := by
  obtain ⟨x, hx⟩ := exists_represents a
  obtain ⟨y, hy⟩ := exists_represents b
  exact Represents.eq_of_eq ((hx.add hy).cexp (ha.add hb)) ((hx.cexp ha).mul (hy.cexp hb))
    (Eventually.of_forall fun _ => Real.exp_add _ _)

lemma cexp_pos (ha : ExpOK a) (hna : ExpOK (-a)) : 0 < cexp a := by
  apply lt_of_le_of_ne (cexp_nonneg _)
  intro h
  have := cexp_add ha hna
  simp [← h] at this

lemma cexp_neg (ha : ExpOK a) (hna : ExpOK (-a)) : cexp (-a) = (cexp a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cexp_add hna ha, neg_add_cancel, cexp_zero])

lemma cexp_sub (ha : ExpOK a) (hb : ExpOK b) (hnb : ExpOK (-b)) :
    cexp (a - b) = cexp a / cexp b := by
  rw [sub_eq_add_neg, cexp_add ha hnb, cexp_neg hb hnb, div_eq_mul_inv]

lemma cexp_clog (ha : 0 < a) : cexp (clog a) = a := by
  obtain ⟨x, hx⟩ := exists_represents a
  apply Represents.eq_of_eq ((hx.clog ha.ne').cexp (expOK_clog _)) hx
  filter_upwards [Represents.zero.lt hx ha] with i hi
  exact Real.exp_log hi

lemma clog_cexp_of_ne_zero (ha : ExpOK a) (hne : cexp a ≠ 0) : clog (cexp a) = a := by
  obtain ⟨x, hx⟩ := exists_represents a
  exact Represents.eq_of_eq ((hx.cexp ha).clog hne) hx (Eventually.of_forall fun _ => Real.log_exp _)

lemma clog_cexp (ha : ExpOK a) (hna : ExpOK (-a)) : clog (cexp a) = a :=
  clog_cexp_of_ne_zero ha (cexp_pos ha hna).ne'

lemma cexp_ne_zero_iff (ha : ExpOK a) : cexp a ≠ 0 ↔ ExpOK (-a) := by
  refine ⟨fun h => ?_, fun h => (cexp_pos ha h).ne'⟩
  rw [← clog_cexp_of_ne_zero ha h]
  exact expOK_neg_clog _

lemma cexp_eq_zero (ha : a < 0) (hn : 1 < ‖a‖) : cexp a = 0 := by
  by_contra h
  have ht := ((cexp_ne_zero_iff (ExpOK.of_nonpos ha.le)).mp h).norm_le (neg_nonneg.mpr ha.le)
  rw [norm_neg] at ht
  exact ht.not_gt hn

lemma cexp_tangent (ha : ExpOK a) (hb : ExpOK b) : cexp a * ((b - a) + 1) ≤ cexp b := by
  obtain ⟨x, hx⟩ := exists_represents a
  obtain ⟨y, hy⟩ := exists_represents b
  exact ((hx.cexp ha).mul ((hy.sub hx).add Represents.one)).le (hy.cexp hb)
    (Eventually.of_forall fun _ => tangent_bound _ _)

lemma add_one_le_cexp (ha : ExpOK a) : a + 1 ≤ cexp a := by
  simpa using cexp_tangent ExpOK.zero ha

lemma cexp_le_cexp (hb : ExpOK b) (h : a ≤ b) : cexp a ≤ cexp b :=
  (le_mul_of_one_le_right (cexp_nonneg _) (le_add_of_nonneg_left (sub_nonneg.mpr h))).trans
    (cexp_tangent (hb.mono h) hb)

lemma cexp_le_one (ha : a ≤ 0) : cexp a ≤ 1 :=
  (cexp_le_cexp ExpOK.zero ha).trans_eq cexp_zero

lemma cexp_le_iff (ha : ExpOK a) (hb : 0 < b) : cexp a ≤ b ↔ a ≤ clog b := by
  constructor
  · intro h
    have ht := cexp_tangent (expOK_clog b) ha
    rw [cexp_clog hb] at ht
    have : a - clog b + 1 ≤ 1 :=
      le_of_mul_le_mul_left (ht.trans (by simpa using h)) hb
    exact sub_nonpos.mp ((add_le_add_iff_right (1 : 𝓡)).mp (by simpa))
  · exact fun h => (cexp_le_cexp (expOK_clog _) h).trans_eq (cexp_clog hb)

lemma norm_cexp_mono (hb : ExpOK b) (h : a ≤ b) : ‖cexp a‖ ≤ ‖cexp b‖ :=
  norm_mono (cexp_nonneg _) (cexp_le_cexp hb h)

lemma norm_cexp_le (ha : a ≤ 0) : ‖cexp a‖ ≤ 1 := by
  simpa using norm_cexp_mono ExpOK.zero ha

lemma norm_cexp_le_exp_iff (ha : ExpOK a) : ‖cexp a‖ ≤ Real.exp r ↔
    ∀ s > r, a ≤ clog (cpowN s) := by
  constructor
  · intro h s hs
    rw [← cexp_le_iff ha (cpowN_pos _)]
    exact (le_abs_self _).trans (abs_lt_cpow (h.trans_lt (Real.exp_lt_exp.mpr hs))).le
  · intro h
    by_contra! he
    obtain ⟨v, hv, hv'⟩ := exists_between he
    have hv₀ : 0 < v := (Real.exp_pos _).trans hv
    have ht := (cexp_le_iff ha (cpowN_pos _)).mpr
      (h (Real.log v) ((Real.lt_log_iff_exp_lt hv₀).mpr hv))
    have ht' := norm_mono (cexp_nonneg _) ht
    rw [norm_cpowN, Real.exp_log hv₀] at ht'
    exact ht'.not_gt hv'

/-! ### Real powers -/

lemma expOK_clog_mul (a : 𝓡) (r : ℝ) : ExpOK (clog a * fixed r) := by
  rw [mul_comm]
  rcases le_total 0 r with h | h
  · exact (expOK_clog a).fixed_mul h
  · simpa only [fixed_neg, neg_mul_neg (fixed r) (clog a)] using
      (expOK_neg_clog a).fixed_mul (neg_nonneg.mpr h)

lemma crpow_def (ha : a ≠ 0) (r : ℝ) :
    crpow a r = cexp (clog a * fixed r) := by
  simp [crpow, ha]

@[simp] lemma crpow_zero (a : 𝓡) : crpow a 0 = 1 := by simp [crpow]

lemma zero_crpow (hr : r ≠ 0) : crpow 0 r = 0 := by simp [crpow, hr]

lemma crpow_nonneg (a : 𝓡) (r : ℝ) : 0 ≤ crpow a r := by
  unfold crpow
  split
  · exact le_rfl
  · exact cexp_nonneg _

lemma crpow_pos (ha : a ≠ 0) (r : ℝ) : 0 < crpow a r := by
  rw [crpow_def ha]
  refine cexp_pos (expOK_clog_mul ..) ?_
  rw [← mul_neg (clog a), ← fixed_neg]
  exact expOK_clog_mul ..

lemma clog_crpow (a : 𝓡) (r : ℝ) : clog (crpow a r) = clog a * fixed r := by
  by_cases ha : a = 0
  · by_cases h : r = 0 <;> simp [ha, h, zero_crpow]
  · have h := (crpow_pos ha r).ne'
    rw [crpow_def ha] at h ⊢
    exact clog_cexp_of_ne_zero (expOK_clog_mul ..) h

lemma Represents.crpow (hx : Represents x a) (ha : a ≠ 0) (r : ℝ) :
    Represents (fun i => |x i| ^ r) (crpow a r) := by
  rw [crpow_def ha]
  apply (((hx.clog ha).mul (represents_fixed r)).cexp (expOK_clog_mul ..)).congr
  filter_upwards [ev_abs_pos hx ha] with i hi
  rw [Real.rpow_def_of_pos hi, Real.log_abs]

lemma Represents.crpow_nonneg (hx : Represents x a) (hr : 0 ≤ r) :
    Represents (fun i => |x i| ^ r) (AsymptoticField.crpow a r) := by
  by_cases ha : a = 0
  · subst a
    rcases hr.eq_or_lt with h | h
    · subst r; simpa using (Represents.one (𝕜 := ℝ))
    rw [zero_crpow h.ne']
    apply Represents.zero.congr_rapid
    rw [show (fun _ : ℕ => (0 : ℝ)) = 0 from rfl, sub_zero, rapid_iff_le_scalePower]
    intro s
    filter_upwards [rapid_iff_le_scalePower.mp (hx.zero_iff.mp rfl) (s/r)] with i hi
    rw [Real.norm_eq_abs] at hi
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      _ ≤ scalePower (s/r) i ^ r := Real.rpow_le_rpow (abs_nonneg _) hi h.le
      _ = _ := by
        unfold scalePower
        rw [← Real.rpow_mul (Scale.pos i).le, div_mul_cancel₀ _ h.ne']
  exact hx.crpow ha _

lemma niOn_crpow (r : ℝ) : NearlyInternalOn (fun a => crpow a r) ({0}ᶜ : Set 𝓡) :=
  ⟨fun _ x => |x| ^ r, fun _ _ ha hx => hx.crpow ha _⟩

lemma ni_crpow (hr : 0 ≤ r) : NearlyInternal (fun a => crpow a r) :=
  ⟨fun _ x => |x| ^ r, fun _ _ _ hx => hx.crpow_nonneg hr⟩

lemma crpow_fixed (x r : ℝ) : crpow (fixed x) r = fixed (|x| ^ r) := by
  by_cases h : x = 0
  · by_cases hr : r = 0 <;> simp [h, hr, zero_crpow, Real.zero_rpow]
  exact ((represents_fixed x).crpow (by simpa using fixed_injective.ne h) r).eq (represents_fixed _)

@[simp] lemma one_crpow (r : ℝ) : crpow 1 r = 1 := by simpa using crpow_fixed 1 r

@[simp] lemma abs_crpow (a : 𝓡) (r : ℝ) : crpow |a| r = crpow a r := by
  simp [crpow]

@[simp] lemma crpow_one (a : 𝓡) : crpow a 1 = |a| := by
  by_cases h : a = 0
  · simp [h, zero_crpow]
  rw [crpow_def h, fixed_one, mul_one, ← clog_abs a, cexp_clog (abs_pos.mpr h)]

lemma crpow_add (ha : a ≠ 0) (r s : ℝ) : crpow a (r + s) = crpow a r * crpow a s := by
  rw [crpow_def ha, crpow_def ha, crpow_def ha, fixed_add, mul_add,
    cexp_add (expOK_clog_mul ..) (expOK_clog_mul ..)]

lemma mul_crpow (a b : 𝓡) (r : ℝ) : crpow (a*b) r = crpow a r * crpow b r := by
  by_cases h : r = 0
  · simp [h]
  by_cases ha : a = 0
  · simp [ha, zero_crpow h]
  by_cases hb : b = 0
  · simp [hb, zero_crpow h]
  rw [crpow_def (mul_ne_zero ha hb), crpow_def ha, crpow_def hb, clog_mul ha hb, add_mul,
    cexp_add (expOK_clog_mul ..) (expOK_clog_mul ..)]

lemma crpow_mul (a : 𝓡) (r s : ℝ) : crpow a (r*s) = crpow (crpow a r) s := by
  by_cases h : a = 0
  · by_cases hr : r = 0
    · simp [hr]
    by_cases hs : s = 0
    · simp [hs]
    rw [h, zero_crpow (mul_ne_zero hr hs), zero_crpow hr, zero_crpow hs]
  rw [crpow_def h, crpow_def (crpow_pos h _).ne', fixed_mul, clog_crpow, mul_assoc]

lemma crpow_neg (a : 𝓡) (r : ℝ) : crpow a (-r) = (crpow a r)⁻¹ := by
  by_cases h : a = 0
  · by_cases hr : r = 0
    · simp [hr]
    rw [h, zero_crpow (neg_ne_zero.mpr hr), zero_crpow hr, inv_zero]
  exact eq_inv_of_mul_eq_one_left (by rw [← crpow_add h, neg_add_cancel, crpow_zero])

lemma crpow_cpowN (r s : ℝ) : crpow (cpowN r) s = cpowN (r*s) := by
  rw [crpow_def (cpowN_pos r).ne', clog_cpowN]
  convert cexp_clog (cpowN_pos (r*s)) using 2
  rw [clog_cpowN (r*s), fixed_mul, mul_right_comm]

lemma crpow_le_crpow (ha : 0 ≤ a) (h : a ≤ b) (hr : 0 ≤ r) : crpow a r ≤ crpow b r := by
  rcases hr.eq_or_lt with h' | h'
  · subst r; simp
  rcases ha.eq_or_lt with ha' | ha'
  · subst a; rw [zero_crpow h'.ne']; exact crpow_nonneg ..
  rw [crpow_def ha'.ne', crpow_def (ha'.trans_le h).ne']
  exact cexp_le_cexp (expOK_clog_mul ..)
    (mul_le_mul_of_nonneg_right (clog_le_clog ha' h) (by simpa using fixed_le.mpr hr))

@[simp] lemma crpow_natCast (a : 𝓡) (n : ℕ) : crpow a n = |a| ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : a = 0
    · rw [h, zero_crpow (by positivity), abs_zero, zero_pow (by omega)]
    rw [Nat.cast_succ, crpow_add h, ih, crpow_one, pow_succ]

lemma crpow_one_div_two (ha : 0 ≤ a) : crpow a (1/2) = csqrt a := by
  rw [← sq_eq_sq₀ (crpow_nonneg ..) (csqrt_nonneg a), sq_csqrt ha]
  have h := crpow_mul a (1/2) (↑(2 : ℕ))
  rw [crpow_natCast, abs_of_nonneg (crpow_nonneg ..)] at h
  norm_num [abs_of_nonneg ha] at h
  exact h.symm

private lemma norm_crpow_le (ha : a ≠ 0) (hr : 0 < r) : ‖crpow a r‖ ≤ ‖a‖ ^ r := by
  have hp := norm_pos_iff.mpr ha
  rw [Real.rpow_def_of_pos hp]
  by_contra! h
  obtain ⟨s, hs, hs'⟩ := exists_between
    ((Real.lt_log_iff_exp_lt (norm_pos_iff.mpr (crpow_pos ha r).ne')).mpr h)
  have e := abs_lt_cpow ((Real.log_lt_iff_lt_exp hp).mp ((lt_div_iff₀ hr).mpr hs))
  have ht := crpow_le_crpow (abs_nonneg _) e.le hr.le
  rw [abs_crpow, crpow_cpowN, div_mul_cancel₀ _ hr.ne'] at ht
  have hn := norm_mono (crpow_nonneg ..) ht
  rw [norm_cpowN] at hn
  exact hn.not_gt ((Real.lt_log_iff_exp_lt (norm_pos_iff.mpr (crpow_pos ha r).ne')).mp hs')

lemma inv_crpow (a : 𝓡) (r : ℝ) : crpow a⁻¹ r = (crpow a r)⁻¹ := by
  by_cases h : a = 0
  · by_cases hr : r = 0 <;> simp [h, hr, zero_crpow]
  exact eq_inv_of_mul_eq_one_left (by rw [← mul_crpow, inv_mul_cancel₀ h, one_crpow])

lemma norm_crpow (a : 𝓡) (r : ℝ) : ‖crpow a r‖ = ‖a‖ ^ r := by
  by_cases ha : a = 0
  · by_cases hr : r = 0 <;> simp [ha, hr, zero_crpow, Real.zero_rpow]
  have e (s : ℝ) (hs : 0 < s) : ‖crpow a s‖ = ‖a‖ ^ s := by
    apply (norm_crpow_le ha hs).antisymm
    have h := norm_crpow_le (inv_ne_zero ha) hs
    rw [inv_crpow, norm_inv, norm_inv, Real.inv_rpow (norm_nonneg _)] at h
    exact (inv_le_inv₀ (norm_pos_iff.mpr (crpow_pos ha s).ne')
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) s)).mp h
  rcases lt_trichotomy 0 r with h | h | h
  · exact e _ h
  · subst r; simp
  · have he := e _ (neg_pos.mpr h)
    rwa [crpow_neg, norm_inv, Real.rpow_neg (norm_nonneg _), inv_inj] at he

end AsymptoticField

end

end OAI.Analysis
