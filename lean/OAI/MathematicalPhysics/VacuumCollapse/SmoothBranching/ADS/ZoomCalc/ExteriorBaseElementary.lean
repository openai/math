module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# More elementary functions and their regularity

* Exponential and logarithm. Exponentials must be moderate to make
  sense in this calculus (`ExpOK`); also, they can vanish for very
  negative arguments.
* Smooth transition and cutoff effects: if sufficiently near one endpoint,
  exact vanishing (or exact 1).
* The `ElemTheory` contract: Arc and derivative properties of the functions
  of `Complex` and this file. In each rule for arc-preservation, pay attention
  to the sufficient condition for staying within the width of regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra
open scoped ComplexConjugate

section

variable [Zoom] {a b : K} {x y : Hy ℝ} {p : ℝ}

/-! ## Exponential and logarithm -/

/-- Domain on which we can take the exponential of an element of `K`.
Equivalently, `a` is bounded above by the log of a coin; see
`expOK_iff`. -/
@[expose] def ExpOK (a : K) : Prop :=
  ∀ ⦃x : Hy ℝ⦄, Reads a x → Moderate (Real.exp x)

private theorem moderate_exp_of_le (hx : Reads a x) (hy : Reads b y) (h : a ≤ b)
    (hm : Moderate (Real.exp y)) : Moderate (Real.exp x) := by
  refine (hm.mul (.const (Real.exp 1))).of_bound (.of_le (.of_forall (Real.exp_pos _).le) ?_)
  filter_upwards [hx.ev_lt (hy.add .one) (h.trans_lt (lt_add_one b))] with i hi
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hi.le

theorem Reads.expOK_iff (hx : Reads a x) : ExpOK a ↔ Moderate (Real.exp x) :=
  ⟨fun h => h hx, fun h _ hy => moderate_exp_of_le hy hx le_rfl h⟩

theorem ExpOK.of_le (hb : ExpOK b) (h : a ≤ b) : ExpOK a :=
  fun _ hx => moderate_exp_of_le hx (.rep b) h (hb (.rep b))

theorem ExpOK.real (r : ℝ) : ExpOK (K.real r) :=
  (Reads.real r).expOK_iff.mpr (.const _)

@[simp] theorem ExpOK.zero : ExpOK 0 := Reads.zeroK.expOK_iff.mpr (.const _)

theorem ExpOK.of_nonpos (h : a ≤ 0) : ExpOK a := zero.of_le h

theorem ExpOK.add (ha : ExpOK a) (hb : ExpOK b) : ExpOK (a + b) := by
  refine ((Reads.rep a).add (.rep b)).expOK_iff.mpr ?_
  simp only [Real.exp_add]
  exact (ha (.rep a)).mul (hb (.rep b))

theorem High.expOK (h : High 0 a) : ExpOK a :=
  (ExpOK.real 1).of_le (by simpa using (le_abs_self _).trans h.abs_lt_mon.le)

private theorem exp_tangent {u v : K}
    (hx : Reads a x) (hy : Reads b y)
    (hu : Reads u (Real.exp x)) (hv : Reads v (Real.exp y)) :
    (b - a + 1) * u ≤ v := by
  refine (((hy.sub hx).add .one).mul hu).le hv (.of_forall ?_)
  intro i
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  exact Real.add_one_le_exp _

/-- Exponential when moderate. -/
def K.exp (a : K) : K := K.of (Real.exp (ZoomCalc.rep a))

theorem Reads.exp (hx : Reads a x) (ha : ExpOK a) : Reads a.exp (Real.exp x) := by
  have hr : Reads a.exp (Real.exp (ZoomCalc.rep a)) := (ha (.rep a)).reads
  obtain ⟨u,hu⟩ := (ha hx).exists_value
  have e : u = a.exp := le_antisymm
    (by simpa using exp_tangent hx (.rep a) hu hr)
    (by simpa using exp_tangent (.rep a) hx hr hu)
  exact e ▸ hu

namespace K

@[simp] theorem exp_real (r : ℝ) : exp (real r) = real (Real.exp r) :=
  ((Reads.real r).exp (.real r)).uniq (.real _)

@[simp] theorem exp_zero : exp 0 = 1 := by simpa using exp_real 0

theorem exp_add (ha : ExpOK a) (hb : ExpOK b) :
    exp (a+b) = exp a * exp b :=
  (((Reads.rep a).add (.rep b)).exp (ha.add hb)).eq
    (((Reads.rep a).exp ha).mul ((Reads.rep b).exp hb)) (.of_forall (Real.exp_add ..))

theorem exp_nonneg (ha : ExpOK a) : 0 ≤ exp a :=
  ((Reads.rep a).exp ha).nonneg (.of_forall (Real.exp_pos _).le)

theorem add_one_le_exp (ha : ExpOK a) : a + 1 ≤ exp a :=
  ((Reads.rep a).add .one).le ((Reads.rep a).exp ha) (.of_forall (Real.add_one_le_exp _))

theorem exp_le_exp (hb : ExpOK b) (h : a ≤ b) : exp a ≤ exp b := by
  rcases h.lt_or_eq with lt|rfl
  · exact ((Reads.rep a).exp (hb.of_le h)).le ((Reads.rep b).exp hb)
      (((Reads.rep a).ev_lt (.rep b) lt).mono fun e => Real.exp_le_exp.mpr e.le)
  · exact le_rfl

theorem exp_lt_exp (hb : ExpOK b) (pos : 0 < exp b) (h : a < b) : exp a < exp b := by
  have ha := hb.of_le h.le
  rcases (exp_nonneg ha).eq_or_lt with e|pos'
  · exact e ▸ pos
  · exact (lt_mul_of_one_lt_left pos' (lt_add_of_pos_left _ (sub_pos.mpr h))).trans_le
      (exp_tangent (.rep a) (.rep b) ((Reads.rep a).exp ha) ((Reads.rep b).exp hb))

theorem exp_inj (ha : ExpOK a) (hb : ExpOK b) (pos : 0 < exp b) (h : exp a = exp b) :
    a = b := by
  rcases lt_trichotomy a b with l|e|l
  · exact ((exp_lt_exp hb pos l).ne h).elim
  · exact e
  · exact ((exp_lt_exp ha (h.symm ▸ pos) l).ne h.symm).elim

end K

/-! ### Logarithm -/

private theorem nz (hx : Reads a x) (ha : a ≠ 0) : Ev (x ≠ 0) :=
  nz_of_not_flat (mt hx.flat_iff.mp ha)

private theorem exp_log_exists (hx : Reads a x) (ha : a ≠ 0) :
    ∃ b : K, Reads b (Real.log x) ∧ ExpOK b ∧ b.exp = |a| := by
  have hm : Moderate (Real.log x) := by
    refine (hx.abs.moderate.add (hx.inv ha).abs.moderate).of_bound (.of_abs_le (.of_forall ?_))
    intro i
    have h (z : ℝ) : Real.log z ≤ |z| := by
      simpa only [Real.log_abs] using Real.log_le_self (abs_nonneg z)
    refine (abs_le'.mpr ⟨(h _).trans (le_add_of_nonneg_right (abs_nonneg _)), ?_⟩).trans
      (le_abs_self (|x| + |x⁻¹|))
    rw [← Real.log_inv]
    exact (h _).trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨b,hb⟩ := hm.exists_value
  have hab : Reads |a| (Real.exp (Real.log x)) :=
    hx.abs.congr ((nz hx ha).mono fun e => (Real.exp_log_eq_abs e).symm)
  have ok := hb.expOK_iff.mpr hab.moderate
  exact ⟨b,hb,ok,(hb.exp ok).uniq hab⟩

/-- Logarithm of absolute value; vanishing at zero. -/
def K.log (a : K) : K := if a = 0 then 0 else K.of (Real.log (rep a))

@[simp] theorem K.log_zero : log 0 = 0 := by simp [log]

theorem ExpOK.log (a : K) : ExpOK a.log := by
  by_cases ha : a = 0
  · rw [ha,K.log_zero]
    exact .zero
  obtain ⟨b,hb,ok,_⟩ := exp_log_exists (.rep a) ha
  rwa [K.log, ite_eq_right ha, hb.of_eq]

theorem K.exp_log_eq_abs (ha : a ≠ 0) : exp (log a) = |a| := by
  obtain ⟨b,hb,_,e⟩ := exp_log_exists (.rep a) ha
  rwa [log, ite_eq_right ha, hb.of_eq]

theorem Reads.log (hx : Reads a x) (ha : a ≠ 0) : Reads a.log (Real.log x) := by
  obtain ⟨b,hb,ok,e⟩ := exp_log_exists hx ha
  have h := K.exp_log_eq_abs ha
  rwa [K.exp_inj (.log a) ok (e.symm ▸ abs_pos.mpr ha) (h.trans e.symm)]

namespace K

@[simp] theorem log_real (r : ℝ) : log (real r) = real (Real.log r) := by
  by_cases h : r = 0
  · simp [h]
  exact ((Reads.real r).log ((map_ne_zero real).mpr h)).uniq (.real _)

@[simp] theorem log_one : log 1 = 0 := by simpa using log_real 1

theorem exp_log (ha : 0 < a) : exp (log a) = a :=
  (exp_log_eq_abs ha.ne').trans (abs_of_pos ha)

theorem log_exp (ha : ExpOK a) (pos : 0 < exp a) : log (exp a) = a :=
  exp_inj (.log _) ha pos (exp_log pos)

@[simp] theorem log_abs (a : K) : log |a| = log a := by
  by_cases h : a = 0
  · simp [h]
  rw [← exp_log_eq_abs h]
  exact log_exp (.log _) ((exp_log_eq_abs h).symm ▸ abs_pos.mpr h)

@[simp] theorem log_neg (a : K) : log (-a) = log a := by
  rw [← log_abs, abs_neg, log_abs]

theorem log_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    log (a*b) = log a + log b :=
  (((Reads.rep a).mul (.rep b)).log (mul_ne_zero ha hb)).eq
    (((Reads.rep a).log ha).add ((Reads.rep b).log hb))
    (((nz (.rep a) ha).and (nz (.rep b) hb)).mono fun e => Real.log_mul e.1 e.2)

@[simp] theorem log_inv (a : K) : log (a⁻¹) = -log a := by
  by_cases h : a = 0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← log_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, log_one]

theorem log_div (ha : a ≠ 0) (hb : b ≠ 0) :
    log (a/b) = log a - log b := by
  rw [div_eq_mul_inv, log_mul ha (inv_ne_zero hb), log_inv, sub_eq_add_neg]

theorem log_pow (a : K) (n : ℕ) : log (a^n) = n * log a := by
  by_cases h : a = 0
  · cases n <;> simp [h]
  exact (((Reads.rep a).pow n).log (pow_ne_zero _ h)).eq
    ((Reads.natCast n).mul ((Reads.rep a).log h)) (.of_forall (Real.log_pow ..))

theorem log_lt_log (ha : 0 < a) (h : a < b) : log a < log b := by
  by_contra! g
  have := exp_le_exp (.log a) g
  rw [exp_log ha, exp_log (ha.trans h)] at this
  exact h.not_ge this

theorem log_le_log (ha : 0 < a) (h : a ≤ b) : log a ≤ log b :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun l => (log_lt_log ha l).le)

theorem exp_le_iff (ha : ExpOK a) (hb : 0 < b) : exp a ≤ b ↔ a ≤ log b := by
  refine ⟨fun h => ?_, fun h => (exp_le_exp (.log b) h).trans_eq (exp_log hb)⟩
  by_contra! lt
  have pos : 0 < exp a :=
    hb.trans_le ((exp_log hb).symm.trans_le (exp_le_exp ha lt.le))
  exact ((exp_log hb).symm.trans_lt (exp_lt_exp ha pos lt)).not_ge h

theorem exp_lt_iff (ha : ExpOK a) (hb : 0 < b) : exp a < b ↔ a < log b :=
  ⟨fun lt => lt_of_not_ge fun g =>
    lt.not_ge ((exp_log hb).symm.trans_le (exp_le_exp ha g)),
   fun lt => (exp_lt_exp (.log b) (hb.trans_eq (exp_log hb).symm) lt).trans_eq (exp_log hb)⟩

end K

theorem expOK_iff : ExpOK a ↔ ∃ p, a ≤ (mon p).log := by
  constructor
  · intro ha
    obtain ⟨p,hp⟩ := exists_lt_mon a.exp
    exact ⟨p,(K.exp_le_iff ha (mon_pos p)).mp hp.le⟩
  · rintro ⟨p,hp⟩
    exact (ExpOK.log _).of_le hp

namespace K

theorem price_exp_iff (ha : ExpOK a) :
    Price p a.exp ↔ ∀ q, q < p → a < (mon q).log := by
  simp only [price_mon_all_iff, abs_of_nonneg (exp_nonneg ha), exp_lt_iff ha (mon_pos _)]

theorem exp_pos_iff (ha : ExpOK a) : 0 < exp a ↔ ExpOK (-a) := by
  constructor
  · intro h
    have := ExpOK.log (a.exp)⁻¹
    rwa [log_inv, log_exp ha h] at this
  · intro h
    refine (exp_nonneg ha).lt_of_ne ?_
    have e := exp_add ha h
    intro g
    rw [add_neg_cancel, exp_zero, ← g, zero_mul] at e
    exact one_ne_zero e

theorem exp_neg (ha : ExpOK a) (pos : 0 < exp a) : exp (-a) = (exp a)⁻¹ :=
  (inv_eq_of_mul_eq_one_right ((exp_add ha ((exp_pos_iff ha).mp pos)).symm.trans
    (by rw [add_neg_cancel, exp_zero]))).symm

/-- Logarithmic size of the zoom. -/
@[expose] def logSize : K := (mon (-1)).log

end K

theorem Reads.logSize : Reads K.logSize (Real.log Zoom.big) := by
  simpa only [K.logSize, stepR, neg_neg, Real.rpow_one] using
    ((Reads.mon (-1)).log (mon_pos _).ne')

theorem K.real_lt_logSize (r : ℝ) : real r < logSize :=
  (real_strictMono (lt_add_one r)).trans_le
    ((Reads.real _).le .logSize ((Zoom.huge.log _ (.const _)).mono le_of_lt))

theorem K.logSize_pos : 0 < logSize := by simpa using real_lt_logSize 0

theorem K.log_mon (p : ℝ) : (mon p).log = -(real p) * logSize :=
  ((Reads.mon p).log (mon_pos _).ne').eq
    ((Reads.real p).neg.mul .logSize)
    (.of_forall (Real.log_rpow Zoom.big_pos _))

theorem ExactPrice.logSize : ExactPrice 0 K.logSize := by
  have h : (1:K) < K.logSize := by simpa using K.real_lt_logSize 1
  refine ⟨Reads.logSize.price_iff.mpr ?_, ExactPrice.one.low.of_abs_le ?_⟩
  · simp only [stepR_zero]
    exact Zoom.huge.log_subpow
  · rw [abs_one]
    exact h.le.trans (le_abs_self _)

private theorem price_log_mon (p : ℝ) : Price 0 (mon p).log := by
  simpa only [add_zero, K.log_mon] using (Price.real p).neg.mul ExactPrice.logSize.price

theorem Price.log (a : K) : Price 0 a.log := by
  by_cases ha : a = 0
  · rw [ha,K.log_zero]
    exact .zero
  rw [← K.log_abs]
  have pos := abs_pos.mpr ha
  rcases le_total 0 |a|.log with h|h
  · obtain ⟨p,hp⟩ := exists_lt_mon |a|
    exact (price_log_mon p).of_le h (K.log_le_log pos hp.le)
  · obtain ⟨p,hp⟩ := exists_mon_lt pos
    rw [← price_neg_iff]
    exact (price_log_mon p).neg.of_le (neg_nonneg.mpr h)
      (neg_le_neg (K.log_le_log (mon_pos p) hp.le))

theorem Price.exp (h : a ≤ (ZoomCalc.mon p).log) : Price p a.exp :=
  let ha := (ExpOK.log _).of_le h
  (Price.mon _).of_le (K.exp_nonneg ha) ((K.exp_le_iff ha (mon_pos _)).mpr h)

/-- An operation which, unlike log alone, is liftable globally. -/
@[expose] def K.rlog (a : K) : K := a * a.log

theorem Price.rlog (h : Price p a) : Price p a.rlog := by
  simpa only [add_zero, K.rlog] using h.mul (.log _)

omit [Zoom] in
private theorem rlog_le {z : ℝ} (h : |z| < 1) : |z * Real.log z| ≤ 2 * √|z| := by
  rw [abs_mul, ← Real.log_abs,
    abs_of_nonpos (Real.log_nonpos (abs_nonneg z) h.le), ← Real.log_inv]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_rpow_div (inv_nonneg.mpr (abs_nonneg z)) (by norm_num : (0:ℝ) < 1/2))
    (abs_nonneg z))
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
  by_cases hz : z = 0
  · simp [hz]
  have hp : 0 < √|z| := Real.sqrt_pos.mpr (abs_pos.mpr hz)
  field_simp
  rw [Real.sq_sqrt (abs_nonneg _)]

theorem Reads.rlog (hx : Reads a x) : Reads a.rlog (x * Real.log x) := by
  by_cases ha : a = 0
  · subst a
    rw [K.rlog, zero_mul, reads_zero_iff]
    have h : Flat (2 * √|x|) := reads_zero_iff.mp (by
      simpa using (Reads.ofNat (A:=K) 2).mul hx.abs.sqrt)
    refine h.of_bound (.of_abs_le ?_)
    have h' : Ev (|x| < 1) := hx.abs.ev_lt .one (by simp)
    exact h'.mono fun g => (rlog_le g).trans (le_abs_self _)
  · exact hx.mul (hx.log ha)

/-! ### Complex exponential -/

variable {z w : KC} {u : Hy ℂ}

/-- Exponential where moderate (criterion on the real part). -/
@[expose] def KC.exp (z : KC) : KC := ofK z.re.exp * phase z.im

theorem Reads.cexp (hu : Reads z u) (h : ExpOK z.re) : Reads z.exp (Complex.exp u) :=
  ((hu.re.exp h).ofK.mul hu.im.phase).congr (.of_forall (by
    intro
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]))

namespace KC

@[simp] theorem exp_complex (c : ℂ) : exp (complex c) = complex (Complex.exp c) :=
  ((Reads.complex c).cexp (by rw [complex_re]; exact .real _)).uniq (.complex _)

@[simp] theorem exp_zero : exp 0 = 1 := by simp [exp]
@[simp] theorem exp_ofK (a : K) : exp (ofK a) = a.exp := by simp [exp]
@[simp] theorem exp_ofK_mul_I (a : K) : exp (ofK a * I) = phase a := by simp [exp]

theorem abs_exp (h : ExpOK z.re) : z.exp.abs = z.re.exp := by
  simp [exp, abs_of_nonneg (K.exp_nonneg h)]

theorem exp_add (h : ExpOK z.re) (g : ExpOK w.re) : exp (z+w) = exp z * exp w := by
  simp only [exp, add_re, add_im, K.exp_add h g, ofK_mul, phase_add]
  exact mul_mul_mul_comm ..

@[simp] theorem conj_exp (z : KC) : conj z.exp = (conj z).exp := by simp [exp]

end KC

/-! ## Cutoffs -/

namespace K

/-- Exponential cutoff ingredient. -/
@[expose] def flatGlue (a : K) : K :=
  if a ≤ 0 then 0 else exp (-a⁻¹)

theorem flatGlue_zero (h : a ≤ 0) : flatGlue a = 0 := ite_eq_left h

theorem flatGlue_pos_case (h : 0 < a) : flatGlue a = exp (-a⁻¹) := ite_eq_right h.not_ge

theorem flatGlue_nonneg (a : K) : 0 ≤ flatGlue a := by
  rcases le_or_gt a 0 with h|h
  · exact (flatGlue_zero h).ge
  · rw [flatGlue_pos_case h]
    exact exp_nonneg (.of_nonpos (by simpa using h.le))

/-- It also vanishes on the positive side, if inside `delta`. -/
theorem flatGlue_small (h : High 0 a) : flatGlue a = 0 := by
  rcases le_or_gt a 0 with le|lt
  · exact flatGlue_zero le
  rw [flatGlue_pos_case lt]
  by_contra nz
  have lh : (-a⁻¹).exp.log = -a⁻¹ :=
    let ok : ExpOK (-a⁻¹) := .of_nonpos (by simpa using lt.le)
    log_exp ok ((exp_nonneg ok).lt_of_ne (Ne.symm nz))
  have q := Price.log (-a⁻¹).exp
  rw [lh, price_neg_iff] at q
  exact ExactPrice.one.low (A:=K) (by
    simpa only [mul_inv_cancel₀ lt.ne', add_zero] using h.mul_price q)

end K

omit [Zoom] in
private theorem glue_bound (x : ℝ) : |expNegInvGlue x| ≤ |x| := by
  rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
  rcases le_or_gt x 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h]
    exact abs_nonneg _
  rw [expNegInvGlue, ite_eq_right h.not_ge, Real.exp_neg, abs_of_pos h,
    inv_le_comm₀ (Real.exp_pos _) h]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

theorem Reads.flatGlue (hx : Reads a x) : Reads a.flatGlue (expNegInvGlue x) := by
  rcases lt_trichotomy a 0 with l|e|r
  · rw [K.flatGlue_zero l.le]
    exact Reads.zero.congr ((hx.ev_lt .zero l).mono fun h =>
      (expNegInvGlue.zero_of_nonpos h.le).symm)
  · rw [K.flatGlue_zero e.le, reads_zero_iff]
    exact (hx.flat_iff.mpr e).of_bound (.of_abs_le (.of_forall (glue_bound _)))
  · rw [K.flatGlue_pos_case r]
    exact ((hx.inv r.ne').neg.exp (.of_nonpos (by simpa using r.le))).congr
      ((hx.ev_pos r).mono fun h => (ite_eq_right h.not_ge).symm)

namespace K

@[simp] theorem flatGlue_real (c : ℝ) : flatGlue (real c) = real (expNegInvGlue c) :=
  (Reads.real c).flatGlue.uniq (.real _)

theorem flatGlue_mono : Monotone flatGlue := by
  intro a b h
  rcases h.lt_or_eq with l|rfl
  · exact (Reads.rep a).flatGlue.le (Reads.rep b).flatGlue
      (((Reads.rep a).ev_lt (.rep b) l).mono fun e => expNegInvGlue.monotone e.le)
  · exact le_rfl

theorem flatGlue_le (a : K) : flatGlue a ≤ 1 := by
  rcases le_or_gt a 0 with h|h
  · rw [flatGlue_zero h]
    exact zero_le_one
  rw [flatGlue_pos_case h, ← exp_zero]
  exact exp_le_exp .zero (by simpa using h.le)

end K

theorem Price.flatGlue (a : K) : Price 0 a.flatGlue :=
  Price.one.of_le (K.flatGlue_nonneg _) (K.flatGlue_le _)

theorem Low.glue_denom (a : K) : Low 0 (a.flatGlue + (1-a).flatGlue) := by
  have half : Low 0 (K.flatGlue (1/2)) := by
    have := ExactPrice.real (expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ) < 1/2)).ne'
    simpa only [← K.flatGlue_real, map_div₀, map_one, map_ofNat] using this.low
  refine half.of_abs_le ?_
  rw [abs_of_nonneg (K.flatGlue_nonneg _)]
  apply le_trans _ (le_abs_self _)
  rcases le_total (1/2) a with h|h
  · exact (K.flatGlue_mono h).trans (le_add_of_nonneg_right (K.flatGlue_nonneg _))
  · have l : 1/2 ≤ 1 - a := by linarith only [h]
    exact (K.flatGlue_mono l).trans (le_add_of_nonneg_left (K.flatGlue_nonneg _))

/-- The smooth cutoff of the real calculus, now over `K`. -/
@[expose] def K.smoothTransition (a : K) : K :=
  a.flatGlue / (a.flatGlue + (1-a).flatGlue)

theorem Reads.smoothTransition (hx : Reads a x) :
    Reads a.smoothTransition (Real.smoothTransition x) :=
  hx.flatGlue.div (hx.flatGlue.add (one.sub hx).flatGlue) (Low.glue_denom a).ne_zero

namespace K.smoothTransition

@[simp] theorem real (c : ℝ) :
    smoothTransition (real c) = real (Real.smoothTransition c) :=
  (Reads.real c).smoothTransition.uniq (.real _)

theorem zero_of_nonpos (h : a ≤ 0) : smoothTransition a = 0 := by
  rw [smoothTransition, flatGlue_zero h, zero_div]

theorem zero_of_small (h : High 0 a) : smoothTransition a = 0 := by
  rw [smoothTransition, flatGlue_small h, zero_div]

theorem one_sub (a : K) : smoothTransition (1-a) = 1 - smoothTransition a := by
  rw [eq_sub_iff_add_eq, smoothTransition, smoothTransition, sub_sub_cancel]
  rw [add_comm (flatGlue (1-a)), ← add_div, add_comm (flatGlue (1-a)),
    div_self (Low.glue_denom a).ne_zero]

theorem one_of_one_le (h : 1 ≤ a) : smoothTransition a = 1 :=
  (sub_eq_zero.mp ((one_sub a).symm.trans (zero_of_nonpos (sub_nonpos.mpr h)))).symm

theorem one_of_small (h : High 0 (1-a)) : smoothTransition a = 1 :=
  (sub_eq_zero.mp ((one_sub a).symm.trans (zero_of_small h))).symm

@[simp] theorem zero : smoothTransition 0 = 0 := zero_of_nonpos le_rfl
@[simp] theorem one : smoothTransition 1 = 1 := one_of_one_le le_rfl

theorem monotone : Monotone smoothTransition := by
  intro a b h
  rcases h.lt_or_eq with l|rfl
  · exact (Reads.rep a).smoothTransition.le (Reads.rep b).smoothTransition
      (((Reads.rep a).ev_lt (.rep b) l).mono fun e => Real.smoothTransition.monotone e.le)
  · exact le_rfl

theorem nonneg (a : K) : 0 ≤ smoothTransition a :=
  (Reads.rep a).smoothTransition.nonneg (.of_forall (Real.smoothTransition.nonneg _))

theorem le_one (a : K) : smoothTransition a ≤ 1 :=
  (Reads.rep a).smoothTransition.le .one (.of_forall (Real.smoothTransition.le_one _))

end K.smoothTransition

theorem Price.smoothTransition (a : K) : Price 0 a.smoothTransition :=
  Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)

/-! ## Liftability -/

namespace LiftsOn
variable {A R : Type} [Reps A R] {U : Set A} {f : A → K}

theorem exp (h : LiftsOn f U) (d : ∀ a ∈ U, ExpOK (f a)) :
    LiftsOn (fun a => (f a).exp) U :=
  ⟨fun x => Real.exp (h.model x), fun _ ha _ hx => (h.models ha hx).exp (d _ ha)⟩

theorem cexp {f : A → KC} (h : LiftsOn f U) (d : ∀ a ∈ U, ExpOK (f a).re) :
    LiftsOn (fun a => (f a).exp) U :=
  ⟨fun x => Complex.exp (h.model x), fun _ ha _ hx => (h.models ha hx).cexp (d _ ha)⟩

theorem log (h : LiftsOn f U) (d : ∀ a ∈ U, f a ≠ 0) :
    LiftsOn (fun a => (f a).log) U :=
  ⟨fun x => Real.log (h.model x), fun _ ha _ hx => (h.models ha hx).log (d _ ha)⟩

theorem rlog (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).rlog) U :=
  ⟨fun x => h.model x * Real.log (h.model x), fun _ ha _ hx => (h.models ha hx).rlog⟩

theorem flatGlue (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).flatGlue) U :=
  ⟨fun x => expNegInvGlue (h.model x), fun _ ha _ hx => (h.models ha hx).flatGlue⟩

theorem smoothTransition (h : LiftsOn f U) :
    LiftsOn (fun a => (f a).smoothTransition) U :=
  ⟨fun x => Real.smoothTransition (h.model x), fun _ ha _ hx => (h.models ha hx).smoothTransition⟩

end LiftsOn

end

/-! ## Regularity and derivative contract

In the Arc rules, round widths (`Price`, not `High`) suffice on the
increments. This is thanks to the strict improvement for arcs from
the Schwarz principle. For the trigonometric functions there are no
constraints on how large the central argument can be.

For the complex square root, stay in the right half-plane; the width
condition need only be relative to the argument itself, not relative
to its real part.
-/

class ElemTheory : Prop where
  arc_sin : ∀ [Zoom] {f : K → K}, Arc f →
      (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => K.sin (f t))
  arc_cos : ∀ [Zoom] {f : K → K}, Arc f →
      (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => K.cos (f t))
  arc_phase : ∀ [Zoom] {f : K → K}, Arc f →
      (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => KC.phase (f t))
  arc_wave : ∀ [Zoom] {f : K → K}, Arc f →
      (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => KC.wave (f t))
  arc_exp : ∀ [Zoom] {f : K → K}, Arc f →
      ExpOK (f 0) → (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => K.exp (f t))
  arc_cexp : ∀ [Zoom] {f : K → KC}, Arc f →
      ExpOK (f 0).re → (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => KC.exp (f t))
  arc_sqrt : ∀ [Zoom] {p : ℝ} {f : K → K}, Arc f →
      Low p (f 0) → (∀ t ∈ delta, Price p (f t - f 0)) →
      Arc (fun t => K.sqrt (f t))
  arc_log : ∀ [Zoom] {p : ℝ} {f : K → K}, Arc f →
      Low p (f 0) → (∀ t ∈ delta, Price p (f t - f 0)) →
      Arc (fun t => K.log (f t))
  arc_rlog : ∀ [Zoom] {p : ℝ} {f : K → K}, Arc f →
      Low p (f 0) → (∀ t ∈ delta, Price p (f t - f 0)) →
      Arc (fun t => K.rlog (f t))
  arc_norm : ∀ [Zoom] {p : ℝ} {f : K → KC}, Arc f →
      Low p (f 0) → (∀ t ∈ delta, Price p (f t - f 0)) →
      Arc (fun t => KC.abs (f t))
  arc_csqrt : ∀ [Zoom] {p : ℝ} {f : K → KC}, Arc f →
      Low p (f 0) → (∀ t ∈ delta, Price p (f t - f 0)) →
      (∀ t ∈ delta, 0 < (f t).re) →
      Arc (fun t => KC.sqrt (f t))
  arc_flatGlue : ∀ [Zoom] {f : K → K}, Arc f →
      (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => K.flatGlue (f t))
  arc_smoothTransition : ∀ [Zoom] {f : K → K}, Arc f →
      (∀ t ∈ delta, Price 0 (f t - f 0)) →
      Arc (fun t => K.smoothTransition (f t))

  dif_sin : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v →
      HasDifZ (fun t => K.sin (f t)) x u ((f x).cos * v)
  dif_cos : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v →
      HasDifZ (fun t => K.cos (f t)) x u (-(f x).sin * v)
  dif_phase : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v →
      HasDifZ (fun t => KC.phase (f t)) x u (KC.phase (f x) * KC.I * v)
  dif_wave : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v →
      HasDifZ (fun t => KC.wave (f t)) x u (KC.wave (f x) * KC.I * (2 * (K.pi : KC)) * v)
  dif_exp : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v → ExpOK (f x) →
      HasDifZ (fun t => K.exp (f t)) x u ((f x).exp * v)
  dif_cexp : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → KC} {x u : A} {v : KC}, HasDifZ f x u v → ExpOK (f x).re →
      HasDifZ (fun t => KC.exp (f t)) x u ((f x).exp * v)
  dif_sqrt : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v → 0 < (f x) →
      HasDifZ (fun t => K.sqrt (f t)) x u (v / (2 * (f x).sqrt))
  dif_log : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v → (f x) ≠ 0 →
      HasDifZ (fun t => K.log (f t)) x u (v / (f x))
  dif_rlog : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → K} {x u : A} {v : K}, HasDifZ f x u v → (f x) ≠ 0 →
      HasDifZ (fun t => K.rlog (f t)) x u (((f x).log + 1) * v)
  dif_norm : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → KC} {x u : A} {v : KC}, HasDifZ f x u v → (f x) ≠ 0 →
      HasDifZ (fun t => KC.abs (f t)) x u (((f x).re * v.re + (f x).im * v.im) / (f x).abs)
  dif_csqrt : ∀ [Zoom] {A : Type} [Add A] [SMul K A]
      {f : A → KC} {x u : A} {v : KC}, HasDifZ f x u v → 0 < (f x).re →
      HasDifZ (fun t => KC.sqrt (f t)) x u (v / (2 * (f x).sqrt))

alias Arc.sin := ElemTheory.arc_sin
alias Arc.cos := ElemTheory.arc_cos
alias Arc.phase := ElemTheory.arc_phase
alias Arc.wave := ElemTheory.arc_wave
alias Arc.exp := ElemTheory.arc_exp
alias Arc.cexp := ElemTheory.arc_cexp
alias Arc.sqrt := ElemTheory.arc_sqrt
alias Arc.log := ElemTheory.arc_log
alias Arc.rlog := ElemTheory.arc_rlog
alias Arc.norm := ElemTheory.arc_norm
alias Arc.csqrt := ElemTheory.arc_csqrt
alias Arc.flatGlue := ElemTheory.arc_flatGlue
alias Arc.smoothTransition := ElemTheory.arc_smoothTransition

alias HasDifZ.sin := ElemTheory.dif_sin
alias HasDifZ.cos := ElemTheory.dif_cos
alias HasDifZ.phase := ElemTheory.dif_phase
alias HasDifZ.wave := ElemTheory.dif_wave
alias HasDifZ.exp := ElemTheory.dif_exp
alias HasDifZ.cexp := ElemTheory.dif_cexp
alias HasDifZ.sqrt := ElemTheory.dif_sqrt
alias HasDifZ.log := ElemTheory.dif_log
alias HasDifZ.rlog := ElemTheory.dif_rlog
alias HasDifZ.norm := ElemTheory.dif_norm
alias HasDifZ.csqrt := ElemTheory.dif_csqrt

/-! ### Direct versions -/

section

variable [Zoom] {p : ℝ}

private theorem hid {A : Type} [Prices A] [AddCommGroup A] [Module K A] [PriceGroup A]
    {x v : A} : HasDifZ id x v v := by
  intro q
  refine ⟨0, fun t _ h => ?_⟩
  rw [id, id, add_sub_cancel_left, inv_smul_smul₀ h, sub_self]
  exact .zero

private theorem zero_delta : 0 ∈ delta := High.zero

section
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
  {a : A} {f : K → A}

private theorem widths (h : Set.MapsTo f delta (disc p a)) :
    ∀ t ∈ delta, Price p (f t - f 0) :=
  fun _ ht => (High.sub_trans (h ht) (High.sub_symm (h zero_delta))).price

private theorem low_start (h : Set.MapsTo f delta (disc p a)) (ha : Low p a) :
    Low p (f 0) := by
  simpa using ha.add (show High p (f 0 - a) from h zero_delta)

end

theorem ExpOK.disc {a b : K} (h : ExpOK a) (hw : b ∈ disc 0 a) : ExpOK b := by
  simpa using h.add (High.expOK hw)

private theorem cexp_disc {a : KC} {f : K → KC} (ha : ExpOK a.re)
    (h : Set.MapsTo f delta (disc 0 a)) :
    ExpOK (f 0).re :=
  ha.disc (by
    have g := High.re (h zero_delta)
    rwa [KC.sub_re] at g)

variable [ElemTheory]

theorem hol_sin (a : K) : Hol K.sin (disc 0 a) :=
  fun _ g h => g.sin (widths h)

theorem hol_cos (a : K) : Hol K.cos (disc 0 a) :=
  fun _ g h => g.cos (widths h)

theorem hol_phase (a : K) : Hol KC.phase (disc 0 a) :=
  fun _ g h => g.phase (widths h)

theorem hol_wave (a : K) : Hol KC.wave (disc 0 a) :=
  fun _ g h => g.wave (widths h)

theorem hol_exp {a : K} (ha : ExpOK a) : Hol K.exp (disc 0 a) :=
  fun _ g h => g.exp (ha.disc (h zero_delta)) (widths h)

theorem hol_cexp {a : KC} (ha : ExpOK a.re) : Hol KC.exp (disc 0 a) :=
  fun _ g h => g.cexp (cexp_disc ha h) (widths h)

theorem hol_sqrt {a : K} (ha : Low p a) : Hol K.sqrt (disc p a) :=
  fun _ g h => g.sqrt (low_start h ha) (widths h)

theorem hol_log {a : K} (ha : Low p a) : Hol K.log (disc p a) :=
  fun _ g h => g.log (low_start h ha) (widths h)

theorem hol_rlog {a : K} (ha : Low p a) : Hol K.rlog (disc p a) :=
  fun _ g h => g.rlog (low_start h ha) (widths h)

theorem hol_norm {a : KC} (ha : Low p a) : Hol KC.abs (disc p a) :=
  fun _ g h => g.norm (low_start h ha) (widths h)

theorem hol_flatGlue (a : K) : Hol K.flatGlue (disc 0 a) :=
  fun _ g h => g.flatGlue (widths h)

theorem hol_smoothTransition (a : K) : Hol K.smoothTransition (disc 0 a) :=
  fun _ g h => g.smoothTransition (widths h)

theorem hol_csqrt {a : KC} (ha : Low p a) :
    Hol KC.sqrt (disc p a ∩ {z | 0 < z.re}) := by
  intro f hf h
  have h' : Set.MapsTo f delta (disc p a) := fun _ ht => (h ht).1
  exact hf.csqrt (low_start h' ha) (widths h') (fun _ ht => (h ht).2)

theorem hasDifZ_sin (a v : K) :
    HasDifZ K.sin a v (a.cos * v) :=
  (hid (x:=a) (v:=v)).sin

theorem hasDifZ_cos (a v : K) :
    HasDifZ K.cos a v (-a.sin * v) :=
  (hid (x:=a) (v:=v)).cos

theorem hasDifZ_phase (a v : K) :
    HasDifZ KC.phase a v (KC.phase a * KC.I * v) :=
  (hid (x:=a) (v:=v)).phase

theorem hasDifZ_wave (a v : K) :
    HasDifZ KC.wave a v (KC.wave a * KC.I * (2 * (K.pi : KC)) * v) :=
  (hid (x:=a) (v:=v)).wave

theorem hasDifZ_exp {a : K} (ha : ExpOK a) (v : K) :
    HasDifZ K.exp a v (a.exp * v) :=
  (hid (x:=a) (v:=v)).exp ha

theorem hasDifZ_cexp {a : KC} (ha : ExpOK a.re) (v : KC) :
    HasDifZ KC.exp a v (a.exp * v) :=
  (hid (x:=a) (v:=v)).cexp ha

theorem hasDifZ_sqrt {a : K} (ha : 0 < a) (v : K) :
    HasDifZ K.sqrt a v (v / (2 * a.sqrt)) :=
  (hid (x:=a) (v:=v)).sqrt ha

theorem hasDifZ_log {a : K} (ha : a ≠ 0) (v : K) :
    HasDifZ K.log a v (v / a) :=
  (hid (x:=a) (v:=v)).log ha

theorem hasDifZ_rlog {a : K} (ha : a ≠ 0) (v : K) :
    HasDifZ K.rlog a v ((a.log + 1) * v) :=
  (hid (x:=a) (v:=v)).rlog ha

theorem hasDifZ_norm {a : KC} (ha : a ≠ 0) (v : KC) :
    HasDifZ KC.abs a v ((a.re * v.re + a.im * v.im) / a.abs) :=
  (hid (x:=a) (v:=v)).norm ha

theorem hasDifZ_csqrt {a : KC} (ha : 0 < a.re) (v : KC) :
    HasDifZ KC.sqrt a v (v / (2 * a.sqrt)) :=
  (hid (x:=a) (v:=v)).csqrt ha

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
