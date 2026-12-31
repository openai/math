module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Arithmetic and clocks for optics

The main hypotheses (`Wave.Valid`) include validity of the underlying
calendar, so all calendar results (e.g. yearly lattice refinements, or
bounds on the X-width of a year) can be used here. We specialize
some of them to wave parameters, with further consequences:

* basic price hints (like `Wave.Valid.ladder`);
* smallness estimates which continue to hold even when the base
  scale is not infinitesimal at the current zoom (late desk);
* turn and loop translations viewed as time shifts on the legacy
  lattice. Thus for instance we can make legacy inputs periodic on
  the longer time scale now required. This includes the very first year:
  while the requested translations typically use shorter times then,
  the shift by the passive phase contributes as well.
* domains (bands of inclinations on which we ask for normalization).
  The domains buffered by mist are usable for isotropic
  estimates around *each* point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open Ultra ZoomCalc Set

namespace Wave
variable [Request] [Design] [Forecast] [Block] [Zoom] [Bell] [AlmanacTables]
variable {a : Wave}

/-- Mass fee. -/
abbrev mw (a : Wave) : ℝ := a.p.dw * s 800

/-- Extra period fee. -/
def premium (a : Wave) : ℝ :=
  if a.y.age.val ≤ 20 then 0 else - Calendar.feeOf a.p.multiple

namespace Valid
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] (h : a.Valid)
include h
open Stage Desk Calendar

/-! ### Scale readings -/

theorem read_base : Reads a.p.d (a.p.atWorld ADS.d) := by
  obtain ⟨_, _, _, _, i, _, _, hp, _⟩ := h.fits
  rw [hp]
  exact scale_read

theorem base : Stamp a.p.dw a.p.d := by
  obtain ⟨_, _, _, _, i, _, _, hp, _⟩ := h.fits
  rw [hp]
  exact stamp_scale

theorem small : 0 < a.p.d ∧ a.p.d ≤ 0.5 := by
  suffices h' : ∀ [UIdx], ADS.d ≤ 0.5 by
    have := h.read_base.le (.real 0.5) (.of_forall (fun [_] => @h' a.p.world))
    exact ⟨h.base.pos, by kgrow [this]⟩
  intro i
  have hh : (1:ℝ) ≤ -Real.log ADS.d := by simpa using! Block.tiny.log (Nat.zero_le _)
  rw [← Real.log_le_log_iff d_pos (by norm_num)]
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [show (0.5:ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  linarith

theorem read_pow (e : ℝ) : Reads (a.p.pow e) (a.p.atWorld (ADS.d ^ e)) := by
  obtain ⟨_, _, _, _, i, _, _, hp, _⟩ := h.fits
  rw [hp]
  exact (read_power _).1

theorem pow (e : ℝ) : Stamp (a.p.dw * e) (a.p.pow e) := by
  obtain ⟨_, _, _, _, i, _, _, hp, _⟩ := h.fits
  rw [hp]
  exact (read_power _).2

theorem dp (q : ℚ) : Stamp (a.p.dw * s q) (a.d q) := h.pow _

theorem d_eq (q : ℚ) : a.d q = a.p.d ^ s q :=
  (h.read_pow _).uniq ((h.read_base.pow _).congr (.of_forall (Real.rpow_natCast _ _).symm))

theorem m_eq : a.p.m = a.p.d ^ s 800 := h.d_eq _

theorem h_eq : a.p.h = a.p.d ^ s 400 := h.d_eq _

theorem pow_add (x y : ℝ) : a.p.pow (x+y) = a.p.pow x * a.p.pow y :=
  (h.read_pow _).uniq (((h.read_pow x).mul (h.read_pow y)).congr
    (.of_forall fun [_] => (Real.rpow_add (by let := a.p.world; exact d_pos) _ _).symm))

theorem s_eq_pow : a.p.s = a.p.pow T.sVal := by
  suffices g : ∀ [UIdx], ADS.d ^ T.sVal = photonWidth from
    ((h.read_pow _).congr (.of_forall fun [_] => @g a.p.world)).of_eq
  intro
  exact Real.rpow_sub d_pos ..

theorem s_eq : a.p.s = a.p.d ^ s 400 / K.sqrt (a.p.d ^ s 300) := by
  rw [h.s_eq_pow, ← h.d_eq, ← h.d_eq]
  suffices hb : K.sqrt (a.d 300) = a.p.pow T.εVal by
    rw [hb, eq_div_iff (h.pow _).ne_zero, ← h.pow_add,
      show T.sVal + T.εVal = T.hVal by exact sub_add_cancel ..]
  apply (h.read_pow _).sqrt.uniq
  refine (h.read_pow _).congr (.of_forall fun [_] => ?_)
  suffices g : ∀ [UIdx], ADS.d ^ T.εVal = √(ADS.d ^ (s 300 : ℝ)) from @g a.p.world
  intro
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul d_pos.le, mul_one_div]

theorem gap_eq : a.p.gap = a.p.s * a.p.d ^ s 271 := by
  rw [h.s_eq_pow, ← h.d_eq]
  exact h.pow_add ..

theorem ps : Stamp (a.p.dw * T.sVal) a.p.s := h.s_eq_pow ▸ h.pow _

theorem pm : Stamp a.mw a.p.m := h.pow _

/-! ### Calendar prices -/

theorem cut : a.y.Tailored := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hy]
  exact tailored hl hi

theorem pattern : a.y.Patterns a.p.dw := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hp, hy]
  exact patterns hl hi

theorem timing : a.y.Timing .main := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hy, ← hl]
  exact Calendar.timing hi

theorem cut' : a.z.Tailored := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hz]
  exact tailored hl hi.next

theorem pattern' : a.z.Patterns a.p.dw := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hp, hz]
  exact patterns hl hi.next

theorem timing' : a.z.Timing .main := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hz, ← hl]
  exact Calendar.timing hi.next

theorem next : a.y.Interlace a.z := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hy, hz]
  exact interlace hl hi

theorem dw : 0 ≤ a.p.dw := by
  rcases h.pattern.d_cases with ⟨e, _⟩|⟨e, _⟩ <;> rw [e]
  norm_num

theorem short (hs : a.short) : a.p.dw = 1 := by
  rcases h.pattern.d_cases with ⟨_, e⟩|⟨e, _⟩
  · unfold Wave.short at hs; omega
  exact e

theorem δ : Stamp a.y.fee.wide a.δ := h.cut.stamps.wide

theorem δ' : Stamp a.z.fee.wide a.δ' := h.cut'.stamps.wide

theorem X : Stamp a.y.x a.y.X⁻¹ := by
  rw [h.cut.X]
  simpa only [neg_neg] using (Tag.mon (-a.y.x)).inv

/-- Price hints: basic scale hierarchy. -/
theorem ladder :
    0 ≤ a.p.dw ∧
    a.p.dw * s 790 < a.y.x ∧
    a.p.dw * s 272 < a.y.fee.wide ∧
    a.y.fee.wide * 1.7 < a.z.fee.wide ∧
    a.z.fee.wide * c 200 < a.y.x := by
  have hd := h.dw
  refine ⟨hd, ?_, ?_, h.next.past_fee ▸ h.cut'.past_wide, ?_⟩
  · eprice [hd, h.pattern.x_base]
  · eprice [hd, h.pattern.past_lb, h.cut.past_wide]
  · refine h.next.wide_narrow.trans ?_
    eprice [h.cut.narrow_pole, h.cut.pole_upper, h.cut.old_mul, h.cut.old_pos]

abbrev seed : ℝ := s 800 / (s 235 : ℝ) / s 240

theorem x_eq (hy : a.y.age.val < 31) : a.y.x = seed * (s 240 : ℝ) ^ a.y.age.val := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy', hz⟩ := h.fits
  rw [hy'] at hy ⊢
  rw [Calendar.x_eq hi hy, hl]
  rfl

theorem x_first (hy : a.y.age = 0) : a.y.x = seed := by
  rw [h.x_eq (by omega), hy]
  simp

theorem x_ge (n : ℕ) (hn : n ≤ a.y.age.val) :
    a.p.dw * seed * (s 240 : ℝ) ^ n ≤ a.y.x := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hp, hy]
  rw [hy] at hn
  have := Calendar.xw_ge (i := i) n <| (yr_ge hi.next).mono (by rw [yr_age hi]; intros; omega)
  rw [hl] at this
  exact this

theorem wide_long (hs : ¬ a.short) : a.mw * s 239 < a.y.fee.wide := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  have he : 21 ≤ yr i := by
    unfold Wave.short at hs
    rw [yr_age hi, ← hy]
    omega
  have hb : a.p.dw * seed * (s 240 : ℝ) ^ 2 ≤ a.y.fee.wide := by
    rw [hp, hy]
    change _ ≤ Calendar.wide i
    rw [fee_wide_lag hl hi.next he]
    have := xw_ge (i := i-19) 2 <| (yr_ge hi.next).mono (by intros; omega)
    rw [hl] at this
    exact this
  eprice [h.dw, h.cut.wide_pos, hb]

/-! ### Clocks -/

theorem slow : Stamp a.mw a.p.slow := by
  have lo := h.safe.slow_mem.1
  have hi := h.safe.slow_mem.2
  have : ExactPrice a.mw a.p.slow := by kgrow [lo, hi, h.pm.exactPrice]
  exact Tag.of_exact this ((div_pos h.pm.pos (by norm_num)).trans_le lo)

theorem step : Stamp (-a.mw) a.p.step := by
  have k : Stamp 0 (2 * K.pi) :=
    Tag.of_exact (by kgrow []) (mul_pos (by norm_num) K.pi_pos)
  simpa only [zero_sub] using! k.div h.slow

theorem multiple : Tag (-(a.mw * s 225)) 0 a.p.multiple := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  unfold Wave.mw
  rw [hp]
  exact tag_multiple

theorem read_slow : Reads a.p.slow (a.p.atWorld Bell.slow) := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hp]
  exact Calendar.read_slow

theorem read_multiple : Reads a.p.multiple (a.p.atWorld AlmanacTables.multiple) := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hp]
  exact Calendar.read_multiple

theorem multiple_int : IntK a.p.multiple :=
  Spacing.Whole.transfer h.read_multiple (.of_forall (by
    intro
    let := a.p.world
    exact AlmanacTables.int))

theorem period_pos : 0 < a.p.period := mul_pos h.multiple.pos h.step.pos

theorem read_step : Reads a.p.step (a.p.atWorld (2 * Real.pi / Bell.slow)) :=
  ((Reads.ofNat 2).mul (.real _)).div h.read_slow h.slow.ne_zero

theorem read_period : Reads a.p.period (a.p.atWorld Harbor.period) :=
  h.read_multiple.mul h.read_step

theorem premium : 0 ≤ a.premium ∧ a.premium ≤ a.mw * s 225 := by
  unfold Wave.premium
  split
  · exact ⟨le_rfl, mul_nonneg (mul_nonneg h.dw (by positivity)) (by positivity)⟩
  exact ⟨neg_nonneg.mpr h.multiple.fee_le, neg_le.mp h.multiple.le_fee⟩

theorem τ : Stamp (-(a.mw + a.premium)) a.τ := by
  unfold Wave.τ Wave.premium
  split
  · rw [add_zero]
    exact h.step
  rw [neg_add_rev, neg_neg]
  exact h.multiple.fee_spec.mul h.step

/-! ### Clock lattices -/

theorem slow_eq (hy : a.y.age = 0) : a.y.time.slow = a.p.slow := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy', hz⟩ := h.fits
  rw [hy'] at hy
  rw [hp, hy', year_slow hi, ite_eq_left ⟨hl, hy⟩]
  rfl

theorem harbor (hy : a.y.age ≠ 0) :
    IntK (a.p.slow / a.p.multiple / a.y.time.inherited) := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy', hz⟩ := h.fits
  rw [hy'] at hy
  rw [hp, hy']
  exact Calendar.harbor hi hl hy

theorem next_round {t : K} (p : IntK (a.z.time.inherited * t / (2*K.pi))) :
    Round a.y.time.inherited a.y.time.slow 0 t := by
  obtain ⟨_, _, _, _, i, hl, hi, hp, hy, hz⟩ := h.fits
  rw [hz] at p
  rw [hy]
  exact Calendar.next_round hi p

theorem step_int {t : K} (g : IntK (t / a.p.period)) :
    IntK (t / a.p.step) := by
  have := h.multiple.ne_zero
  rw [show t / a.p.step = a.p.multiple * (t / a.p.period) by
    unfold Harbor.Port.period; field_simp]
  exact h.multiple_int.mul g

theorem slow_int {t : K} (g : a.p.Time t) :
    IntK (a.p.slow * t / (2*K.pi)) := by
  rw [show a.p.slow * t / (2*K.pi) = t / a.p.step by
    unfold Harbor.Port.step; rw [div_div_eq_mul_div, mul_comm]]
  rcases g with ⟨z, hz, rfl|⟨_, rfl⟩⟩
  · apply h.step_int
    rwa [mul_div_cancel_right₀ _ h.period_pos.ne']
  · rwa [mul_div_cancel_right₀ _ h.step.ne_zero]

theorem time {t : K} (g : IntK (t / a.τ)) : a.p.Time t := by
  unfold Wave.τ at g
  split at g
  · rename_i hs
    exact ⟨_, g, Or.inr ⟨h.short hs, (div_mul_cancel₀ _ h.step.ne_zero).symm⟩⟩
  exact ⟨_, g, Or.inl (div_mul_cancel₀ _ h.period_pos.ne').symm⟩

theorem period_int (hy : a.y.age ≠ 0) {t : K}
    (g : IntK (a.y.time.inherited * t / (2*K.pi))) :
    IntK (t / a.p.period) := by
  have := h.timing.inherited_pos.ne'
  have := h.slow.ne_zero
  rw [show t / a.p.period =
    a.p.slow / a.p.multiple / a.y.time.inherited * (a.y.time.inherited * t / (2*K.pi)) by
    unfold Harbor.Port.period Harbor.Port.step; field_simp]
  exact (h.harbor hy).mul g

theorem clock_int {v t : K}
    (g : Round a.y.time.inherited a.y.time.slow v t) :
    IntK ((t + a.shift v) / a.τ) := by
  unfold shift Wave.τ
  split
  · rename_i hy
    rw [ite_eq_left (by omega : a.y.age.val ≤ 20)]
    have := h.slow.ne_zero
    rw [show (t + v / a.p.slow) / a.p.step = (v + a.y.time.slow * t)/(2*K.pi) by
      rw [h.slow_eq hy]; unfold Harbor.Port.step; field_simp; ring]
    exact g.slow
  · rename_i hy
    rw [add_zero]
    have p := h.period_int hy g.fast
    split
    · exact h.step_int p
    exact p

theorem loop_time {k : Label K} (g : a.Loop k) :
    a.p.Time (a.clock k) := h.time (h.clock_int g.round)

theorem turn_time {k : Label K} (g : a.Turn k) :
    a.p.Time k.t := h.time g.t

end Valid

omit [AlmanacTables] in
theorem shift_zero (a : Wave) : a.shift 0 = 0 := by simp [shift]

omit [AlmanacTables] in
theorem shift_add (a : Wave) (v w : K) : a.shift (v+w) = a.shift v + a.shift w := by
  unfold shift
  split <;> simp [add_div]

omit [AlmanacTables] in
theorem clock_add (a : Wave) (x y : Label K) : a.clock (x+y) = a.clock x + a.clock y := by
  change x.t + y.t + a.shift (x.v+y.v) = (x.t + a.shift _) + (y.t + a.shift _)
  rw [shift_add, add_add_add_comm]

end Wave

theorem ScheduleZ.Buffered.slab [Zoom] {s : Set K} {w : ℝ} (h : Buffered w s) :
    Buffered w (slab s) :=
  fun _ hx _ hy => h hx (mem_disc.mpr (mem_disc.mp hy).fst)

namespace Wave
variable [Request] [Design] [Forecast] [Zoom]

/-! ### Bands -/

section
variable (a : Wave)

theorem subset_pad (D : Set K) : D ⊆ a.pad D :=
  fun x hx => ⟨x, hx, mem_disc_self⟩

theorem buffer_pad (D : Set K) : Buffered a.mist (a.pad D) :=
  fun _ ⟨y, hy, h⟩ _ hz => ⟨y, hy, disc_eq h ▸ hz⟩

theorem buffer_core : Buffered a.mist a.core := a.buffer_pad _

theorem buffer_axis : Buffered a.mist a.axis := a.buffer_pad _

theorem buffer_ridge : Buffered a.mist a.ridge := a.buffer_pad _

theorem buffer_force : Buffered a.mist a.force :=
  fun _ ⟨hx, hx'⟩ _ hy => ⟨a.buffer_core hx hy, a.buffer_pad _ hx' hy⟩

theorem buffer_tube [Block] : Buffered a.mist a.tube :=
  fun _ ⟨z, h₁, h₂, h⟩ _ hy => ⟨z, h₁, h₂, disc_eq h ▸ hy⟩

end

variable [Block] [Bell] [AlmanacTables] {a : Wave}
namespace Valid
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy] (h : a.Valid)
include h

theorem peak_mem : a.peak ∈ Icc 0.239999 0.240001 := by
  rw [mem_Icc]
  have b : a.d 292 < 1e-6 := by kgrow [h.d_eq 292, h.small]
  kgrow [b, h.peak]

theorem x_small : a.y.X⁻¹ ≤ 1e-8 := by kgrow [h.X.price, a.y.pos]

theorem core_mem : a.core ⊆ Icc 0.093999 0.240901 := by
  rintro x ⟨y, ⟨lo, hi⟩, hx⟩
  have d : |x-y| ≤ 1e-8 := by kgrow [hx, a.y.pos]
  rw [mem_Icc]
  kgrow [lo, hi, d, h.x_small]

theorem mem_core : Icc 0.094 0.2409 ⊆ a.core := by
  rintro x ⟨lo, hi⟩
  apply a.subset_pad
  exact ⟨(sub_le_self _ h.X.pos.le).trans lo, hi.trans (le_add_of_nonneg_right h.X.pos.le)⟩

theorem axis_mem : a.axis ⊆ Iic 0.105001 := by
  rintro x ⟨y, hi, hx⟩
  have d : x-y ≤ 1e-8 := by kgrow [hx, a.y.pos]
  rw [mem_Iic] at hi ⊢
  kgrow [d, hi, h.x_small]

theorem mem_axis : Iic 0.105 ⊆ a.axis := by
  intro x hi
  apply a.subset_pad
  rw [mem_Iic] at hi ⊢
  exact hi.trans (le_add_of_nonneg_right h.X.pos.le)

theorem wide_mist : a.y.fee.wide < a.mist := by eprice [h.ladder]

theorem δ_small : a.δ ≤ 1e-8 := by kgrow [h.cut.wide_pos, h.δ.price]

theorem mist_small {x y : K} (hy : y ∈ disc a.mist x) :
    |y-x| ≤ 1e-8 * a.δ := by kgrow [hy, h.wide_mist, h.δ.low, h.δ.pos]

theorem ridge_D {x : K} (hx : x ∈ a.ridge) :
    |a.D x| ≤ 53.00001 * a.δ := by
  obtain ⟨y, hy, he⟩ := hx
  have b : |a.peak-y| ≤ 53 * a.δ := hy
  unfold D
  kgrow [b, h.mist_small he, h.δ.pos]

theorem ridge_price {x : K} (hx : x ∈ a.ridge) :
    Price a.y.fee.wide (a.D x) := by kgrow [h.ridge_D hx, h.δ.price]

theorem ridge_mem : a.ridge ⊆ Icc 0.23999 0.24001 := by
  intro x hx
  have d := h.ridge_D hx
  unfold D at d
  obtain ⟨lo, hi⟩ := h.peak_mem
  rw [mem_Icc]
  kgrow [d, lo, hi, h.δ_small]

theorem ridge_core : a.ridge ⊆ a.core :=
  h.ridge_mem.trans <| (Icc_subset_Icc (by norm_num) (by norm_num)).trans h.mem_core

theorem force_D {x : K} (hx : x ∈ a.force) :
    52.09999 * a.δ ≤ a.D x := by
  obtain ⟨y, hy, he⟩ := hx.2
  have b : 52.1 * a.δ ≤ a.peak-y := hy
  unfold D
  kgrow [b, h.mist_small he, h.δ.pos]

theorem tube_mem [GenericAPI.SizeTheory] {z : Cylinder K} (hz : z ∈ a.tube) :
    z.1.c ∈ Icc 0.092999 0.240991 ∧ Cart.size z.2 ≤ 2 * a.d 520 := by
  obtain ⟨y, ⟨lo, hi⟩, hs, he⟩ := hz
  have de : High a.mist (z.1.c-y.1.c) := (mem_disc.mp he).fst.fst
  have ds : High a.mist (Cart.size (z.2-y.2)) := Cart.high_size.mpr (mem_disc.mp he).snd
  constructor
  · have : |z.1.c-y.1.c| ≤ 1e-6 := by kgrow [de, a.y.pos]
    rw [mem_Icc]
    kgrow [this, lo, hi]
  · have : a.p.dw * s 520 < a.mist := by eprice [h.ladder]
    have dif : Cart.size (z.2-y.2) ≤ a.d 520 := by kgrow [ds, this, (h.dp 520).low, (h.dp 520).pos]
    have add := Cart.size_add_le (z.2-y.2) y.2
    rw [sub_add_cancel] at add
    rw [two_mul]
    exact add.trans (add_le_add dif hs)

theorem mem_tube {z : Cylinder K} (hz : z.1.c ∈ a.core)
    (hs : Cart.size z.2 ≤ a.d 520) : z ∈ a.tube :=
  ⟨z, Icc_subset_Icc (by norm_num) (by norm_num) (h.core_mem hz), hs, mem_disc_self⟩

end Valid
end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
