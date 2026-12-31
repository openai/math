module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam

/-!
# Accounting on calendar windows

See Part V of the manuscript (e.g. Vc). We study fields and signals over an
entire calendar, not families indexed by the wavelength. We probe a late year
and a time window there, in which we do have a well-defined notion of wavelength.

The CPU estimates hold in a halo of `Param.Y`: all years thereafter and the
standardly (level YY) many preceding years. Wavelengths between adjacent years
are comparable over level YY; each is infinitesimal even over TicketLvl. We
use three growth budgets mainly:

* bounded over level YY;
* `sub`: subpower losses measured in wavelengths;
* `powb`: arbitrary polynomial losses.

Thus for example "cost at least a" means `x ≲[sub] hh ^ a`, and
`x ≺[powb] 1` means negligible (or flat).
Less often we'll measure over TicketLvl or other levels, or use the scale of
log inverse wavelength rather than inverse wavelength.

`[Scale]` is the local model over a window. This has just one field
`hh : Hy ℝ`, representing wavelength. No global instance. In estimates at a
fixed time, we allow any such `hh` comparable over level YY to the wavelength at
that time. This makes it possible to compose arguments tightly without any
need to change wavelength. `Scaled ...` universally quantifies the local
model while still allowing local ultrapower properties expressed in terms of
`Ev`, `Std`, quantification over `Hy` types and logical operations (`Ultra.Local`).

`[Clock]` abstracts from calendar details unneeded by the core analysis. The
actual clock, defined elsewhere, has `yr` equal to the year-at-time function and
`hc` a smooth interpolation of year wavelength.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

/-! ## Level budget versus the two power budgets -/

section
namespace Ultra

open Budget

variable {k : ℕ} {H x : Hy ℝ} {u : Budget}

theorem Budget.level_powers (k : ℕ) : (level k).StdPowers k := fun _ hn => level_pow hn

theorem Budget.StdPowers.level_le (hu : u.StdPowers k) : level k ≤ u := by
  rintro x ⟨C, hC, e⟩
  exact u.down (e.mono fun e => e.trans (le_abs_self _)) (hu.std_ok hC)

theorem Budget.level_le_subpow (k : ℕ) (H : Hy ℝ) : level k ≤ subpow k H :=
  (subpow_powers k H).level_le

theorem Budget.level_le_poly (k : ℕ) (H : Hy ℝ) : level k ≤ poly k H :=
  (poly_powers k H).level_le

theorem Huge.one_strict_level (h : Huge k H) : 1 ≺[level k] H :=
  fun e => h.one_strict (e.mono (level_le_subpow k H))

theorem huge_iff : Huge k H ↔ Ev (0 < H) ∧ 1 ≺[level k] H := by
  refine ⟨fun h => ⟨h.pos, h.one_strict_level⟩, ?_⟩
  rintro ⟨p, h⟩ x hx
  have s : x ≺[level k] H := fun g => h (g.trans hx.level_bound)
  filter_upwards [s.strict.lt, p] with i g p
  exact (le_abs_self _).trans_lt (g.trans_le (abs_of_pos p).le)

theorem Huge.of_le_level (h : Huge k H) (e : H ≲[level k] x) (p : Ev (0 < x)) :
    Huge k x :=
  huge_iff.mpr ⟨p, fun g => h.one_strict_level (e.trans g)⟩

end Ultra
end

/-! ## Reference year -/

section
namespace Param

open Ultra

/-- A reference year (earlier parts of the construction don't need it
standard at any level). -/
@[upar_def] def Y : Hy ℕ := giant (TicketLvl + 1)

theorem YY_le_TicketLvl : YY ≤ TicketLvl := by decide

/-- Year sufficiently late for CPU estimates. -/
def LateYear (y : Hy ℕ) : Prop :=
  ∃ n : Hy ℕ, Std YY n ∧ Ev (Y ≤ y + n)

theorem late_Y : LateYear Y := ⟨0, .const _, .of_forall (Nat.le_add_right ..)⟩

namespace LateYear

variable {y z n : Hy ℕ} (h : LateYear y)
include h

theorem shift (hn : Std YY n) (he : Ev (y ≤ z + n)) : LateYear z := by
  obtain ⟨m, hm, e⟩ := h
  refine ⟨n + m, by ustd [hn, hm], ?_⟩
  filter_upwards [e, he] with i e he
  rw [← add_assoc]
  exact e.trans (Nat.add_le_add_right he _)

theorem mono (he : Ev (y ≤ z)) : LateYear z :=
  h.shift (.const 0) he

theorem add (n : Hy ℕ) : LateYear (y + n) :=
  h.mono (.of_forall (Nat.le_add_right ..))

theorem sub (hn : Std YY n) : LateYear (y - n) :=
  h.shift hn (.of_forall le_tsub_add)

theorem «next» : LateYear (y + 1) := h.add 1
theorem prev : LateYear (y - 1) := h.sub (.const 1)

theorem not_std : ¬ Std TicketLvl y := by
  obtain ⟨n, hn, e⟩ := h
  exact fun hy => not_std_giant (Nat.lt_succ_self TicketLvl)
    ((hy.map₂ (hn.mono YY_le_TicketLvl) (· + ·)).of_le e)

theorem huge : Huge TicketLvl ↑y := huge_natCast_iff.mpr h.not_std

theorem gt (hn : Std TicketLvl n) : Ev (n < y) :=
  not_std_iff.mp h.not_std n hn

theorem pos : Ev (0 < y) := h.gt (.const 0)

end LateYear
end Param
end

/-! ## Cost accounting -/

namespace CPU

open Ultra Param
open scoped ContDiff

/-- Local window model. -/
class Scale where
  hh : Hy ℝ

export Scale (hh)

/-- Universally over window models. -/
def Scaled (p : [Scale] → Prop) : Prop := ∀ s : Hy ℝ, @p ⟨s⟩

variable {p : [Scale] → Prop}

theorem scaled_iff : Scaled p ↔ ∀ [Scale], p :=
  ⟨fun h _ => h hh, fun h s => @h ⟨s⟩⟩

theorem Scaled.mk (h : ∀ [Scale], p) : Scaled p := scaled_iff.mpr h

theorem Scaled.now (h : Scaled p) [Scale] : p := scaled_iff.mp h

section
variable [Scale]

/-- Subpower losses. -/
def sub : Budget := Budget.subpow YY hh⁻¹

/-- Polynomial losses. -/
def powb : Budget := Budget.poly YY hh⁻¹

/-- Log inverse wavelength. -/
def L : Hy ℝ := Real.log hh⁻¹

/-- Valid window model. -/
def Scale.Ok : Prop := Huge YY hh⁻¹

theorem level_le_sub : Budget.level YY ≤ sub := Budget.level_le_subpow _ _
theorem sub_le_powb : sub ≤ powb := Budget.subpow_le_poly _ _
theorem level_le_powb : Budget.level YY ≤ powb := level_le_sub.trans sub_le_powb
theorem sub_powers : sub.StdPowers YY := Budget.subpow_powers _ _
theorem powb_powers : powb.StdPowers YY := Budget.poly_powers _ _

namespace Scale.Ok

variable {x a b : Hy ℝ} (h : Scale.Ok)
include h

theorem huge : Huge YY hh⁻¹ := h
theorem pos : Ev (0 < hh) := h.huge.pos.mono inv_pos.mp
theorem lt_one : Ev (hh < 1) := by
  filter_upwards [h.pos, h.huge.one_lt] with i p e
  rw [← inv_one] at e
  exact (inv_lt_inv₀ one_pos p).mp e

theorem rpow_pos (a : Hy ℝ) : Ev (0 < hh ^ a) :=
  h.pos.mono fun p => Real.rpow_pos_of_pos p _

theorem hugeL : Huge YY L := h.huge.log
theorem L_pos : Ev (0 < L) := h.hugeL.pos
theorem one_strict_L : 1 ≺[Budget.level YY] L := h.hugeL.one_strict_level
theorem L_sub : L ≐[sub] 1 :=
  ⟨h.huge.log_subpow, h.one_strict_L.bound.mono level_le_sub⟩

theorem rpow_le_rpow (ha : Std YY a) (hb : Std YY b) :
    hh ^ a ≲[sub] hh ^ b ↔ Ev (b ≤ a) := by
  simpa only [sub, Real.rpow_neg_eq_inv_rpow, inv_inv, neg_le_neg_iff] using
    h.huge.rpow_le_rpow (ha.map (-·)) (hb.map (-·))

theorem rpow_lt_rpow (ha : Std YY a) (hb : Std YY b) :
    hh ^ a ≺[sub] hh ^ b ↔ Ev (b < a) := by
  rw [Budget.StrictBound, h.rpow_le_rpow hb ha, ← ev_not]
  simp only [not_le]

theorem strict_rpow (ha : Std YY a) (hp : Ev (0 < a)) :
    hh ^ a ≺[sub] 1 := by
  simpa only [Real.rpow_zero] using (h.rpow_lt_rpow ha (.const 0)).mpr hp

theorem strict : hh ≺[sub] 1 := by
  simpa only [Real.rpow_one] using h.strict_rpow (.const 1) (.of_forall one_pos)

theorem powb_rpow (ha : Std YY a) : hh ^ a ≐[powb] 1 := by
  simpa only [powb, Real.rpow_neg_eq_inv_rpow, inv_inv] using h.huge.same_poly_rpow (ha.map (-·))

theorem bound_iff :
    x ≲[sub] hh ^ a ↔
      ∀ ε : Hy ℝ, Std YY ε → Ev (0 < ε) → Ev (|x| ≤ hh ^ (a - ε)) := by
  rw [sub, h.huge.bound_subpow_iff]
  refine forall_congr' fun ε => imp_congr_right fun _ => imp_congr_right fun _ =>
    ev_iff.mp ?_
  filter_upwards [h.pos, h.rpow_pos a] with i p pa
  rw [abs_of_pos pa, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add p,
    sub_eq_add_neg, add_comm]

theorem strict_iff :
    x ≺[sub] hh ^ a ↔
      ∃ ε : Hy ℝ, Std YY ε ∧ Ev (0 < ε) ∧ Ev (|x| < hh ^ (a + ε)) := by
  rw [sub, h.huge.strict_subpow_iff]
  refine exists_congr fun ε => and_congr_right fun _ => and_congr_right fun _ =>
    ev_iff.mp ?_
  filter_upwards [h.pos, h.rpow_pos a, h.rpow_pos ε] with i p pa pe
  rw [abs_of_pos pa, Real.inv_rpow p.le, inv_mul_lt_iff₀ pe, Real.rpow_add p,
    mul_comm (hh ^ a)]

theorem powb_iff :
    x ≲[powb] 1 ↔ ∃ a : Hy ℝ, Std YY a ∧ Ev (|x| ≤ hh ^ a) := by
  rw [powb, Budget.bound_one, h.huge.poly_ok_iff]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨-a, ha.map _, by simpa only [Real.rpow_neg_eq_inv_rpow] using e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨-a, ha.map _, by simpa only [Real.rpow_neg_eq_inv_rpow, inv_inv] using e⟩

theorem moderate_iff :
    x ≲[powb] 1 ↔ ∃ a : Hy ℝ, Std YY a ∧ x ≲[sub] hh ^ a := by
  constructor
  · intro e
    obtain ⟨a, ha, e⟩ := h.powb_iff.mp e
    exact ⟨a, ha, sub.of_bound (.of_abs_le (e.mono fun e => e.trans (le_abs_self _)))⟩
  · rintro ⟨a, ha, e⟩
    exact (e.mono sub_le_powb).trans (h.powb_rpow ha).1

theorem powb_strict_iff :
    x ≺[powb] 1 ↔ ∀ a : Hy ℝ, Std YY a → Ev (|x| < hh ^ a) := by
  rw [powb, h.huge.strict_poly_iff]
  refine forall_congr' fun a => imp_congr_right fun _ => ev_iff.mp ?_
  filter_upwards [h.pos, h.rpow_pos a] with i p pa
  rw [abs_one, Real.inv_rpow p.le, inv_mul_lt_iff₀ pa, mul_one]

theorem negl_iff :
    x ≺[powb] 1 ↔ ∀ a : Hy ℝ, Std YY a → x ≲[sub] hh ^ a := by
  constructor
  · intro e a ha
    exact sub.of_bound (.of_abs_le ((h.powb_strict_iff.mp e a ha).mono fun e =>
      e.le.trans (le_abs_self _)))
  · intro e
    refine h.powb_strict_iff.mpr fun a ha => ?_
    have s : x ≺[sub] hh ^ a := by
      have hb := ha.map (· + 1)
      exact fun g => ((h.rpow_lt_rpow hb ha).mpr
        (.of_forall (lt_add_of_pos_right _ one_pos))) (g.trans (e _ hb))
    filter_upwards [s.strict.lt, h.rpow_pos a] with i lt p
    rwa [abs_of_pos p] at lt

theorem exists_exponent (hx : x ≐[powb] 1) :
    ∃ a : Hy ℝ, Std YY a ∧ x ≐[sub] hh ^ a := by
  obtain ⟨a, ha, e⟩ := h.huge.exists_exponent hx
  exact ⟨-a, ha.map _, by simpa only [sub, Real.rpow_neg_eq_inv_rpow] using e⟩

theorem rpow_le (e : Ev (b ≤ a)) : hh ^ a ≲[sub] hh ^ b := by
  refine sub.of_bound (.of_le ((h.rpow_pos _).mono le_of_lt) ?_)
  filter_upwards [h.pos, h.lt_one, e] with i p lt e
  exact Real.rpow_le_rpow_of_exponent_ge p lt.le e

end Scale.Ok

end

/-! ## An abstract calendar -/

class Clock where
  yr : Hy (ℝ → ℕ)
  hc : Hy (ℝ → ℝ)

export Clock (yr hc)

variable [Clock] {t t' : Hy ℝ}

def Late (t : Hy ℝ) : Prop := LateYear (yr t)

/-- Validity of this local window model. -/
def Alive [Scale] (t : Hy ℝ) : Prop :=
  Scale.Ok ∧ Late t ∧ hh ≐[Budget.level YY] hc t

theorem Alive.ok [Scale] (h : Alive t) : Scale.Ok := h.1
theorem Alive.late [Scale] (h : Alive t) : Late t := h.2.1
theorem Alive.same [Scale] (h : Alive t) :
    hc t ≐[Budget.level YY] hh := ⟨h.2.2.2, h.2.2.1⟩

class ClockOK : Prop where
  mono_yr : Ev (Monotone yr)
  hc_smooth : Ev (ContDiff ℝ ∞ hc)
  hc_positive : Ev (∀ t : ℝ, 0 < hc t)
  hc_tiny {t : Hy ℝ} : Late t → Huge TicketLvl (hc t)⁻¹
  /-- The same model works an arbitrary polynomial duration away.
  This in particular allows powers of `L`. -/
  hc_shift [Scale] {t t' : Hy ℝ} : Alive t → t' - t ≲[powb] 1 →
    Alive t' ∧ hc t' / hc t - 1 ≺[powb] 1
  hc_deriv [Scale] {t : Hy ℝ} {n : Hy ℕ} : Alive t → Std YY n → Ev (0 < n) →
    iteratedDeriv n hc t ≺[powb] 1

variable [ClockOK]

theorem hc_pos (t : Hy ℝ) : Ev (0 < hc t) := ClockOK.hc_positive.all t

theorem Late.mono (h : Late t) (e : Ev (t ≤ t')) : Late t' := by
  refine LateYear.mono h ?_
  filter_upwards [ClockOK.mono_yr, e] with i hm e
  exact hm e

theorem Late.alive (h : Late t) : @Alive _ ⟨hc t⟩ t :=
  ⟨(ClockOK.hc_tiny h).of_level YY_le_TicketLvl, h, .refl _, .refl _⟩

theorem alive_iff [Scale] :
    Alive t ↔ Late t ∧ Ev (0 < hh) ∧ hh ≐[Budget.level YY] hc t := by
  constructor
  · exact fun h => ⟨h.late, h.ok.pos, h.2.2⟩
  · rintro ⟨l, p, s⟩
    refine ⟨?_, l, s⟩
    have e : hh⁻¹ ≐[Budget.level YY] (hc t)⁻¹ := by
      simpa only [Real.rpow_neg_one] using
        s.rpow (Budget.level_powers _) (.const (-1)) p (hc_pos t)
    exact ((ClockOK.hc_tiny l).of_level YY_le_TicketLvl).of_le_level e.2
      (p.mono fun p => inv_pos.mpr p)

namespace Alive

variable [Scale] (h : Alive t)
include h

theorem shift (e : t' - t ≲[powb] 1) : Alive t' := (ClockOK.hc_shift h e).1

theorem shift_hc (e : t' - t ≲[powb] 1) : hc t' / hc t - 1 ≺[powb] 1 :=
  (ClockOK.hc_shift h e).2

theorem same_rpow {a : Hy ℝ} (ha : Std YY a) :
    hc t ^ a ≐[Budget.level YY] hh ^ a :=
  h.same.rpow (Budget.level_powers _) ha (hc_pos _) h.ok.pos

theorem huge_ticket : Huge TicketLvl hh⁻¹ := by
  have e : (hc t)⁻¹ ≐[Budget.level YY] hh⁻¹ := by
    simpa only [Real.rpow_neg_one] using h.same_rpow (.const (-1))
  exact (ClockOK.hc_tiny h.late).of_le_level
    (e.1.mono (Budget.level_mono YY_le_TicketLvl)) h.ok.huge.pos

theorem ticket_le_sub : Budget.level TicketLvl ≤ sub :=
  (Budget.level_le_subpow _ _).trans (h.huge_ticket.subpow_anti YY_le_TicketLvl)

end Alive

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
