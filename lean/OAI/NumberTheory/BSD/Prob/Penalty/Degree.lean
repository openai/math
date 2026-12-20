module
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.Prob.Penalty.OK
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD
open Penalty

namespace Degree
variable {L : Type*} [RankLat L] (D : Degree L)
variable {x y : L}

/-- Degree with penalties. -/
def penalize (p : Penalty L) : Degree L :=
  D.addRegular (fun x => -p.cost x)
    (by simp)
    (fun x y => by rw [← neg_add, ← neg_add, neg_le_neg_iff]; exact p.cost_submod x y)
    ⟨0, fun x => neg_nonpos.mpr (p.cost_nonneg x)⟩

@[simp] theorem reg_penalize (p) : (D.penalize p).reg = D.reg := rfl

theorem d_penalize (hx : D.reg x) (p) :
    (D.penalize p).d x = D.d x - p.cost x := D.d_addRegular hx

theorem extd_penalize (p) (x : L) :
    (D.penalize p).extd x = D.extd x + ↑(-p.cost x) := by
  by_cases hx : D.reg x
  · rw [(D.penalize p).extd_eq hx, D.extd_eq hx, D.d_penalize hx, ← WithBot.coe_add]
    rfl
  · rw [(D.penalize p).extd_not hx, D.extd_not hx, WithBot.bot_add]

theorem Closed.penalize {D : Degree L} (h : D.Closed) (p : Penalty L) :
    (D.penalize p).Closed :=
  h.addRegular p.continuous_cost.neg

@[simp] theorem penalize_zero : D.penalize 0 = D :=
  D.ext (D.penalize 0) (fun _ => Iff.rfl) (fun _ hx => by rw [D.d_penalize hx, zero_cost, sub_zero]) |>.symm

theorem penalize_add (p q) :
    D.penalize (p + q) = (D.penalize p).penalize q :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [D.d_penalize hx, (D.penalize p).d_penalize hx, D.d_penalize hx, add_cost, sub_add_eq_sub_sub]

theorem penalize_congr {p q} (h : ∀ x, D.reg x → p.cost x = q.cost x) :
    D.penalize p = D.penalize q :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [D.d_penalize hx, D.d_penalize hx, h _ hx]

theorem penalize_comm (p q) : D.penalize (p + q) = D.penalize (q + p) :=
  D.penalize_congr fun _ _ => by rw [add_cost, add_cost, add_comm]

@[simp] theorem penalize_top (c) : D.penalize (one c ⊤) = D := by
  refine (D.penalize_congr ?_).trans D.penalize_zero
  simp [gap_of_le le_top]

theorem penalize_bot {c : ℝ} (hc : 0 ≤ c) :
    D.penalize (one c ⊥) = D.shift (-c) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [D.d_penalize hx, one_cost, max_eq_left hc, gap_of_ge bot_le,
      len_bot, sub_zero, D.d_shift hx, neg_mul]
    rfl

theorem penalize_merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x) :
    D.penalize (one a x + one b x) = D.penalize (one (a + b) x) :=
  D.penalize_congr fun _ _ => by
    rw [add_cost, one_cost, one_cost, one_cost, max_eq_left ha,
      max_eq_left hb, max_eq_left (add_nonneg ha hb), add_mul]

theorem penalize_shift (t p) : (D.shift t).penalize p = (D.penalize p).shift t :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [(D.shift t).d_penalize hx, (D.penalize p).d_shift hx, D.d_shift hx, D.d_penalize hx]
    ring

theorem penalize_scale (c : ℝ) (p : Penalty L) :
    (D.scale c).penalize (p.scale c) = (D.penalize p).scale c :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [(D.scale c).d_penalize hx, d_scale_eq, scale_cost, d_scale_eq, D.d_penalize hx, mul_sub]

theorem scale_penalize {c : ℝ} (hc : 0 < c) (p : Penalty L) :
    (D.scale c).penalize p = (D.penalize (p.scale c⁻¹)).scale c := by
  rw [← D.penalize_scale, scale_scale _ _ hc.le, mul_inv_cancel₀ hc.ne', Penalty.scale_one]

/-! ### Pressure -/

/-- Pressure in an interval with cost, degree and length relative to the bottom endpoint. -/
def pressureBetween (a b : L) (t : ℝ) (p : Penalty L) : ℝ :=
  (D.penalize p).callBetween a b (-t)

/-- Pressure. -/
def pressure (t : ℝ) (p : Penalty L) : ℝ :=
  (D.penalize p).call (-t)

variable {a b : L} {t s : ℝ} {p : Penalty L}

@[simp] theorem pressureBetween_bot_top : D.pressureBetween ⊥ ⊤ = D.pressure := rfl

theorem le_pressureBetween (ha : D.reg a) (hx : D.reg x)
    (hax : a ≤ x) (hxb : x ≤ b) (t) (p : Penalty L) :
    D.d x - D.d a + t * (len x - len a) - (p.cost x - p.cost a) ≤ D.pressureBetween a b t p := by
  have h := (D.penalize p).le_callBetween hx hax hxb (-t)
  rw [D.d_penalize hx, D.d_penalize ha] at h
  unfold pressureBetween
  cash only [h]

theorem pressureBetween_le (ha : D.reg a) (hab : a ≤ b)
    (h : ∀ x, D.reg x → a ≤ x → x ≤ b →
      D.d x - D.d a + t * (len x - len a) - (p.cost x - p.cost a) ≤ s) :
    D.pressureBetween a b t p ≤ s := by
  apply (D.penalize p).callBetween_le ha hab
  intro x hx hax hxb
  rw [D.d_penalize hx, D.d_penalize ha]
  cash only [h x hx hax hxb]

theorem le_pressure (hx : D.reg x) (t) (p : Penalty L) :
    D.d x + t * len x - p.cost x ≤ D.pressure t p := by
  simpa using D.le_pressureBetween D.reg_bot hx bot_le le_top t p

theorem pressure_le (h : ∀ x, D.reg x → D.d x + t * len x - p.cost x ≤ s) :
    D.pressure t p ≤ s :=
  D.pressureBetween_le D.reg_bot bot_le fun x hx _ _ => by simpa using h x hx

theorem pressureBetween_nonneg (ha : D.reg a) (hab : a ≤ b) (t p) :
    0 ≤ D.pressureBetween a b t p :=
  (D.penalize p).callBetween_nonneg ha hab _

theorem pressure_nonneg (t p) : 0 ≤ D.pressure t p :=
  D.pressureBetween_nonneg D.reg_bot bot_le t p

theorem pressureBetween_zero (a b t) :
    D.pressureBetween a b t 0 = D.callBetween a b (-t) := by simp [pressureBetween]

theorem pressure_zero (t) : D.pressure t 0 = D.call (-t) := D.pressureBetween_zero ..

theorem pressureBetween_add (a b t p q) :
    D.pressureBetween a b t (p + q) = (D.penalize p).pressureBetween a b t q := by
  rw [pressureBetween, pressureBetween, penalize_add]

theorem pressure_add (t p q) :
    D.pressure t (p + q) = (D.penalize p).pressure t q := D.pressureBetween_add ..

theorem pressureBetween_shift (ha : D.reg a) (hab : a ≤ b) (s t p) :
    (D.shift s).pressureBetween a b t p = D.pressureBetween a b (s + t) p := by
  apply le_antisymm
  · apply pressureBetween_le (D.shift s) ha hab
    intro x hx hax hxb
    rw [D.d_shift ha, D.d_shift hx]
    cash only [D.le_pressureBetween ha hx hax hxb (s + t) p]
  · apply D.pressureBetween_le ha hab
    intro x hx hax hxb
    have h := (D.shift s).le_pressureBetween ha hx hax hxb t p
    rw [D.d_shift ha, D.d_shift hx] at h
    cash only [h]

theorem pressure_shift (s t p) :
    (D.shift s).pressure t p = D.pressure (s + t) p :=
  D.pressureBetween_shift D.reg_bot bot_le s t p

theorem pressureBetween_scale (ha : D.reg a) (hab : a ≤ b) {c : ℝ} (hc : 0 ≤ c) (t)
    (p : Penalty L) :
    (D.scale c).pressureBetween a b (c * t) (p.scale c) = c * D.pressureBetween a b t p := by
  apply le_antisymm
  · apply pressureBetween_le (D.scale c) ha hab
    intro x hx hax hxb
    rw [d_scale _ hc, d_scale _ hc, scale_cost, scale_cost, max_eq_left hc]
    cash only [mul_le_mul_of_nonneg_left (D.le_pressureBetween ha hx hax hxb t p) hc]
  · rcases hc.eq_or_lt with he | hpos
    · rw [← he, zero_mul]
      exact pressureBetween_nonneg (D.scale 0) ha hab _ _
    rw [← le_div_iff₀' hpos]
    apply D.pressureBetween_le ha hab
    intro x hx hax hxb
    have h := (D.scale c).le_pressureBetween ha hx hax hxb (c * t) (p.scale c)
    rw [d_scale _ hc, d_scale _ hc, scale_cost, scale_cost, max_eq_left hc] at h
    rw [le_div_iff₀' hpos]
    cash only [h]

theorem pressure_scale {c : ℝ} (hc : 0 ≤ c) (t) (p : Penalty L) :
    (D.scale c).pressure (c * t) (p.scale c) = c * D.pressure t p :=
  D.pressureBetween_scale D.reg_bot bot_le hc t p

theorem pressureAx : PressureAx len D.pressure where
  r_bot := len_bot
  r_inf_bot _ := by simp
  r_inf_top _ := by simp
  r_inf_comm x y := by rw [inf_comm]
  r_val x y := by cash only [len_val x y]
  nonneg := D.pressure_nonneg
  swap t p q s := by rw [pressure_add, pressure_add, penalize_comm]
  merge t a b ha hb x p := by rw [← add_assoc, pressure_add, pressure_add, D.penalize_merge ha hb]
  top t a _ p := by rw [pressure_add, penalize_top]
  bot t a ha p := by rw [pressure_add, D.penalize_bot ha, pressure_shift, add_comm, sub_eq_add_neg]
  move t a ha x y p := by
    rw [sub_le_iff_le_add, ← gap_eq]
    apply D.pressure_le
    intro z hz
    have h := D.le_pressure hz t (one a y + p)
    rw [add_cost, one_cost, max_eq_left ha] at h ⊢
    cash only [h, mul_le_mul_of_nonneg_left (gap_triangle z x y) ha]
  sort_pair t p q := by
    rw [← le_sub_iff_add_le]
    apply D.pressure_le
    intro x hx
    rw [le_sub_comm]
    apply D.pressure_le
    intro y hy
    have h := D.le_pressure (D.reg_inf hx hy) t (p.push (fun z => z.1 ⊓ z.2) + q)
    have k := D.le_pressure (D.reg_sup hx hy) t (p.push (fun z => z.1 ⊔ z.2) + q)
    simp only [add_cost] at h k ⊢
    cash only [h, k, D.supermod hx hy, q.cost_submod x y,
      p.cost_sort Prod.fst Prod.snd x y, congrArg (t * ·) (len_val x y)]

theorem pressureOK (hn : ∀ x, D.reg x → D.d x ≤ 0) (ht : D.d ⊤ = 0) :
    PressureOK len D.pressure where
  toPressureAx := D.pressureAx
  base t := by
    apply le_antisymm
    · apply D.pressure_le
      intro x hx
      rw [zero_cost]
      cash only [hn x hx, mul_le_mul (le_max_left t (0 : ℝ)) (len_mono (le_top : x ≤ ⊤))
        (len_nonneg _) (le_max_right _ _)]
    · rcases le_total 0 t with h0 | h0
      · simpa [max_eq_left h0, ht] using D.le_pressure D.reg_top t 0
      · rw [max_eq_right h0, zero_mul]
        exact D.pressure_nonneg ..

theorem capCost_le_neg (hx : D.reg x) (t s) :
    capCost len D.pressure x t s ≤ -D.d x := by
  unfold capCost
  have h := D.le_pressure hx t (one (t + s) x)
  rw [one_cost, gap_self] at h
  cash


end Degree

/-! ### Intervals -/

variable {L : Type*} [RankLat L] {a b x : L}

namespace Penalty

theorem gap_sub_clamp (hax : a ≤ x) (hxb : x ≤ b) (y : L) :
    gap x y - gap a y = gap x ((y ⊔ a) ⊓ b) := by
  have e : x ⊓ ((y ⊔ a) ⊓ b) = x ⊓ (y ⊔ a) := by
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hxb)]
  rw [gap_eq _ (_ ⊓ _), e, ← gap_eq, gap_eq_sup, gap_eq_sup, gap_eq_sup]
  have e' : x ⊔ (y ⊔ a) = x ⊔ y := by
    rw [← sup_assoc, sup_eq_left.mpr (hax.trans le_sup_left)]
  rw [e', sup_comm y a]
  ring

theorem cost_sub_clamp (p : Penalty L) (hax : a ≤ x) (hxb : x ≤ b) :
    p.cost x - p.cost a = (p.push (fun y => (y ⊔ a) ⊓ b)).cost x := by
  rw [push_cost, cost, cost, ← sum_sub]
  exact p.sum_congr fun _ _ => gap_sub_clamp hax hxb _

theorem cost_eq_zero (p : Penalty L) (h : ∀ y ∈ p, x ≤ y) :
    p.cost x = 0 := by
  rw [cost, ← p.sum_zero]
  exact p.sum_congr fun _ hy => gap_of_le (h _ hy)

open Set

/-- Clamp targets to the interval lattice. -/
def window (p : Penalty L) (a b : L) [Fact (a ≤ b)] : Penalty (Icc a b) :=
  p.push fun y => ⟨(y ⊔ a) ⊓ b, le_inf le_sup_right Fact.out, inf_le_right⟩

variable [Fact (a ≤ b)]

theorem cost_window (p : Penalty L) (x : Icc a b) :
    (p.window a b).cost x = p.cost x.val - p.cost a := by
  rw [cost_sub_clamp p x.property.1 x.property.2, window, push_cost, push_cost]
  exact p.sum_congr fun _ _ => ShaFiniteness.gap_Icc ..

@[simp] theorem window_push_val (p : Penalty (Icc a b)) :
    (p.push Subtype.val).window a b = p := by
  rw [window, push_push]
  refine (p.push_congr (g := id) ?_).trans p.push_id
  intro x _
  exact Subtype.ext (by simp [sup_eq_left.mpr x.property.1, inf_eq_left.mpr x.property.2])

end Penalty

namespace Degree

open Set

variable (D : Degree L) [Fact (a ≤ b)]

set_option backward.isDefEq.respectTransparency false in
theorem interval_penalize (ha : D.reg a) (hb : D.reg b) (p : Penalty L) :
    (D.penalize p).interval ha hb = (D.interval ha hb).penalize (p.window a b) :=
  Degree.ext _ _ (fun _ => Iff.rfl) fun _ hx => by
    rw [d_interval (D.penalize p) hx, D.d_penalize hx, D.d_penalize ha,
      d_penalize (D.interval ha hb) hx, D.d_interval hx, cost_window]
    ring

theorem penalize_interval (ha : D.reg a) (hb : D.reg b) (p : Penalty (Icc a b)) :
    (D.interval ha hb).penalize p = (D.penalize (p.push Subtype.val)).interval ha hb := by
  rw [D.interval_penalize, window_push_val]

theorem pressureBetween_window (ha : D.reg a) (hb : D.reg b) (t) (p : Penalty L) :
    D.pressureBetween a b t p = (D.interval ha hb).pressure t (p.window a b) := by
  apply le_antisymm
  · apply D.pressureBetween_le ha Fact.out
    intro x hx hax hxb
    have hreg : (D.interval ha hb).reg ⟨x, hax, hxb⟩ := hx
    have h := le_pressure _ hreg t (p.window a b)
    rwa [D.d_interval hreg, cost_window] at h
  · apply pressure_le
    intro x hx
    rw [cost_window, D.d_interval hx]
    exact D.le_pressureBetween ha hx x.property.1 x.property.2 t p

theorem pressure_interval (ha : D.reg a) (hb : D.reg b) (t) (p : Penalty (Icc a b)) :
    (D.interval ha hb).pressure t p = D.pressureBetween a b t (p.push Subtype.val) := by
  rw [D.pressureBetween_window ha hb, window_push_val]

end Degree
end OAI.NumberTheory.BSD
