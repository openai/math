module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoVintage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Annular placements: measuring the scopes

Some basic inequalities for the dial prices and the corresponding
sizes in the zoom field.

Here are orientations for one year:

* `W` (coming from the previous seal) is much thicker than `δ`. `δ`
  is much thicker than `a`, the current lip.
* Pitch is wider than √W (tied by a power, except at startup). Aperture
  room Δ is wider again. The coefficient unit χ is wider still. Even
  this last cost is big compared with `annulusFee`.
* For a short-chord row other than `high`, or for `high` with crop,
  the taper depth fee is twice the length fee. For the full `high`
  the taper is much sharper.

Cf. ADS dann.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide D.Geo

variable [Request] [Design] [Forecast] [Zoom]

/-- Relative-cost margins mostly much larger than needed. -/
abbrev dialMargin : ℝ := c 200

omit [Forecast] [Zoom] in
theorem dialMargin_large : 1e30 ≤ dialMargin := by
  eprice []

omit [Forecast] [Zoom] in
theorem dialMargin_one : 1 ≤ dialMargin :=
  le_trans (by norm_num) dialMargin_large

omit [Forecast] [Zoom] in
theorem dialMargin_pos : 0 < dialMargin :=
  one_pos.trans_le dialMargin_one

variable (s : Slip)

theorem annulusFee_pos : 0 < s.annulusFee :=
  div_pos s.pos (pow_pos (Nat.cast_pos.mpr (s.page.pos (by decide))) _)

theorem prices_a : s.dialPrices.a = s.x * 10 := rfl

theorem prices_chi : s.dialPrices.χ = s.x / s.oldPage.v 244.95 :=
  (mul_one_div ..)

theorem prices_room : s.dialPrices.Δ = s.x / s.oldPage.v 244.8 :=
  (mul_one_div ..)

theorem chi_pos : 0 < s.dialPrices.χ := by
  rw [prices_chi]
  exact div_pos s.pos (Nat.cast_pos.mpr (s.oldPage.pos (by decide +kernel)))

theorem room_pos : 0 < s.dialPrices.Δ := by
  rw [prices_room]
  exact div_pos s.pos (Nat.cast_pos.mpr (s.oldPage.pos (by decide +kernel)))

theorem chi_room : dialMargin * s.dialPrices.χ < s.dialPrices.Δ := by
  rw [prices_chi, prices_room]
  eprice [s.pos]

namespace Sequence

variable {s : Slip} (h : s.Sequence)
include h

theorem cost_chi : dialMargin * s.annulusFee < s.dialPrices.χ := by
  have h₁ : s.annulusFee ≤ s.x / s.page.v 245 := by
    apply div_le_div_of_nonneg_left s.pos.le (Nat.cast_pos.mpr (s.page.pos (by decide)))
    exact le_self_pow₀ (by eprice []) (by decide)
  have h₂ := div_le_div_of_nonneg_left s.pos.le
    (Nat.cast_pos (α := ℝ) |>.mpr (s.oldPage.pos (q := 245) (by decide)))
    (Nat.cast_le.mpr (h.page.le 245))
  refine (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans_lt ?_
  rw [s.prices_chi]
  eprice [s.pos]

omit h in
private theorem late_prices (u : s.age ≠ 0) :
    s.dialPrices.pi = s.old * D.Depth.U / 10 ∧
    s.dialPrices.W = 2 * (s.old * D.Depth.U) ∧
    s.dialPrices.δ = s.x * db s.oldPage := by
  rw [Slip.dialPrices, show (s.age == 0) = false by simpa using u]
  exact ⟨rfl,rfl,rfl⟩

omit h in
private theorem first_prices (u : s.age = 0) :
    s.dialPrices.pi = s.x / s.oldPage.v 244.6 ∧
    s.dialPrices.W = s.x / s.oldPage.v 244.55 ∧
    s.dialPrices.δ = s.x / s.oldPage.v 244.5 := by
  rw [Slip.dialPrices,u]
  exact ⟨mul_one_div .., mul_one_div .., mul_one_div ..⟩

theorem room_pitch : dialMargin * s.dialPrices.Δ < s.dialPrices.pi := by
  rw [s.prices_room]
  by_cases u : s.age = 0
  · rw [(first_prices u).1]; eprice [s.pos]
  · rw [(late_prices u).1,h.rate]; eprice [h.old_pos]

omit h in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.pitch_W (s : Slip) : 20 * s.dialPrices.pi ≤ s.dialPrices.W := by
  by_cases u : s.age = 0
  · rw [(first_prices u).1,(first_prices u).2.1]
    eprice [s.pos]
  · rw [(late_prices u).1,(late_prices u).2.1]
    exact le_of_eq (by ring)

theorem W_delta : dialMargin * s.dialPrices.W < s.dialPrices.δ := by
  by_cases u : s.age = 0
  · rw [(first_prices u).2.1,(first_prices u).2.2]; eprice [s.pos]
  · rw [(late_prices u).2.1,(late_prices u).2.2,h.rate]; eprice [h.old_pos]

omit h in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.delta_x (s : Slip) : dialMargin * s.dialPrices.δ < s.x := by
  by_cases u : s.age = 0
  · rw [(first_prices u).2.2]; eprice [s.pos]
  · rw [(late_prices u).2.2]; eprice [s.pos]

/-- A chain, also for use as a single arithmetic hint. -/
theorem dial_chain :
    0 < s.annulusFee ∧
    dialMargin * s.annulusFee < s.dialPrices.χ ∧
    dialMargin * s.dialPrices.χ < s.dialPrices.Δ ∧
    dialMargin * s.dialPrices.Δ < s.dialPrices.pi ∧
    20 * s.dialPrices.pi ≤ s.dialPrices.W ∧
    dialMargin * s.dialPrices.W < s.dialPrices.δ ∧
    dialMargin * s.dialPrices.δ < s.x ∧
    s.dialPrices.a = s.x * 10 :=
  ⟨s.annulusFee_pos,h.cost_chi,s.chi_room,h.room_pitch,s.pitch_W,h.W_delta,s.delta_x,rfl⟩

theorem pitch_pos : 0 < s.dialPrices.pi :=
  (mul_pos dialMargin_pos s.room_pos).trans h.room_pitch

theorem W_pos : 0 < s.dialPrices.W :=
  lt_of_lt_of_le (mul_pos (by norm_num) h.pitch_pos) s.pitch_W

theorem delta_pos : 0 < s.dialPrices.δ :=
  (mul_pos dialMargin_pos h.W_pos).trans h.W_delta

theorem W_lt_delta : s.dialPrices.W < s.dialPrices.δ :=
  (le_mul_of_one_le_left h.W_pos.le dialMargin_one).trans_lt h.W_delta

theorem delta_lt_x : s.dialPrices.δ < s.x :=
  (le_mul_of_one_le_left h.delta_pos.le dialMargin_one).trans_lt s.delta_x

theorem fee_bounds (r : Row) :
    s.dialPrices.W / 2 ≤ r.fee s ∧ r.fee s ≤ 5 * s.x := by
  have l : s.dialPrices.W / 2 ≤ s.dialPrices.δ :=
    (half_le_self h.W_pos.le).trans h.W_lt_delta.le
  have u : s.dialPrices.δ ≤ 5 * s.x :=
    h.delta_lt_x.le.trans (le_mul_of_one_le_left s.pos.le (by norm_num))
  cases r with
  | lip =>
    have a : Row.lip.fee s = 5 * s.x := by rw [Row.fee,s.prices_a]; ring
    rw [a]
    exact ⟨l.trans u,le_rfl⟩
  | low | out => exact ⟨l,u⟩
  | high => exact ⟨le_rfl,l.trans u⟩

theorem fee_pos (r : Row) : 0 < r.fee s :=
  lt_of_lt_of_le (half_pos h.W_pos) (h.fee_bounds r).1

theorem pitch_fee (r : Row) : 10 * s.dialPrices.pi ≤ r.fee s :=
  le_trans (by linarith only [s.pitch_W]) (h.fee_bounds r).1

theorem cut_bounds (r : Row) (crop) :
    2 * r.fee s ≤ r.cut s crop ∧ r.cut s crop ≤ 10 * s.x := by
  by_cases e : r = .high ∧ crop = false
  · rcases e with ⟨rfl,rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left (h.fee_bounds .low).1 (by norm_num),
      show 2 * Row.low.fee s ≤ _ by linarith only [(h.fee_bounds .low).2]⟩
  · rw [Row.cut, ite_eq_right e]
    exact ⟨le_rfl, by linarith only [(h.fee_bounds r).2]⟩

end Sequence

/-! ## Sizes -/

theorem dial_a_pos : 0 < s.dial.a := mon_pos _
theorem dial_W_pos : 0 < s.dial.W := mon_pos _
theorem dial_δ_pos : 0 < s.dial.δ := mon_pos _
theorem dial_χ_pos : 0 < s.dial.χ := mon_pos _
theorem dial_Δ_pos : 0 < s.dial.Δ := mon_pos _
theorem dial_pi_pos : 0 < s.dial.pi := mon_pos _

theorem dial_a : ExactPrice s.dialPrices.a s.dial.a := .mon _
theorem dial_W : ExactPrice s.dialPrices.W s.dial.W := .mon _
theorem dial_δ : ExactPrice s.dialPrices.δ s.dial.δ := .mon _
theorem dial_χ : ExactPrice s.dialPrices.χ s.dial.χ := .mon _
theorem dial_Δ : ExactPrice s.dialPrices.Δ s.dial.Δ := .mon _
theorem dial_pi : ExactPrice s.dialPrices.pi s.dial.pi := .mon _

theorem O_pos : 0 < s.dial.Odiam :=
  sq_pos_of_pos s.dial_δ_pos

theorem lip_pos : 0 < s.dial.lipDiam :=
  mul_pos (by norm_num) s.dial_a_pos

theorem L_pos : 0 < s.dial.Ldiam :=
  mul_pos (by norm_num) s.O_pos

theorem H_pos : 0 < s.dial.Hdiam :=
  mul_pos (half_pos (Nat.cast_pos.mpr (c_pos (by decide)))) s.dial_W_pos

theorem diam_pos (r : Row) : 0 < r.diam s.dial := by
  cases r with
  | lip => exact s.lip_pos
  | low => exact s.L_pos
  | out => exact s.O_pos
  | high => exact s.H_pos

theorem ℓ_pos (r : Row) : 0 < r.ℓ s.dial :=
  K.sqrt_pos.mpr (s.diam_pos _)

theorem sq_ℓ (r : Row) : r.ℓ s.dial ^ 2 = r.diam s.dial :=
  K.sq_sqrt (s.diam_pos _).le

theorem pattern_diam (b : Ann K) (r : Row) :
    (s.pattern b r).diam = r.diam s.dial :=
  s.sq_ℓ r

omit [Request] [Design] [Forecast] in
private theorem factor {w : ℝ} {x : K} (h : ExactPrice w x) {k : K}
    (c : ℝ) (hc : c ≠ 0) (e : K.real c = k) : ExactPrice w (k * x) := by
  subst k
  exact zero_add w ▸ (ExactPrice.real hc).mul h

theorem O_price : ExactPrice (2 * s.dialPrices.δ) s.dial.Odiam := by
  rw [D.Dial.Odiam,sq,two_mul]
  exact s.dial_δ.mul s.dial_δ

theorem L_price : ExactPrice (2 * s.dialPrices.δ) s.dial.Ldiam :=
  factor s.O_price 1e-14 (by norm_num) (by rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific])

theorem lip_price : ExactPrice s.dialPrices.a s.dial.lipDiam :=
  factor s.dial_a 20 (by norm_num) (map_ofNat ..)

theorem H_price : ExactPrice s.dialPrices.W s.dial.Hdiam :=
  factor s.dial_W (c 42 / 2) (half_pos (Nat.cast_pos.mpr (c_pos (by decide)))).ne'
    (by rw [map_div₀,map_natCast,map_ofNat])

theorem diam_price (r : Row) : ExactPrice (2 * r.fee s) (r.diam s.dial) := by
  cases r with
  | lip => rw [Row.fee,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact s.lip_price
  | low => exact s.L_price
  | out => exact s.O_price
  | high => rw [Row.fee,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact s.H_price

theorem ℓ_price (r : Row) : ExactPrice (r.fee s) (r.ℓ s.dial) :=
  (show 2 * r.fee s / 2 = _ from mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)) ▸
    (s.diam_price r).sqrt (s.diam_pos r).le

omit [Request] [Design] [Forecast] in
private theorem smaller {p q : ℝ} {x y : K} (hx : ExactPrice p x) (hy : ExactPrice q y)
    (hp : 0 < y) (h : q < p) : x < y :=
  (le_abs_self _).trans_lt (((hx.price.high h).abs_lt hy.low).trans_eq (abs_of_pos hp))

theorem L_lt_O : s.dial.Ldiam < s.dial.Odiam :=
  (mul_lt_mul_of_pos_right (by norm_num : (1e-14 : K) < 1) s.O_pos).trans_eq (one_mul _)

theorem W_le_H : s.dial.W ≤ s.dial.Hdiam := by
  have hc : 2 ≤ c 42 := by eprice []
  exact le_mul_of_one_le_left s.dial_W_pos.le ((one_le_div (by norm_num : (0 : K) < 2)).mpr
    (Nat.ofNat_le_cast.mpr hc))

namespace Sequence

variable {s : Slip} (h : s.Sequence)
include h

theorem O_lt_W : s.dial.Odiam < s.dial.W :=
  smaller s.O_price s.dial_W s.dial_W_pos (by linarith only [h.W_lt_delta,h.delta_pos])

theorem lip_lt_L : s.dial.lipDiam < s.dial.Ldiam :=
  smaller s.lip_price s.L_price s.L_pos (by rw [s.prices_a]; linarith only [h.delta_lt_x,s.pos])

theorem diam_bounds (r : Row) :
    s.dial.lipDiam ≤ r.diam s.dial ∧ r.diam s.dial ≤ s.dial.Hdiam := by
  have a := h.lip_lt_L.le
  have b := s.L_lt_O.le
  have c := h.O_lt_W.le.trans s.W_le_H
  cases r with
  | lip => exact ⟨le_rfl,a.trans (b.trans c)⟩
  | low => exact ⟨a,b.trans c⟩
  | out => exact ⟨a.trans b,c⟩
  | high => exact ⟨a.trans (b.trans c),le_rfl⟩

omit h [Forecast] [Zoom] in
private theorem soften {a b : ℝ} (h : dialMargin * a < b) (ha : 0 < a)
    {c : ℝ} (hc : c ≤ 1e30) : c * a ≤ b :=
  (mul_le_mul_of_nonneg_right (hc.trans dialMargin_large) ha.le).trans h.le

theorem valid {b : Ann K} (hb : b.Regular s.annulusFee) (r : Row) :
    (s.pattern b r).Valid where
  regular := hb
  cost_pos := s.annulusFee_pos
  buffer_ge := soften h.cost_chi s.annulusFee_pos (by norm_num)
  room_ge := soften s.chi_room s.chi_pos (by norm_num)
  pitch_ge := soften h.room_pitch s.room_pos (by norm_num)
  fee_ge := h.pitch_fee r
  χ_pos := s.dial_χ_pos
  Δ_pos := s.dial_Δ_pos
  pi_pos := s.dial_pi_pos
  ℓ_pos := s.ℓ_pos r
  χ := s.dial_χ
  Δ := s.dial_Δ
  pi := s.dial_pi
  length := s.ℓ_price r

end Sequence

/-! ## Reading the tapers -/

structure TaperSpec (r : Row) (crop : Bool) (t : Taper K) : Prop where
  lower : -0.2 * r.diam s.dial ≤ t.lo
  step : t.lo < t.hi
  upper : t.hi ≤ 1e-8 * r.diam s.dial
  gap : ExactPrice (r.cut s crop) (t.hi - t.lo)
  narrow : 2 * r.fee s < r.cut s crop → 0 ≤ t.lo ∧ Price (r.cut s crop) t.lo

omit [Request] [Design] [Forecast] in
private theorem tail_prices {p : ℝ} {x : K} (hx : ExactPrice p x)
    {a b : K} (c d : ℚ) (ea : ↑c = a) (eb : ↑d = b) (hab : d ≠ c) (hc : c ≠ 0) :
    ExactPrice p (b * x - a * x) ∧ Price p (a * x) := by
  subst a b
  refine ⟨?_, (factor hx c (Rat.cast_ne_zero.mpr hc) (map_ratCast ..)).price⟩
  rw [← sub_mul, ← Rat.cast_sub]
  exact factor hx (d-c : ℚ) (Rat.cast_ne_zero.mpr (sub_ne_zero.mpr hab)) (map_ratCast ..)

private theorem small_taper {r : Row} (crop : Bool) (hr : r.tier = 0) :
    s.TaperSpec r crop (r.taper s.dial crop) := by
  rw [Row.taper, ite_eq_left hr]
  have c : r.cut s crop = 2 * r.fee s :=
    Row.cut_eq (by rintro rfl; exact False.elim ((by decide : Row.high.tier ≠ 0) hr)) _
  constructor <;> simp only [c]
  · exact le_rfl
  · exact mul_lt_mul_of_pos_right (by norm_num) (s.diam_pos r)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (s.diam_pos r).le
  · exact (tail_prices (s.diam_price r) (-0.2) (-0.1) (by rw [Rat.cast_neg,Rat.cast_ofScientific])
      (by rw [Rat.cast_neg,Rat.cast_ofScientific]) (by norm_num) (by norm_num)).1
  · exact fun hh => ((lt_irrefl _) hh).elim

private theorem taper_pos {r : Row} {crop : Bool} {x a b : K}
    (hx : ExactPrice (r.cut s crop) x) (xp : 0 < x) (xx : x ≤ r.diam s.dial)
    (c d : ℚ) (ea : ↑c = a) (eb : ↑d = b) (h : 0 < c ∧ c < d) (h' : b ≤ 1e-8) :
    s.TaperSpec r crop ⟨a * x,b * x⟩ := by
  subst a b
  have hn : 0 ≤ (c:K) * x := mul_nonneg (Rat.cast_nonneg.mpr h.1.le) xp.le
  have hu := tail_prices hx c d rfl rfl h.2.ne' h.1.ne'
  exact
    { lower := (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (s.diam_pos r).le).trans hn
      step := mul_lt_mul_of_pos_right (Rat.cast_lt.mpr h.2) xp
      upper := mul_le_mul h' xx xp.le (by norm_num)
      gap := hu.1
      narrow := fun _ => ⟨hn,hu.2⟩ }

private theorem full_taper {r : Row} {crop : Bool}
    (hc : r.cut s crop = 2 * Row.low.fee s)
    (xx : s.dial.Ldiam ≤ r.diam s.dial) :
    s.TaperSpec r crop ⟨1e-20 * s.dial.Ldiam, 2e-20 * s.dial.Ldiam⟩ :=
  taper_pos _ (by rw [hc]; exact s.L_price) s.L_pos xx 1e-20 2e-20
    (by rw [Rat.cast_ofScientific]) (by rw [Rat.cast_ofScientific]) (by norm_num) (by norm_num)

theorem Sequence.taper {s : Slip} (h : s.Sequence) (r : Row) (crop : Bool) :
    s.TaperSpec r crop (r.taper s.dial crop) := by
  cases r with
  | lip | low => exact small_taper _ _ rfl
  | out =>
    cases crop <;> exact full_taper _ rfl s.L_lt_O.le
  | high =>
    cases crop
    · exact full_taper _ rfl (h.diam_bounds .low).2
    · have cut : Row.high.cut s true = s.dialPrices.W := by
        rw [Row.cut_eq (fun _ => rfl) _,Row.fee,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      change s.TaperSpec .high true ⟨0.5e-9 * s.dial.W,0.9e-9 * s.dial.W⟩
      exact taper_pos _ (by rw [cut]; exact s.dial_W) s.dial_W_pos s.W_le_H 0.5e-9 0.9e-9
        (by rw [Rat.cast_ofScientific]) (by rw [Rat.cast_ofScientific]) (by norm_num)
        (by norm_num)

theorem Sequence.taper_good {s : Slip} (h : s.Sequence)
    (b : Ann K) (r : Row) (crop : Bool) :
    (r.taper s.dial crop).Good (s.pattern b r) where
  lo := (s.pattern_diam b r).symm ▸ (h.taper r crop).lower
  gap := (h.taper r crop).step
  hi := (s.pattern_diam b r).symm ▸ (h.taper r crop).upper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip
