module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDawn

/-!
# World scales in calendar arithmetic

The scale at a desk may be much smaller than the unit of the block scale
(if late). We also may be looking at the block and its tables through
a reindexing (`Calendar.visit`).
There is **no** assumption here that we visit only good indices.

* `Calendar.dw`, weight of the world unit: either 0 or 1.
* `Calendar.mass`, `multiple`, `gap`, `slow`, `den`: reading block
  scales and tables, with prices.
* Comparing weights over time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Stage Desk

/-! ## Price helpers -/
namespace Calendar

section
variable [Zoom]

/-- Price tag on a scale. -/
structure Tag (p q : ℝ) (a : K) : Prop where
  pos : 0 < a
  price : Price p a
  low : Low q a

abbrev Stamp (p : ℝ) (a : K) : Prop := Tag p p a

theorem feeOf_eq {p : ℝ} {a : K} (h : ExactPrice p a) : feeOf a = p := by
  have e : ∃ p, ExactPrice p a := ⟨_, h⟩
  rw [feeOf, dite_eq_left e]
  exact e.choose_spec.uniq h

namespace Tag

variable {p q r s' : ℝ} {a b : K}

theorem ne_zero (ha : Tag p q a) : a ≠ 0 := ha.pos.ne'

theorem weaken (ha : Tag p q a) (hr : r ≤ p) (hs : q ≤ s') :
    Tag r s' a := ⟨ha.pos, ha.price.mono hr, ha.low.mono hs⟩

theorem le (ha : Tag p q a) : p ≤ q := ha.price.le ha.low

theorem exactPrice (ha : Tag p p a) : ExactPrice p a :=
  ⟨ha.price, ha.low⟩

theorem of_exact (h : ExactPrice p a) (hp : 0 < a) : Stamp p a :=
  ⟨hp, h.price, h.low⟩

theorem fee (ha : Tag p p a) : feeOf a = p := feeOf_eq ha.exactPrice

theorem fee_spec (ha : Tag p q a) : Stamp (feeOf a) a := by
  obtain ⟨t, ht⟩ := between ha.price ha.low
  rw [feeOf_eq ht]
  exact of_exact ht ha.pos

theorem fee_le (ha : Tag p q a) : feeOf a ≤ q := ha.fee_spec.price.le ha.low

theorem le_fee (ha : Tag p q a) : p ≤ feeOf a := ha.price.le ha.fee_spec.low

theorem lt (ha : Tag p q a) (hb : Tag r s' b) (h : s' < p) : a < b := by
  have e := (ha.price.high h).abs_lt hb.low
  rwa [abs_of_pos ha.pos, abs_of_pos hb.pos] at e

theorem mon (p : ℝ) : Stamp p (mon p) := of_exact (.mon p) (mon_pos _)

theorem one : Stamp 0 1 := of_exact .one zero_lt_one

theorem mul (ha : Tag p q a) (hb : Tag r s' b) : Tag (p+r) (q+s') (a*b) :=
  ⟨mul_pos ha.pos hb.pos, ha.price.mul hb.price, ha.low.mul hb.low⟩

theorem inv (ha : Tag p q a) : Tag (-q) (-p) a⁻¹ :=
  ⟨inv_pos.mpr ha.pos, ha.low.inv, ha.price.inv ha.ne_zero⟩

theorem div (ha : Tag p q a) (hb : Tag r s' b) : Tag (p-s') (q-r) (a/b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg, sub_eq_add_neg]
  exact ha.mul hb.inv

theorem pow (ha : Tag p q a) (n : ℕ) : Tag (p*n) (q*n) (a^n) := by
  rw [mul_comm p, mul_comm q]
  exact ⟨pow_pos ha.pos _, ha.price.pow n, ha.low.pow n⟩

theorem sandwich {c : K} (ha : Tag p q a) (hb : Tag r s' b)
    (h : a ≤ c) (h' : c ≤ b) : Tag r q c :=
  have pos := ha.pos.trans_le h
  ⟨pos, hb.price.of_le pos.le h', ha.low.of_abs_le
    (by rwa [abs_of_pos ha.pos, abs_of_pos pos])⟩

theorem read_between (ha : Tag p q a) (hb : Tag r s' b)
    {x y z : Hy ℝ} (hx : Reads a x) (hy : Reads b y)
    (h : Ev (x ≤ z ∧ z ≤ y)) :
    Reads (K.of z) z ∧ Tag r q (K.of z) := by
  have hz : Moderate z :=
    hy.moderate.of_bound (.of_le
      (((hx.ev_pos ha.pos).and h).mono (fun h => h.1.le.trans h.2.1))
      (h.mono (fun h => h.2)))
  exact ⟨hz.reads, ha.sandwich hb
    (hx.le hz.reads (h.mono (fun h => h.1)))
    (hz.reads.le hy (h.mono (fun h => h.2)))⟩

end Tag

/-! ## Block scale -/
end
variable [Request] [Design] [Forecast] [Block] [z : Zoom] [Desk] [Calendar]

/-- Visit data at the world index. -/
@[expose] def visit {α : Type} (x : Hy α) : Hy α :=
  fun [_] => @x world

theorem visit_early {α : Type} (x : Hy α) (h : ¬ Late) [UIdx] :
    visit x = x := by
  unfold visit
  rw [actual h]

theorem visit_d_pos [UIdx] : 0 < visit d :=
  (@Block.tiny _ _ _ world).pos

theorem visit_d_lt [UIdx] : visit d < 1 :=
  (@Block.tiny _ _ _ world).lt_one

theorem scale_read : Reads scale (visit d) :=
  ((Moderate.const 1).of_bound (.of_le
    (.of_forall visit_d_pos.le)
    (.of_forall visit_d_lt.le))).reads

theorem scale_early (h : ¬ Late) : scale = mon 1 := by
  have := zoom h
  subst z
  exact ((Reads.mon 1).congr (.of_forall (by
    intro u
    change stepR 1 = visit d
    rw [visit_early d h, stepR_eq, Real.rpow_one]; rfl))).of_eq

theorem dw_early (h : ¬ Late) : dw = 1 :=
  feeOf_eq (scale_early h ▸ ExactPrice.mon 1)

private theorem stamp_scale_late (h : Late) : Stamp 0 scale := by
  have pos : 0 ≤ scale := scale_read.nonneg (.of_forall visit_d_pos.le)
  have pr : Price 0 scale := Price.one.of_le pos
    (scale_read.le .one (.of_forall visit_d_lt.le))
  have bd (p : ℝ) (hp : 0 < p) : mon p ≤ scale := by
    apply (Reads.mon _).le scale_read
    filter_upwards [start, h.start_lt _ (mul_neg_of_pos_of_neg hp
      (neg_neg_of_pos lane.startWt_pos))] with u e t
    rw [e, Lane.start, stepR_eq, Real.rpow_mul Zoom.pos.le] at t
    rw [stepR_eq]
    exact (Real.rpow_lt_rpow_iff_of_neg visit_d_pos (Real.rpow_pos_of_pos Zoom.pos p)
      (neg_neg_of_pos lane.startWt_pos) |>.mp t).le
  have lo : Low 0 scale := by
    rintro ⟨p, hp, hp'⟩
    obtain ⟨q, hq, hq'⟩ := exists_between hp
    exact ((le_abs_self _).trans_lt (hp'.high hq').abs_lt_mon).not_ge (bd q hq)
  exact ⟨pos.lt_of_ne lo.ne_zero.symm, pr, lo⟩

theorem dw_late (h : Late) : dw = 0 := (stamp_scale_late h).fee

theorem dw_cases : dw = 0 ∨ (dw = 1 ∧ ¬ Late) := by
  by_cases h : Late
  · exact Or.inl (dw_late h)
  · exact Or.inr ⟨dw_early h, h⟩

theorem dw_nonneg : 0 ≤ dw :=
  dw_cases.elim (fun h => h.ge) (fun h => zero_le_one.trans h.1.ge)

theorem stamp_scale : Stamp dw scale := by
  by_cases h : Late
  · rw [dw_late h]; exact stamp_scale_late h
  · rw [dw_early h, scale_early h]
    exact Tag.mon 1

omit [Request] [Design] [Forecast] [Block] [Desk] [Calendar] in
theorem Tag.read_rpow {a : K} {x : Hy ℝ} {p : ℝ} (ha : Stamp p a)
    (hx : Reads a x) (r : ℝ) :
    Reads (K.of (x ^ r)) (x ^ r) ∧ Stamp (p*r) (K.of (x ^ r)) := by
  have pos := hx.ev_pos ha.pos
  have hr := (hx.exactPrice_iff.mp ha.exactPrice).rpow (Budget.subpow_powers 0 _)
    (.const r) pos (.of_forall (stepR_pos _))
  have eqn : (fun [UIdx] => stepR p ^ r) = (fun [UIdx] => stepR (p*r)) := by
    funext u
    rw [stepR_eq p, stepR_eq (p*r), Real.rpow_mul Zoom.pos.le]
  rw [eqn] at hr
  have rd := ((moderate_stepR _).of_bound (hr.1.mono thin_le_wide)).reads
  have ep := rd.exactPrice_iff.mpr hr
  exact ⟨rd, .of_exact ep ((rd.nonneg
    (pos.mono (fun h => (Real.rpow_pos_of_pos h r).le))).lt_of_ne ep.ne_zero.symm)⟩

theorem read_power (r : ℝ) :
    Reads (K.of (visit d ^ r)) (visit d ^ r) ∧ Stamp (dw*r) (K.of (visit d ^ r)) :=
  stamp_scale.read_rpow scale_read r

/-! ## Reading the tables -/

@[expose] def mass : K := scale ^ s 800
abbrev mw : ℝ := dw * s 800

theorem stamp_mass : Stamp mw mass := stamp_scale.pow _

theorem read_mass : Reads mass (visit m) :=
  (scale_read.pow (s 800)).congr (.of_forall (by
    intro u
    exact (Real.rpow_natCast (visit d) (s 800)).symm))

section
variable [Bell]

@[expose] def slow : K := K.of (visit Bell.slow)
@[expose] def den : K := K.of (visit Bell.den)

private theorem slow_aux :
    Reads slow (visit Bell.slow) ∧ Tag (mw * 0.5) (mw * 2) slow := by
  obtain ⟨r, t⟩ := stamp_mass.read_rpow read_mass 0.5
  simpa only [Nat.cast_ofNat] using! (stamp_mass.pow 2).read_between t
    (read_mass.pow 2) r
    (z := visit Bell.slow)
    (.of_forall (fun [_] => @Bell.slow_bounds _ _ _ _ world))

private theorem den_aux :
    Reads den (visit Bell.den) ∧ Tag (-(mw * 4)) 0 den := by
  simpa only [Nat.cast_ofNat] using! Tag.one.read_between (stamp_mass.pow 4).inv
    .one ((read_mass.pow 4).inv (stamp_mass.pow 4).ne_zero)
    (z := visit Bell.den)
    (.of_forall (fun [_] => @Bell.den_bounds _ _ _ _ world))

theorem read_slow : Reads slow (visit Bell.slow) := slow_aux.1
theorem read_den : Reads den (visit Bell.den) := den_aux.1

theorem tag_slow : Tag (mw * 0.5) (mw * 2) slow := slow_aux.2
theorem tag_den : Tag (-(mw * 4)) 0 den := den_aux.2

theorem one_le_den : 1 ≤ den :=
  Reads.one.le read_den (.of_forall (@Bell.den_bounds _ _ _ _ world).1)

end

section
variable [AlmanacTables]

@[expose] def multiple : K := K.of (visit AlmanacTables.multiple)
@[expose] def gap : K := K.of (visit AlmanacTables.gap)

private theorem multiple_aux :
    Reads multiple (visit AlmanacTables.multiple) ∧ Tag (-(mw * s 225)) 0 multiple :=
  Tag.one.read_between (stamp_mass.pow (s 225)).inv
    .one ((read_mass.pow _).inv (stamp_mass.pow _).ne_zero)
    (z := visit AlmanacTables.multiple)
    (.of_forall (fun [_] => @AlmanacTables.multiple_bounds _ _ _ _ world))

private theorem gap_aux :
    Reads gap (visit AlmanacTables.gap) ∧ Tag (mw * 1.7) (mw * 2.2) gap := by
  obtain ⟨r, t⟩ := stamp_mass.read_rpow read_mass 2.2
  obtain ⟨r', t'⟩ := stamp_mass.read_rpow read_mass 1.7
  exact t.read_between t' r r'
    (.of_forall (fun [_] => @AlmanacTables.gap_bounds _ _ _ _ world))

theorem read_multiple : Reads multiple (visit AlmanacTables.multiple) := multiple_aux.1
theorem read_gap : Reads gap (visit AlmanacTables.gap) := gap_aux.1

theorem tag_multiple : Tag (-(mw * s 225)) 0 multiple := multiple_aux.2
theorem tag_gap : Tag (mw * 1.7) (mw * 2.2) gap := gap_aux.2

theorem one_le_multiple : 1 ≤ multiple :=
  Reads.one.le read_multiple (.of_forall (@AlmanacTables.multiple_bounds _ _ _ _ world).1)

@[expose] def gapFee : ℝ := feeOf gap

theorem stamp_gap : Stamp gapFee gap := tag_gap.fee_spec

theorem gapFee_bounds : mw * 1.7 ≤ gapFee ∧ gapFee ≤ mw * 2.2 :=
  ⟨tag_gap.le_fee, tag_gap.fee_le⟩

end

/-! ## Weights by year -/

variable {i j : ℤ}

theorem early_index (h : ¬ Late) : ∃ n : ℕ, Ev (here.i = n) :=
  Desk.early stage h

omit [Block] [Calendar] in
theorem early_of_le (n : ℤ) (h : Ev (here.i + i ≤ n)) : ¬ Late := by
  intro hl
  obtain ⟨u, a, b⟩ := (h.and (hl (n+1-i))).exists_point
  omega

theorem offset (h : ¬ Late) (n : ℤ) : ∃ i, Ev (here.i + i = n) :=
  let ⟨k, hk⟩ := early_index h
  ⟨n-k, hk.mono (by intro u a; omega)⟩

theorem xw_start (h : Ev (here.i + i = 0)) : xw i = lane.startWt := by
  have he := early_of_le 0 (h.mono (fun a => a.le))
  have := zoom he
  subst z
  apply xw_of
  filter_upwards [start, h] with u a b
  change here.book.X (here.i + i) = _
  rw [b, Album.X_zero, a, actual he]
  exact Lane.start_eq _

variable [Compact]

omit [Block] [Calendar] in
theorem xw_next (i : ℤ) : xw (i+1) = xw i * (menu i).ratio := by
  rw [show xw (i+1) = fw i from rfl, fw_eq, stride, Compact.compact]

variable [Forecast.Ready]

theorem xw_year (n : ℕ) (h : Ev (here.i + i = n)) :
    xw i = lane.startWt * (s 240 : ℝ) ^ n := by
  induction n generalizing i with
  | zero => rw [pow_zero, mul_one]; exact xw_start h
  | succ n ih =>
    have he := early_of_le _ (h.mono (fun a => a.le))
    have := initial he
    have e : (menu (i-1)).ratio = s 240 := menu_v_first _ (by decide)
    rw [← sub_add_cancel i 1, xw_next, ih (h.mono (by intro u a; omega)), e, pow_succ,
      ← mul_assoc]

theorem xw_ge (n : ℕ) (h : Ev (n ≤ here.i + i)) :
    dw * lane.startWt * (s 240 : ℝ) ^ n ≤ xw i := by
  by_cases hl : Late
  · rw [dw_late hl, zero_mul, zero_mul]; exact (xw_pos i).le
  obtain ⟨j, hj⟩ := offset hl n
  obtain ⟨u, a, b⟩ := (h.and hj).exists_point
  rw [dw_early hl, one_mul, ← xw_year n hj]
  exact xw_strictMono.monotone (by omega)

theorem xw_le (n : ℕ) (h : Ev (here.i + i ≤ n)) :
    xw i ≤ lane.startWt * (s 240 : ℝ) ^ n := by
  obtain ⟨j, hj⟩ := offset (early_of_le _ h) n
  obtain ⟨u, a, b⟩ := (h.and hj).exists_point
  rw [← xw_year n hj]
  exact xw_strictMono.monotone (by omega)

variable [Bell] [AlmanacTables]

theorem x_eq (hi : Run i) (h : (slip i).age.val < 31) :
    (slip i).x = lane.startWt * (s 240 : ℝ) ^ (slip i).age.val :=
  xw_year _ (hi.year h)

omit [Forecast.Ready] in
theorem f_eq (i : ℤ) : (slip i).f = xw (i+1) := (xw_next i).symm

theorem x_ge (hi : Run i) :
    dw * lane.startWt ≤ (slip i).x := by
  simpa only [pow_zero, mul_one] using! xw_ge 0 hi

end Calendar

namespace Dawn

variable [Request] [Design] [Forecast] [Block] [Bell]

theorem x_eq (l : Lane) : (slip l).x = l.startWt :=
  letI := desk l
  letI := calendar l
  Calendar.xw_start (i := 0) (ev_const.mpr rfl)

theorem page_eq (l : Lane) : (slip l).page = firstMenu := by
  obtain ⟨u, h⟩ := (link l).page.exists_point
  rw [← h, opening]
  rfl

end Dawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
