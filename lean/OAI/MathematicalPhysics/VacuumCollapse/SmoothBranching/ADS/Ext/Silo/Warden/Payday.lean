module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.DawnHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Secular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue

/-!
# Foundation payday

Budget for quiet repair at dawn and at a step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

/-!
## Foundation budget arithmetic

Along with stipend arithmetic for width, we check

* room to cover the quiet core (even with the previous year's scale);
* secular error, leaving a margin to absorb yearly increments.

-/

section
open ZoomCalc

open Ultra

variable [Request] [Design] [Forecast] [Zoom]

theorem stipend_pos (y : Slip) : 0 < stipend y := by
  unfold stipend
  eprice [y.pos]

theorem stipend_le (y : Slip) : stipend y ≤ y.x := by
  unfold stipend
  eprice [y.pos]

theorem fee_le (y : Slip) : T.Glide.fee y.x y.page ≤ stipend y / 3 := by
  unfold stipend
  eprice [y.pos]

namespace BaseYear

open Stage Calendar

variable [Block] [Desk] [Calendar]

/-- Uniform, even at the later desks. -/
theorem small : scale ≤ 1 / 2 := by
  refine scale_read.le ((Reads.one).div (Reads.ofNat 2) (by norm_num)) ?_
  refine .of_forall ?_
  intro u
  change @Block.scale _ _ _ world ≤ _
  let v := world
  let h := @Block.tiny _ _ _ v
  have ht := h.log (Nat.zero_le _)
  rw [pow_zero] at ht
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h.pos)
  rw [Real.log_inv] at hl
  rw [one_div]
  exact (le_inv_comm₀ h.pos (by norm_num)).mpr (by linarith only [hl, ht])

abbrev k (l : Lane) := if l = .main then s 650 else s 560

private theorem tiny {n : ℕ} (hn : 400 ≤ n) : scale ^ n ≤ 1e-100 :=
  calc
    _ ≤ (1 / 2 : K) ^ n := pow_le_pow_left₀ stamp_scale.pos.le small _
    _ ≤ (1 / 2 : K) ^ 400 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ ≤ _ := by rw [show 400 = 20 * 20 by rfl, pow_mul]; norm_num

variable {h : Hall K} (hd : h.d = scale)

include hd

theorem err_stamp : Stamp (dw * k h.lane) h.err := by
  rw [Hall.err, hd]
  exact stamp_scale.pow _

theorem err_pos : 0 < h.err :=
  (err_stamp hd).pos

theorem err_price : Price 0 h.err :=
  (err_stamp hd).price.mono (mul_nonneg dw_nonneg (Nat.cast_nonneg _))

theorem err_tiny : h.err ≤ 1e-100 := by
  rw [Hall.err, hd]
  apply tiny
  split <;> eprice []

theorem err_budget : h.d ^ (if h.lane = .main then s 660 else s 561) ≤ h.err / 100 := by
  let k' : ℕ := if h.lane = .main then s 660 else s 561
  have gap : k h.lane + 400 ≤ k' := by unfold k k'; split <;> eprice []
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) gap)
  change h.d ^ k' ≤ _
  rw [hn, pow_add, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (err_pos hd).le
  rw [hd]
  exact (tiny (by omega)).trans (by norm_num)

omit hd

variable [Desk.Compact] [Bell] [AlmanacTables]
local notation "y" => slip 0

theorem old_stipend : stipend y < (y).old := by
  unfold stipend
  eprice []

theorem gap {w : ℝ} (hr : h.ann.Regular w) (hcost : w ≤ stipend y) :
    1e6 * ((y).oldX ^ 10)⁻¹ ≤ h.ann.a * h.ann.quiet / 3 := by
  rw [(normal 0).oldX]
  zprice +sign [hr.a.pos, hr.quiet.pos, hr.a.inv, hr.quiet.inv, hr.width, hcost.trans_lt old_stipend]

omit [Forecast] [Zoom] [Desk] [Calendar] [Desk.Compact] [Bell] [AlmanacTables] in
private theorem k_lt (l : Lane) : (k l : ℝ) < l.startWt := by
  unfold k Lane.startWt
  cases l <;> simp only [↓reduceIte, reduceCtorEq] <;> eprice []

variable [Forecast.Ready]

private theorem k_budget : dw * k lane < (y).x := by
  rcases dw_cases with hd | ⟨hd, _⟩
  · rw [hd, zero_mul]; exact (y).pos
  exact (mul_lt_mul_of_pos_left (k_lt lane) (by rw [hd]; exact zero_lt_one)).trans_le (x_ge today)

include hd in
theorem margin (hl : h.lane = lane) : 100 * (y).X⁻¹ < h.err := by
  rw [(normal 0).X]
  have hk : dw * k h.lane < (y).x := hl.symm ▸ k_budget
  zprice +sign [(err_stamp hd).low, err_pos hd, hk]

end BaseYear

open Calendar
open Stage

theorem base_int {l : Lane} {a : Slip} (t : a.Timing l) {z : K}
    (hs : IntK (a.time.inherited * z / (2 * K.pi))) : IntK (z / (2 * K.pi)) := by
  have := t.inherited_int.mul hs
  rwa [← mul_div_assoc, inv_mul_cancel_left₀ t.inherited_pos.ne'] at this

end

/-!
## Foundation budget from venue data

Uniform in the choice of marked calendar (at step or dawn).
-/

section
open ZoomCalc

open Ultra Stage T.Fill

variable [Zoom] {h : Hall K} {V : Cloth K}

lemma drift_mono {g : K → Cloth K} {ε ε' : K} (hd : Drift V g ε) (h : ε ≤ ε') :
    Drift V g ε' :=
  fun n hn vx hs hf hs' i j => (hd n hn vx hs hf hs' i j).trans h

variable [Request] [Design] [Block] [DriftTheory] [LowTheory]

theorem Gross.achieves {w : ℝ} {b : Spacing K} {r : K} {g : K → Cloth K}
    (G : Gross w h b V r g) (hr : r ≤ 6) (hd : Drift V g h.err)
    (ht : h.err ≤ 1e-100) (hw : ∀ x, Wholesome 1e-6 (V x)) :
    Paid w h b V r g := by
  have t : Taut w h V g :=
    ⟨G.width, G.symm, hd, fun v x hx => G.fake v x (hr.trans hx)⟩
  have wh (v x) := t.wholesome ht v x (hw x)
  exact ⟨G, t, fun v x => (wh v x).healthy (by norm_num) (by zprice []), wh⟩

open Calendar
variable [Forecast] [Desk] [Desk.Compact] [Calendar] [Bell] [AlmanacTables] [Forecast.Ready]
local notation "y" => slip 0

theorem budget [RepairTheory] {w : ℝ} {early : Prop}
    {V' : Hy (Cloth ℝ)} {a' : Hy (T.Glide.Ann ℝ)} (hd : h.d = scale)
    (I : Upon w early h V V') (link : h.ann.Link a')
    (cost : w ≤ T.Glide.fee (y).x (y).page)
    (start : (y).age = 0 → early ∧ bill h.lane = 1.71 * (y).f * (y).page.K) :
    Foundation y h V (repair a' V') := by
  let Q := repairK h.ann V
  have c : w ≤ stipend y := (cost.trans (fee_le y)).trans (by linarith only [stipend_pos y])
  have law := RepairTheory.law I.regular.toRegular V
  have width : UniformZ (stipend y) Q :=
    (law.width I.width).mono' (by linarith only [cost.trans (fee_le y)])
  have gross : Gross (stipend y) h (y).time V 4 (fun _ => Q) :=
    { width := width.pre_snd
      symm := fun _ x => law.symm x (I.symm x)
      fake := fun _ => law.far
      time := fun hs _ x => law.time (I.time (base_int (timing today) hs.fast) x)
      axial := fun hz _ x => law.axial (I.axial hz x) }
  have drift := drift_mono I.drift (BaseYear.err_budget hd)
  have tiny := BaseYear.err_tiny hd
  have gap := BaseYear.gap I.regular c
  have central := RepairTheory.central I.regular V
  refine
    { stipend_pos := stipend_pos y
      stipend_le := stipend_le y
      regular := I.regular.mono c
      venue := I.width.mono' c
      wholesome := I.wholes
      healthy := fun x => (I.wholes x).healthy (by norm_num) (by zprice [])
      paid := gross.achieves (by norm_num)
        (drift_mono drift (by linarith only [BaseYear.err_pos hd])) tiny I.wholes
      width := width
      toric := ?_
      gap := gap
      central := central
      near := ?_
      models := law.models link I.models
      price := ?_
      drift := drift
      err_price := BaseYear.err_price hd
      err_tiny := tiny }
  · intro hl x
    have t := I.toric hl x
    exact ⟨fun z => law.time (t.time z), fun z => law.axial (t.axial z)⟩
  · intro v x hx
    have : 0 < (y).oldX := mon_pos _
    exact central x (hx.trans ((mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans gap))
  · intro hy x
    rw [← (start hy).2]
    exact law.price x (I.ticket (start hy).1 x)

end

/-!
## Providing the foundation budgets

For the step on either lane, we have the invoice from the fill.
Dawn on the main uses the explicit first menu calculation.
-/

section
open ZoomCalc

open Ultra Stage
variable [Request] [Design] [Forecast] [Block] [Bell] [Forecast.Ready]

private theorem dawnCost : T.Fill.cost .main ≤
    T.Glide.fee (Dawn.slip .main).x (Dawn.slip .main).page := by
  rw [Dawn.x_eq, Dawn.page_eq, T.Fill.cost, Lane.startWt, ite_eq_left rfl]
  eprice []

omit [Forecast.Ready] in
private theorem dawnBill : T.Fill.bill .main =
    1.71 * (Dawn.slip .main).f * (Dawn.slip .main).page.K := by
  rw [Slip.f, Dawn.x_eq, Dawn.page_eq]
  rfl

variable [Aperture] [Vista] [RepairTheory] [DriftTheory] [LowTheory]

theorem dawnHub [T.Glide.Early] [T.Glide.Early.Safe] [T.Fill.DawnHub] : DawnHub := by
  let := Dawn.desk .main
  let := Dawn.calendar .main
  let := AlmanacTables.dummy
  exact ⟨budget rfl T.Fill.DawnHub.holds T.Glide.Early.Safe.link dawnCost
    (fun _ => ⟨trivial, dawnBill⟩)⟩

open Calendar in
theorem entry [AlmanacTables] [Script] [T.Glide.Safe] [T.Fill.Entry] : Entry where
  budget := by
    intros
    let := Scenario.calendar
    exact budget rfl T.Fill.Entry.holds T.Glide.Safe.holds.link (T.Fill.Entry.budget 0 today)
      (fun hy => ⟨today.early (hy ▸ by decide), T.Fill.Entry.charge 0 today hy⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Warden.dawnHub
  SmoothBranching.ADS.Ext.Silo.Warden.entry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
