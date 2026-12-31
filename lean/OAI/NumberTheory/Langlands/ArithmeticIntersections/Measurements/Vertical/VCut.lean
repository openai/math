module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
# A finite cut

One vertical oscillator, transition Z available at t. Given symmetric span
and line, orient its endpoints according to sign of the desired cut. The two
literal pieces of Z use opposite variables of this oscillator and remain
live to the right/left respectively.

See `VCut.VCutCost` for pricing.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}


structure VCut where
  t : ℝ
  span : ℝ
  grade : ℝ
  slope : ℝ

namespace VCut
variable (v : VCut)

def Good : Prop := 0 < v.span ∧ v.slope ≠ 0

def lo : ℝ := v.t - v.span
def hi : ℝ := v.t + v.span

def line (s : ℝ) : ℝ := v.grade - (s-v.t)*v.slope


def row : ℝ := if 0 < v.slope then v.lo else v.hi
def power : ℝ := if 0 < v.slope then v.hi else v.lo

/-- Oscillator parameters. The auxiliary level and default base do not
affect the cut's standalone price. -/
def port (level : ℕ) (base : ℝ) : Port where
  row := v.row
  power := v.power
  cut := v.t
  bRow := v.line v.row
  bPower := v.line v.power
  level := level
  base := base

/-- Standalone price. -/
def fee (m : ℝ) : ℝ :=
  2 * v.span * Real.log (1 / (m * |v.slope|))

def X (o : Var) : Signal p L := fun _ => .X o

/-- Piece solid to the right (vertical frequencies below the cut). -/
def right (o : Var) (Z : Signal p L) : Signal p L :=
  if 0 < v.slope then X o + Z else -(X o)

def left (o : Var) (Z : Signal p L) : Signal p L := Z - v.right o Z

theorem left_eq (o) (Z : Signal p L) :
    v.left o Z = if 0 < v.slope then -(X o) else X o + Z := by
  unfold left right
  split <;> abel

@[simp] theorem line_t : v.line v.t = v.grade := by simp [line]

theorem line_lo : v.line v.lo = v.grade + v.span * v.slope := by
  simp [line,lo]

theorem line_hi : v.line v.hi = v.grade - v.span * v.slope := by
  simp [line,hi]

theorem line_row : v.line v.row = v.grade + v.span * |v.slope| := by
  by_cases h : 0 < v.slope
  · rw [row,ite_eq_left h,line_lo,abs_of_pos h]
  · rw [row,ite_eq_right h,line_hi,abs_of_nonpos (le_of_not_gt h)]
    ring

theorem line_power : v.line v.power = v.grade - v.span * |v.slope| := by
  by_cases h : 0 < v.slope
  · rw [power,ite_eq_left h,line_hi,abs_of_pos h]
  · rw [power,ite_eq_right h,line_lo,abs_of_nonpos (le_of_not_gt h)]
    ring

variable {v} {l : ℕ} {b s : ℝ}

theorem Good.lo (h : v.Good) : v.lo < v.t := sub_lt_self _ h.1

theorem Good.hi (h : v.Good) : v.t < v.hi := lt_add_of_pos_right _ h.1

theorem Good.lt (h : v.Good) : v.lo < v.hi := h.lo.trans h.hi

theorem Good.min (h : v.Good) : min v.row v.power = v.lo := by
  unfold row power
  split
  · exact min_eq_left h.lt.le
  · exact min_eq_right h.lt.le

theorem Good.max (h : v.Good) : max v.row v.power = v.hi := by
  unfold row power
  split
  · exact max_eq_right h.lt.le
  · exact max_eq_left h.lt.le

theorem Good.row_ne (h : v.Good) : v.row ≠ v.power := by
  unfold row power
  split
  · exact h.lt.ne
  · exact h.lt.ne'

theorem Good.port_lo (h : v.Good) : (v.port l b).lo = v.lo := h.min

theorem Good.port_hi (h : v.Good) : (v.port l b).hi = v.hi := h.max

theorem Good.active (h : v.Good) (hs : v.lo < s) (hs' : s < v.hi) :
    (v.port l b).Active s := by
  rw [Port.Active,h.port_lo,h.port_hi]
  exact ⟨hs,hs'⟩

theorem Good.rowFirst (h : v.Good) :
    (v.port l b).rowFirst = decide (0 < v.slope) := by
  by_cases hs : 0 < v.slope
  · simp [Port.rowFirst,port,row,power,hs,h.lt.le]
  · simp [Port.rowFirst,port,row,power,hs,not_le.mpr h.lt]

theorem Good.gap (h : v.Good) :
    (v.port l b).bPower < (v.port l b).bRow := by
  change v.line v.power < v.line v.row
  rw [line_power,line_row]
  have := mul_pos h.1 (abs_pos.mpr h.2)
  linarith

variable {S : OC.Scale} {K K' : Kit S p N L} {o : Var} {Z : Signal p L}

theorem Good.exists_ready [Finite L] (h : v.Good) (hK : K.Good) (hz : K.Live v.t Z) :
    ∃ l b, K.Ready (v.port l b) Z :=
  hz.exists_ready hK (tRow := v.row) (tPower := v.power)
    (by rw [h.min,h.max]; exact ⟨h.lo,h.hi⟩) _ _

/-- The indicated oscillator implements this cut. -/
structure Installed (v : VCut) (K : Kit S p N L) (o : Var) (Z : Signal p L) : Prop where
  good : v.Good
  mem : o ∈ K.osc.dom
  port : ∃ l b, K.osc.port o = v.port l b
  delta : K.osc.delta o = Z

theorem Good.insert (h : v.Good) (ho : o ∉ K.osc.dom) :
    v.Installed (K.insert o (v.port l b) Z) o Z where
  good := h
  mem := by simp
  port := ⟨_,_,Osc.insert_port ho⟩
  delta := Osc.insert_delta ho

namespace Installed

theorem extend (h : v.Installed K o Z) (hs : K.Sub K') : v.Installed K' o Z where
  good := h.good
  mem := hs.osc.dom h.mem
  port := by rw [hs.osc.port _ h.mem]; exact h.port
  delta := by rw [hs.osc.delta _ h.mem]; exact h.delta

theorem active (h : v.Installed K o Z) (hs : v.lo < s) (hs' : s < v.hi) :
    o ∈ K.osc.active s := by
  obtain ⟨_,_,he⟩ := h.port
  refine ⟨h.mem, ?_⟩
  rw [he]
  exact h.good.active hs hs'

theorem power (h : v.Installed K o Z) : K.osc.power o = X o + Z := by
  rw [Osc.power_eq,h.delta]
  rfl

theorem live_right (h : v.Installed K o Z) (hK : K.Good)
    (hs : v.t ≤ s) (hs' : s < v.hi) :
    K.Live s (v.right o Z) := by
  have ha := h.active (h.good.lo.trans_le hs) hs'
  have hc : K.Live s (K.osc.coord s true o) := hK.toGood.live_coord ha true
  have he : (K.osc.port o).shifted s true = decide (0 < v.slope) := by
    obtain ⟨_,_,he⟩ := h.port
    rw [Port.shifted,he,h.good.rowFirst]
    rcases hs.eq_or_lt with rfl|hs
    · simp [VCut.port]
    · simp [VCut.port,hs]
  unfold right
  split
  next hv =>
    rw [← h.power]
    have e : K.osc.coord s true o = K.osc.power o := funext fun _ => ite_eq_left (by simp [he,hv])
    rwa [e] at hc
  next hv =>
    have e : K.osc.coord s true o = X o := funext fun _ => ite_eq_right (by simp [he,hv])
    exact e ▸ hc.neg

theorem live_left (h : v.Installed K o Z) (hK : K.Good)
    (hs : s ≤ v.t) (hs' : v.lo < s) :
    K.Live s (v.left o Z) := by
  have ha := h.active hs' (hs.trans_lt h.good.hi)
  have hc : K.Live s (K.osc.coord s false o) := hK.toGood.live_coord ha false
  have he : (K.osc.port o).shifted s false = !decide (0 < v.slope) := by
    obtain ⟨_,_,he⟩ := h.port
    rw [Port.shifted,he,h.good.rowFirst]
    simp [VCut.port,not_lt.mpr hs]
  rw [left_eq]
  split
  next hv =>
    have e : K.osc.coord s false o = X o := funext fun _ => ite_eq_right (by simp [he,hv])
    exact e ▸ hc.neg
  next hv =>
    rw [← h.power]
    have e : K.osc.coord s false o = K.osc.power o := funext fun _ => ite_eq_left (by simp [he,hv])
    rwa [e] at hc

end Installed
end VCut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
