module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysWords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Assigned seats

Pins at the wave frequencies are hard-band profiles with centers
on the side dictated by the book. They consequently sit in the
corresponding wing. Likewise any term in a hard band (with
combinatorial sector and book geometry) is entirely outside MID
and within the wing region on whichever side it lies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Seat

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {G : Rest}

theorem energy_gap {l : Label} {d : K} (low : Low 0 l.q)
    (h : s.Energy l d) : High (-s.belt) (d - l.pitch) := by
  by_contra bad
  have pair := low.mul (Low.pow bad 2)
  rw [Nat.cast_ofNat] at pair
  exact pair (Price.high h (by xpay s.weight_pos []))

omit [Request] [Design] [Forecast] in
private theorem sign_team (t : Team) (x : K) (h : |x - t.middle| ≤ 0.05) :
    0 < ((t.side : ℤ) : K) * x := by
  rw [abs_le] at h
  cases t <;> simp [Team.middle, Team.side] at * <;> linarith

theorem sign_pitch (hb : b.Valid s) (i) : 0 < ((b.side i : ℤ) : K) * b.pitch s i := by
  have h := sign_team _ _ (hb.location i)
  rw [← mul_div_assoc, div_pos_iff_of_pos_right (mon_pos _)] at h
  exact h

theorem sign_near (hb : b.Valid s) (law : b.Laws s)
    {i d} (hd : High (-s.belt) (d - b.pitch s i)) :
    0 < ((b.side i : ℤ) : K) * d := by
  have gap := hd.abs_lt (law.exact_pitch i).low
  have sign := sign_pitch hb i
  rcases Int.units_eq_one_or (b.side i) with plus|minus
  · simp [plus] at sign ⊢
    rw [abs_of_pos sign, abs_lt] at gap; linarith
  · simp [minus] at sign ⊢
    rw [abs_of_neg sign, abs_lt] at gap; linarith

theorem energy {ι κ : Type} [Finite ι] [Finite κ]
    {m : Ink b.Wave} {δ} {f : K4 → Matrix ι κ KC} {X}
    (B : b.Bark s) (hf : b.Cane s m δ f) (seed : s.seed δ)
    (hm : m.card ≤ s.shelves) (hx : f X ≠ 0) :
    s.Energy (b.tine s m δ) (Soft.lane s X) := by
  by_contra fail
  have sect := hf.sector fun h => hx (congrFun h X)
  refine hx (Matrix.ext fun i j => of_not_not fun nz => fail ?_)
  have cell := B.matrix.mp hf i j
  exact ((B.spared_iff sect seed hm cell.reg cell.flo).mpr cell).energy X nz

theorem lane [BookTheory] {ι κ : Type} [Finite ι] [Finite κ]
    {m : Ink b.Wave} {δ} {f : K4 → Matrix ι κ KC} {X}
    (hs : s.Valid) (hb : b.Valid s) (B : b.Bark s) (hf : b.Cane s m δ f)
    (seed : s.seed δ) (hm : m.card ≤ s.shelves)
    (hard : (b.charge m.word).2 ≠ 0) (hx : f X ≠ 0) :
    ExactPrice (-s.belt) (Soft.lane s X) :=
  hb.exact_energy hs hm (hf.sector fun h => hx (congrFun h X)) hard seed
    (energy B hf seed hm hx)

omit [Request] [Design] [Forecast] in
private theorem sign_iff {d : K} {e : ℤˣ} (h : 0 < ((e : ℤ) : K) * d) (e' : ℤˣ) :
    0 < ((e' : ℤ) : K) * d ↔ e = e' := by
  rcases Int.units_eq_one_or e with rfl|rfl <;>
    rcases Int.units_eq_one_or e' with rfl|rfl <;>
    simp at h ⊢ <;> first | exact h | exact h.le

theorem wing_near [PlaneTheory] (hs : s.Valid) (hb : b.Valid s) (law : b.Laws s)
    {i X} (hd : High (-s.belt) (Soft.lane s X - b.pitch s i)) (e) :
    Recovery.wing s e (X 2) = if b.side i = e then 1 else 0 := by
  have h := (law.exact_pitch i).add hd
  rw [add_sub_cancel] at h
  rw [Pay.wing_exact hs h]
  simp only [sign_iff (sign_near hb law hd)]

theorem letter_low (law : b.Laws s) (a) :
    Low 0 (s.frame.lab (b.letterFreq a)).q :=
  (law.tuned_letterNote a).audible.low

theorem tine_letter (s : Stage) (a : b.Letter) :
    b.tine s {a} 0 = s.frame.lab (b.letterFreq a) := by
  rw [Book.tine, Book.strand, b.charge_singleton]
  exact congrArg _ (add_zero _)

theorem wing_letter [PlaneTheory] {a : b.Letter} {f : MF} {X}
    (hs : s.Valid) (hb : b.Valid s) (law : b.Laws s) (B : b.Bark s)
    (hf : b.Cane s {a} 0 f) (hx : f X ≠ 0) (e) :
    Recovery.wing s e (X 2) = if b.side a.2 = e then 1 else 0 := by
  have hm : Multiset.card {a} ≤ s.shelves := by
    rw [Multiset.card_singleton]
    exact_mod_cast show (1:ℝ) ≤ s.shelves by xpay []
  have en := energy B hf Price.zero hm hx
  rw [tine_letter] at en
  apply wing_near hs hb law
  rw [← law.pitch_letter a]
  exact energy_gap (letter_low law a) en

theorem cane_pin [WF.HardTheory] (hs : s.Valid) (law : b.Laws s) (hg : s.Timber G) (a) :
    b.Cane s {a} 0 ((s.keys G).pin (b.letterNote s a)) := by
  refine ⟨?_, fun _ => .singleton _⟩
  rw [tine_letter]
  apply Stage.lit_of_hard _ (letter_low law a).ne_zero
  exact ((WF.HardTheory.actual hs hg).pinned (law.valid_letterVoice a)
    (law.tuned_letterNote a)).slot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Seat
