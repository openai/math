module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawWarm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Tune.SysEcho
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Igniting probes

ADS jbelt. Economics of activating probes at a given layer.
We need that readings incurring such a charge are small enough
(even with the large number of interactions and very long
words), and the measured echoes are accurate.

Included here for convenience are a few estimates relating the
loaded and unloaded price scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pod

variable [Request] [Design] [Forecast]

section
variable [Zoom]

/-- Price through all paths. -/
def Pod.Bill.At {b : Book} (s : Stage) (p : ℝ) (P : Bill b) :=
  ∀ i x, x.Allowed s → Price p (P i x)

namespace Tune

variable (s : Stage)

/-- General estimates on costs in an activation at layer `j`. -/
structure ColdPrice (b : Book) (T : Tree Empty b)
    (cap j : ℕ) (f : Degree Empty → Ink b.Wave → KC) : Prop where
  price : Bill.At s (s.digit j - s.fy (s.v 218)) (T.tally cap f)
  extra : (∀ d m, d.size ≤ cap → m.card ≤ cap →
      d.size = s.probeLen j → m.card = s.probeLen j → f d m = 0) →
    Bill.At s (s.digit j + 0.3 * s.rCost) (T.tally cap f)
  pay (i a) : b.side a.2 ≠ 1 → (T.tally cap f).pay i a = 0

end Tune
end

section
variable [Zoom] [Det.Temper] [Casting]

namespace Tune

/-- At full seating. -/
structure Ignition (S : Seats) (s : Stage) (G : Rest) : Prop where
  cold {r w cap j f} :
    r.Valid s w → Fuel S.toAlbum s r →
    cap ≤ s.shelves → j ≤ s.finale → Flash S.toBook cap j f →
    ColdPrice s S.toBook ((S.scene s G).brew r) cap j f
  warm {R : Drive s S.toBook} {c w j f} :
    R.Warm c w → Fuel S.toAlbum s R.row →
    j ≤ s.finale → Flash S.toBook (cap c) j f →
    (∀ d m, d.size ≤ cap c → m.card ≤ cap c → d.Dry → f d m = 0) →
    Bill.At s (s.digit j + s.fy (s.v 231.51)) ((R.tree c).tally (cap c) f)
  echo {k} : S.Chair s k → k.Valid s → Echo S s G k

end Tune
end

class IgnitionTheory [Det.Temper] [Casting] : Prop where
  ignition [Zoom] {S : Seats} {s : Stage} {G} :
    S.Ready s G .tanner → s.Valid → Soft.Calm s G → Tune.Ignition S s G

namespace Seats.Ready
export IgnitionTheory (ignition)
end Seats.Ready

/-! ## Price translations with loading -/

variable [Zoom] {s : Stage} {c : Chamber}

namespace Tune

structure Funds (s : Stage) (c : Chamber) : Prop where
  goal : s.goal ≤ c.p
  upper : c.p ≤ 2 * s.goal
  hot : s.fy (s.v 220) ≤ D.Studio.hot c.z
  stamp (i) : 0.9 * s.goal / 10 ^ 14 ≤ stamp c i
  cap_lo : s.m.v 241 ≤ cap c
  cap_hi : cap c ≤ s.shelves

theorem funds {G w j} (h : c.Ticket s G w j) : Funds s c := by
  have n := h.currency.advance
  have x := h.currency.future
  have p : c.p = s.weight * c.z.menu.v 240 * c.z.menu.v 234.5 := by
    simp [Chamber.p, Year.p, Year.f, x, Menu.ratio]
  have low' (q) : (s.m.v q : ℝ) ≤ c.z.menu.v q := by exact_mod_cast n.le q
  have hi (q) : (c.z.menu.v q : ℝ) ≤ s.m.v q + 1 := by exact_mod_cast n.small q
  have hw := s.weight_pos.le
  have low : s.goal ≤ c.p := by
    rw [p]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (low' _) (low' _) (by positivity) (by positivity)) hw
  have pos : 0 < s.goal := by eprice [s.weight_pos]
  refine ⟨low, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (hi _) (hi _) (by positivity) (by positivity)) hw).trans
      (by eprice [s.weight_pos])
  · rw [D.Studio.hot, x]
    exact mul_le_mul_of_nonneg_left (low' _) hw
  · intro i
    unfold stamp
    split
    · linarith
    · change _ ≤ 0.999 * (c.p / 10 ^ 14)
      linarith
  · rw [cap, h.blank.cap]
    exact le_trans (by eprice []) (n.le 241.25)
  · rw [cap, h.blank.cap]
    exact (n.small _).trans (by eprice [])

end Tune

theorem Pod.Drive.Warm.funds {b : Book} {R : Drive s b} {w}
    (h : R.Warm c w) : Tune.Funds s c := by
  obtain ⟨_,_,t⟩ := h.ticket
  exact Tune.funds t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
