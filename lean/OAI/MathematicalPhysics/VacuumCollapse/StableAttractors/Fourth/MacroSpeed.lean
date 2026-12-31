module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Speeds, scales and clearances

Elementary consequences of a good clock's choices (`Macro.Clock`, `Time`).
The step time d is the reciprocal of D. As d is much smaller than both margins
(clearance δ and gap η), even a small positive power of d is small compared
to either. But d is still of magnitude zero at K. Move estimates up between
the three scales S, D and K via the `Lift` API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance

section
namespace Clock
open Ep (K)

theorem pos [Cur] (c : Clock) : 0 < c.d := inv_pos.mpr c.D.pos

theorem lt_one [Cur] (c : Clock) : c.d < 1 := inv_lt_one_of_one_lt₀ c.D.one_lt

theorem eventual (c : Clock) : Ev (0 < c.d) := Ev.all c.pos

theorem mag (c : Clock) : c.D.Mag (-1) c.d := c.D.val_mag.inv

namespace Good
variable [Epoch] {R : Region} {c : Clock} (h : c.Good R)
include h

theorem sd : c.S.Lift c.D := .of_bd h.domS
theorem dk : c.D.Lift K := .of_bd h.sub
theorem sk : c.S.Lift K := .of_bd h.scope.sub

theorem delta : c.D.Mag 0 c.δ := by
  dominance only [h.sd.bd h.scope.inv, h.scope.margin.pos, h.scope.margin.1.mono And.right]

theorem eta : c.D.Mag 0 c.η := by
  dominance only [h.gapInv, h.gap.pos, h.gap.1.mono And.right]

theorem d_mag : K.Mag 0 c.d := by
  constructor
  · exact h.dk.bd (c.mag.bd.mono (by norm_num))
  · simpa only [Clock.d, neg_zero] using h.sub.inv (Ev.all c.D.pos.ne')

theorem spare_sqrt (C : ℝ) : Ev (C * √c.d ≤ c.δ) := by
  unfold Clock.d
  dominance only [h.scope.margin.pos, h.delta]

end Good

theorem Good.shift [Epoch] {R : Region} {c : Clock} {a b : ℝ} {p q : ℋ (X 4)}
    (h : c.Good R) (hp : Ev (R.safeAt (b*c.δ) p)) (hab : a < b)
    {r : ℝ} (d : c.D.Bd r (q-p)) (hr : r < 0) :
    Ev (R.safeAt (a*c.δ) q) := by
  have hc := sub_pos.mpr hab
  have e : Ev (‖q-p‖ ≤ (b-a)*c.δ) := by
    generalize b - a = z at hc ⊢
    dominance only [d, hr, h.delta, hc, h.scope.margin.pos]
  evt [hp, e]
  exact hp.shift (by rw [dist_eq_norm]; linarith only [e])

end Clock
end

open Ep (K)
variable [Epoch]

theorem fuzz.pos : Ev (0 < fuzz) :=
  Ev.all (Real.rpow_pos_of_pos shutter_pos _)

theorem fuzz.mag : K.Mag (-(0.01 * (Ep.a * Ep.dr))) fuzz := by
  unfold fuzz
  dominance only [shutter_mag, show Ev (0 < Ep.shutter) from Ev.all shutter_pos]

theorem fuzz.small : ¬ K.Lo 0 fuzz := by
  dominance only [fuzz.mag, toll_pos]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
