module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchEngine

/-!
# Comparison rates

We tag normalized tickets by cycle number. For chamber I the error
target will ultimately be power small in wavelength; for chamber
E, little o of an inverse power of year. In `OnSchedule` we record
these choices on the calibration side. The other classes are on
the side of actual solutions and should be read together with
`ITracks`, `ETracks`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Filter
open scoped Matrix.Norms.Elementwise

/-- Scheduled normalized metrics. -/
class Issue where
  i : ℕ → V 4 → Mat 4 4
  e : ℕ → V 4 → Mat 4 4

def Issue.gi [Issue] (n : ℕ) := contracting 0 (Issue.i n)
def Issue.ge [Issue] (n : ℕ) := expanding 0 (Issue.e n)

variable [Era]

def Era.year (n : ℕ) := Era.cal.yearOfCycle n

def Era.Y (n : ℕ) : ℝ := Era.year n + 1

def Era.h (n : ℕ) := Era.cal.h (Era.year n)

namespace Merger

open BaseStation (P)
open Era

variable [BaseStation] [Issue]

class OnSchedule [Target] [BiSeries] [BiGauge] [ECore] [Interior.Scene] : Prop where
  step : ∃ a : ℝ, 0 < a ∧ ∀ p : V 4, rad (sp p) < 0.1304 →
    TendsCAt order2 atTop
      (fun n q => (h n ^ a)⁻¹ • (Issue.i (n + 1) q - Issue.i n q)) 0 p
  periodic : ∀ᶠ n in atTop, Function.Periodic (Issue.i n) (tx P 0)
  limit (p : V 4) : rad (sp p) < 0.1304 →
    TendsCAt (reserve Target.r) atTop Issue.i BaseStation.i p
  wave : ∀ᶠ n in atTop, Interior.Scene.h n = h n
  q_pos : 0 < Interior.Scene.q
  track : ∃ a : ℝ, 0 < a ∧ ∀ p : V 4, rad (sp p) < 0.1304 →
    TendsCAt order2 atTop
      (fun n q => (h n ^ a)⁻¹ • (BiSeries.i n q - Issue.i n q)) 0 p
  slack (n t) : BiSeries.δ n t = (Y (pageIndex n (cycle P t)) ^ 4)⁻¹
  book : IsBook Issue.e

variable [Run] [IField]

structure IAccurate (a : ℝ) : Prop where
  normalized {p : V 4} : -IField.margin < p 0 → rad (sp p) < 0.1302 →
    TendsCAt (order Run.r) deepI
      (fun nk p => (h (nk.1 + nk.2) ^ a)⁻¹ •
        (IField.i nk.1 (tx (nk.2 * P) 0 + p) - Issue.i (nk.1 + nk.2) p))
      0 p
  window {p : V 4} : -IField.margin < p 0 → rad (sp p) < 0.1302 →
    TendsCAt (order Run.r) deepI
      (fun nk p => (h (nk.1 + nk.2) ^ a)⁻¹ •
        (Coord.window (IField.phys nk.1) (nk.2 * P) (IField.unit nk.1 (nk.2 * P)) p -
         Issue.gi (nk.1 + nk.2) p))
      0 p
  drift (t : ℝ) :
    TendsCAt (order Run.r) deepI
      (fun nk s => (h (nk.1 + nk.2) ^ a)⁻¹ •
        (IField.c nk.1 (nk.2 * P + s) - IField.c nk.1 (nk.2 * P)))
      0 t

class IAccuracy : Prop where
  rate : ∃ a > 0, IAccurate a

variable [EField]

class EAccuracy : Prop where
  normalized (p : V 4) :
    TendsCAt (order Run.r) deep
      (fun nk p => Y (pageIndex nk.1 nk.2) ^ 3 •
        (EField.e nk.1 (tx (nk.2 * P) 0 + p) - Issue.e (pageIndex nk.1 nk.2) p))
      0 p
  window (p : V 4) :
    TendsCAt (order Run.r) deep
      (fun nk p => Y (pageIndex nk.1 nk.2) ^ 3 •
        (Coord.window (EField.phys nk.1) (nk.2 * P) (IField.unit nk.1 (-(nk.2 * P))) p -
         Issue.ge (pageIndex nk.1 nk.2) p))
      0 p

end Merger

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
