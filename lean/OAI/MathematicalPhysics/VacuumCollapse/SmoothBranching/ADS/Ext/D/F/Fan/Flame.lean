module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Ash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.House

/-!
# Final splitting

Interface for the renewal in ADS `demit` by a splitting (before emission).
It keeps the house fixed. We start a new passive phase in the process of
splitting, but for the emission step we do not use either passive clock:
they are specialized in `Ash`. Rotation keys (including a separate passive
angle) stay in use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pict T.Glide
open scoped Matrix

/-- Passive clock parameters (feeds). -/
abbrev Feed := Fin 2

variable [Zoom]

/-- Line with a pair of passive clocks besides the sky. -/
abbrev Braid := Line Feed

def incoming {s : Studio} (w : K → Wind s) : Braid :=
  fun k => (w (pass k 0)).metric (sky k)

variable [Request] [Design] [Forecast]

/-- Entering with prior work near a stationary anchor, and old labels
on cleared rays. -/
structure Coat (b : House) (w : K → Wind b.active) (C : Cast) : Prop
    extends b.Entry .fan (incoming w) where
  close (t a X) : 0 ≤ b.h.level X → b.h.level X ≤ 2.02*b.z.dial.Ldiam →
    Price (b.z.x*b.y.page.v 233.38) ((w t).metric a X - b.ga X)
  cast : C.Clear b.y b.h.ann b.h.mz b.h.lam (geo b.y)
  coat (i j) : C.Coat b.y b.h.ann
    {q | Fuzzy (1e-14*b.z.dial.Ldiam) (q 2) ∧ Fuzzy (q 2) (2*b.z.dial.Ldiam)}
    (fun t a X => (w t).metric a X i j)

/-- The result after splitting. -/
structure Risen (b : House) (w : K → Wind b.active) (C : Cast) (a : Ash b.active) : Prop
    extends a.Good b.c b.ga, b.Storm b.goal 0.58 30 .entered a.wind where
  tuned : a.Tuned b.c C.lamp
  issue : Card.Issue b.y b.h.ann C a.ink
  rear (v X) : 2e-10*b.z.dial.Ldiam ≤ b.h.level X ∨
      b.h.level X ≤ -0.5*b.z.dial.Ldiam →
    a.wind.g v X = (w 0).g v X

/-- Provider. -/
class Spark [Request] [Design] [Forecast] [Block] : Prop where
  split [Zoom] {b : House} {w C} : b.Lawful → Coat b w C → ∃ a, Risen b w C a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
