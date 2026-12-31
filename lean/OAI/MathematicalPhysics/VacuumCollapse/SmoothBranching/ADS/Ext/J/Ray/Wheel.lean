module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook

/-!
# Optical frequency lattice test per team

A test has one common value `y` of the transverse slope coordinate. We use this
divisor test on local words, with the time frequency also allowed a fast translation.
If the divisor is small, we require slope (to get transversality) and, comparing two
such tests, proportionality in the three spatial frequencies and near-proportionality
in time.

By asking for this for a single team we do not have to compare the raw frequencies
produced in different catalogue constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

def divisor (s : Stage) (y : K) (f : Freq) (j h : K) : K :=
  let l := s.frame.lab f
  l.ell + j + h * s.Φ - s.c * l.q * y^2 + 2 * s.c * l.b * y

structure Hit (s : Stage) (b : Book) (t : Team) (y : K) (f : Freq) (j h : K) : Prop where
  witness : ∃ m : Ink b.Wave, m.card ≤ s.shelves ∧ b.Local s m ∧
    (∀ w ∈ m, b.team w.2 = t) ∧
    ∃ i, IntK i ∧ Price (s.fy (-(50 * s.b'))) i ∧ f = b.charge m.word + (i * s.fast, 0)
  hard : f.2 ≠ 0
  jint : IntK j
  hint : IntK h
  h_price : Price (s.ny (-s.H₀)) h
  y_price : Price (s.ny (-s.H₀)) y
  small : Price (s.fy (1000 * s.e)) (divisor s y f j h)

structure Wheel (s : Stage) (b : Book) (t : Team) : Prop where
  slope {y f j h} : Hit s b t y f j h →
    Low (s.fy (100 * s.e)) ((s.frame.lab f).b - (s.frame.lab f).q * y)
  pair {y f j h f' j' h'} : Hit s b t y f j h → Hit s b t y f' j' h' →
    f.2 * j' = f'.2 * j ∧ f.2 * h' = f'.2 * h ∧
    Price (s.fy 100) (f.2 * f'.1 - f'.2 * f.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
