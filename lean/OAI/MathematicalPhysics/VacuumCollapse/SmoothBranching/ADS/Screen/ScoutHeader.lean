module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Optic

/-!
# Local input to collar tomography

We want finite Gaussian measurements through time jet 2
to read off a regular reference germ's curvature data.
This file defines what the decoder has to work on (after
normalizing clock and angle). Inner units throughout.
See ADS.

We suppose we see a piece of inner solution with an overlap
annulus stretching from inner to outer scales. On the inner side
it agrees with the pilot up to second order error; on the outer
side with a regular reference up to first order error. All this
for a wide time interval and with good angular regularity. On the
whole overlap we impose Laurent-log matching. No equation of the
regular reference need be assumed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext AxK
open scoped Matrix

variable [Request] [Design] [Block]

structure Scroll where
  /-- Physical metric, from screen into overlap with the regular reference. -/
  g : Inn
  /-- Screen adjustment. -/
  a : K → Knob
  /-- Regular germ for comparison in that overlap. -/
  sheet : Inn

namespace Scroll

abbrev leaf : ℝ := s 490
abbrev wide : ℝ := leaf - life
abbrev small : ℝ := 2 * life - 10 * lumen

def circuit : Set K := {T | High wide T}
def book : Set (KV 4) := {x | High wide x}
def path (p : Pilot) : Set (KV 4) := extAF p.width ∩ book

/-- Required validity, only near one marked event (time zero). -/
structure Valid (p : Pilot) (s : Scroll) : Prop where
  lifts : LiftsOn s.g (path p)
  hol : ∀ x ∈ path p, Hol s.g (discAF p.width x)
  time : ∀ x ∈ path p, Hol (fun T => s.g (ktx T (ksp x))) circuit
  symm : ∀ x ∈ path p, (s.g x).IsSymm
  even : ∀ x ∈ path p, EvenAt s.g x
  vacuum : ∀ x ∈ path p, EE.Spot.ricci s.g x = (-3 * ftn^2) • s.g x
  neck : ∀ T ∈ circuit, ∀ n : KS2, Neck.Both (mon (-wide))
    (fun y => s.g (ktx T (y⁻¹ • n.1)))
  close : ∀ x ∈ path p, High 0 (s.g x - p.g x)
  inner : ∀ x ∈ path p, Price (-leaf) (srad x) → Price small (s.g x - p.g x)
  outer : ∀ x ∈ path p, Price (life - 2 * leaf) (srad x)⁻¹ →
    Price (life - 10 * lumen) (s.g x - s.sheet x)
  adjustment : ∀ T ∈ circuit, RegularZ p.width (s.a T).1 Set.univ
  cost : ∀ T ∈ circuit, ∀ n, Price small ((s.a T).1 n)
  parity : ∀ T ∈ circuit, ∀ n, (s.a T).1 (-n) = (s.a T).1 n
  wide_a : ∀ n, Hol (fun T => (s.a T).1 n) circuit
  rates : ∀ T ∈ circuit, (s.a T).2 = (1, 0)
  gap : ∀ T ∈ circuit, Kin.gap p s.g (s.a T) T = 0
  msg : ∀ T ∈ circuit, Kin.msg p s.g (s.a T) T = 0
  sheet_symm : ∀ x ∈ book, (s.sheet x).IsSymm
  sheet_lifts : LiftsOn s.sheet book
  sheet_hol : Hol s.sheet book
  sheet_close : ∀ x ∈ book, High 0 (s.sheet x - keta 4)

/-- Target electric readings, framed and rescaled as for `lamp`. -/
def printInk (s : Scroll) : Spectrum :=
  mon (-lumen) •
    (Matrix.of fun i j =>
      Optic.curv (ftn^2) s.sheet 0 i.succ 0 j.succ 0 / ftn^2,
     fun k l => Matrix.of fun i j =>
      Optic.hess (ftn^2) s.sheet 0 k.succ l.succ i.succ 0 j.succ 0 / ftn^4)

end Scroll

open Kiosk

/-- Choice of measurements and decoder, good for all such samples. -/
class AccuracyTheory : Prop where
  accurate (p : Pilot) : p.Worthy → ∃ r : Reader, r.Ok ∧ ∀ s : Scroll, s.Valid p →
    Price (life - 10^40 * lumen) (r.decode (traceJets p.width r s.g 0) - s.printInk)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
