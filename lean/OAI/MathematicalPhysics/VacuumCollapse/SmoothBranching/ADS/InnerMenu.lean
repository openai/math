module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEligibility
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.SkyCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineSingular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.InnerPact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DialBand

/-!
# Seat validity; the singular stage target

Specification for **singular** seeds in the joint experiment of
"Bulk and both radiation fields". A valid seat has

* an eligible regular experiment (same waveform tests and bulk
  criterion as in the regular part),
* the special **seed** with its own calibrated radiation signal
  through its actual final cut, with a diary match,
* a bound to use for the assertion about every null geodesic ending
  at the tip.

See also:

* `Star.Leg.seat`: formats these fields
* `Star.Leg.HasCut`: genuine final cut, with the calibrated continuation
  being via the very box that represents the cut
* `Box.FoldCalibration`: runs precisely up to the box end, covers Scri,
  reads the final cut in static calibration, verifies news.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open ADS.Star

/-- Validity of the AF seed, experiment and cut for this request.
The higher `q` is a precision of the seed witness. -/
structure ValidSeat (Q : Quest) (q : ℕ) (s : Seat) (w : Obs.Dials) : Prop where
  seed : ∃ (l : Leg) (past : Box), Q.K + 1000 ≤ q ∧ l.Valid q ∧ l.HasCut ∧
    l.seed.Quiet past ∧ s = l.seat past ∧
    l.box.FoldCalibration ((Q.K + 10 : ℕ) : ℕ∞ω) ∧ past.PastCalibration ∧
    l.HasDiary (q + 50000) Q.fw Q.script w
  eligible : s.exp ∈ Eligible
  cut_cd : Cd (sph 2) line Q.K s.cut
  isOpen : IsOpen s.B
  signal_cd : ∀ p ∈ s.B, cyl.TensorAt Q.K s.signal p
  through (p : cyl) : p.1 ≤ s.cut p.2 → p ∈ s.B
  pos : 0 < s.bound

open StarMenu Ultra ScaleClock SweepTime

/-- Menu correctness, chosen before selecting actual requests
or passing to a precision stage. -/
class MenuOK [StarMenu] : Prop where
  firmware (K : ℕ) : 100 ≤ K → DialBand (fw K) ∧ ∀ f, fw K f → f.Valid
  valid (Q : Quest) : Wanted fw Q → ValidSeat Q (skyRank Q.K) (seat Q) (dials Q)

/-- Meeting finitely many tests for the singular experiment. -/
class StarStageAPI [StarMenu] [Request] [ScaleClock] [SweepTime] : Prop where
  win (Q : Quest) (h : Wanted fw Q) (ts : List (seat Q).exp.Test) :
    Ev (R.SLevel Request.k O Q (seat Q) (dials Q) ts)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
