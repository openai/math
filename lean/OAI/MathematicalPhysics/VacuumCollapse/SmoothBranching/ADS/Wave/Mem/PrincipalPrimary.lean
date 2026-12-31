module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Spine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolGlass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Chant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFMixed

/-!
# Primary membrane: principal stationary solution and its responses

Reflecting proof, ADS §hcell. At the primary the model is static
and axial. We set detuning by the occupation equation. For solving
at nearby poses we only need the rest sector; for the actual primary
we get a full station inverse, controlling nonconstant modes using the
horizontal matrices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open WGeo Pack

variable [Request] [Design] [Book] [Block] [Loom] [UniformPair]

/-- Primary detuning, in rescaled units. -/
def primaryNu (p : Pose) (V : KS2 → K) : Word :=
  let s := spine p V 0
  fun i => s.base.f i 0 0 * s.toll 0 s.base i 0 0

/-- The primary seat for a given pose and axial sky. -/
def primarySeat (p : Pose) (V : KS2 → K) : Seat :=
  spine p V (primaryNu p V)

/-- The primary seat for posed solves. -/
class PrimarySeed : Prop where
  head {p : Pose} {V} :
    p.Valid → RawSky V → (primarySeat p V).Head Meter.preset false
  joint {P R : Type} [Reps P R] {U : Set P}
    {p : P → Pose} {V : P → KS2 → K} :
    (∀ y ∈ U, (p y).Valid ∧ RawSky (V y)) →
    LiftsOn p U →
    LiftsOn (fun y : P × KS2 => V y.1 y.2) {y | y.1 ∈ U} →
    Seat.HeadJoint (fun y => primarySeat (p y) (V y)) (fun _ => Meter.preset) U false
  arc {p : K → Pose} {V : K → KS2 → K} :
    (∀ z ∈ delta, (p z).Valid ∧ RawSky (V z)) →
    Arc p → Arc V →
    (∀ z ∈ delta, Price 0.0001 (p z - p 0, V z - V 0)) →
    Seat.HeadArc (fun z => primarySeat (p z) (V z)) Meter.preset false

/-- Results at the actual primary. -/
structure Seat.Major (s : Seat) : Prop where
  head : s.Head Meter.preset true
  joint {P R : Type} [Reps P R] (U : Set P) :
    Seat.HeadJoint (fun _ => s) (fun _ => Meter.preset) U true
  skew : s.Skew true (1-a₀)
  notes : ∃ (R : Piper.Reed) (table : Word), R.Spaced s.board table ∧
    ∀ t : Tune, t.Fits s.board → t.vocal = true →
      R.notes s t (s.resolvent false (s.strike t))

class MajorClear [Prime] : Prop where
  major {V} :
    RawSky V →
    V (KS2.longitude 0 0) = Prime.stem.W (KS2.longitude 0 0) - Prime.stem.b →
    (primarySeat Prime.pose V).Major

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
