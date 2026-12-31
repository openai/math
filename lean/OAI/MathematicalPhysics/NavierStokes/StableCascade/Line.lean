module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Raw.Road
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Wires
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Raw

open Analysis.AsymptoticField Set Score Calendar
open scoped FastVector

variable [Scale] [Params]

/-! ## The motor -/

/- Causal claims up to a time. The feed includes slot-wide scalar
viscosities, revealed after the beat span. -/
structure RateMatch (v : ℝ) (b b' : Bundle) : Prop where
  rate : EqOn (α b) (α b') (Iio v)
  warp : EqOn (warp b) (warp b') (Iio v)

structure RegularMatch (i : ℕ) (v : ℝ) (b b' : Bundle) : Prop
    extends RateMatch v b b' where
  scale : 0.12 ≤ v → m b = m b'
  regular : EqOn (regular b) (regular b') (Iio v)
  note : EqOn (lookNote (note b)) (lookNote (note b')) (Iio v)
  travel : EqOn (lookTravel (travel b)) (lookTravel (travel b')) (Iio v)
  main : EqOn (P b) (P b') (Iic v)
  landing {t} : t ≤ v → (toMain b t).toSeat = (toMain b' t).toSeat
  issued {t} : t ≤ v → (side b t).toSeat = (side b' t).toSeat
  still {t} : t ≤ v → (arm i b t).still = (arm i b' t).still
  arm : EqOn (arm i b) (arm i b') (Iio v)

structure ViewMatch (i : ℕ) (v : ℝ) (b b' : Bundle) : Prop
    extends RegularMatch i v b b' where
  port : EqOn (portJ b) (portJ b') (Iio v)
  feed : 0.12 ≤ v → EqOn (lookFeed (feed b)) (lookFeed (feed b')) (Iio v)
  minus : EqOn b.2.1.1 b'.2.1.1 (Iio v)

/-- Child times whose messages are earlier than `t`. -/
def before (i : ℕ) (t : ℝ) : Set ℝ := {u | Age.R.dn i u < t}

/-- Between any two times in a slice, k is held; child inputs are
also held in cavity at the mapped times. -/
structure Level (i : ℕ) (x : Input) (t u : ℝ) : Prop where
  regular : x.1 t = x.1 u
  rate : 1 ≤ t → 1 ≤ u → x.2.1 (Age.R.up i t) = x.2.1 (Age.R.up i u)
  port : 1 ≤ t → 1 ≤ u → x.2.2.1 (Age.R.up i t) = x.2.2.1 (Age.R.up i u)

class Motor where
  run : ℕ → Input → Bundle

namespace Motor

variable [Motor]

open scoped FastCol

-- Norms through big product payload.
set_option synthInstance.maxSize 1000 in
structure Service [Score] (i : ℕ) : Prop where
  geared {x} : x.2.2.2 = 0 → (∀ t, 1 / 2 ≤ a (run i x) t) → Geared i x (run i x)
  rate {x y : Input} {t} : x.2.2.2 = 0 → y.2.2.2 = 0 →
    (0.126 < t → EqOn x.1 y.1 (Iio 0.12)) →
    EqOn x.2.1 y.2.1 (before i t) →
    RateMatch t (run i x) (run i y)
  regular {x y : Input} {t} : x.2.2.2 = 0 → y.2.2.2 = 0 →
    EqOn x.1 y.1 (Iio t) →
    EqOn x.2.1 y.2.1 (before i t) →
    RegularMatch i t (run i x) (run i y)
  through {x y : Input} {t} : x.2.2.2 = 0 → y.2.2.2 = 0 →
    EqOn x.1 y.1 (Iio t) →
    EqOn x.2.1 y.2.1 (before i t) →
    EqOn x.2.2.1 y.2.2.1 (before i t) →
    ViewMatch i t (run i x) (run i y)
  osc : ∀ ε > 0, ∃ cuts : Finset ℝ,
    ∀ x : Input, x.2.2.2 = 0 → ‖x‖ ≤ 1 →
    ∀ t ∈ Age.R.life i, ∀ u ∈ Age.R.life i, (∀ c ∈ cuts, c ≤ t ↔ c ≤ u) →
      Level i x t u → ‖look (run i x) t - look (run i x) u‖ ≤ ε

class Law [Score] [Ops] : Prop where
  good : Ev i, Service i
  rep {x₀ x} : Represents x₀ x → Ops.pose.Ok x → Represents (fun i => run i (x₀ i)) (Ops.pose.out x)

end Motor

/-! ## Pose comparisons -/

abbrev thinness (i : ℕ) := (PhysicalCascade.vpow 1 i)⁻¹
abbrev tariff (i : ℕ) := PhysicalCascade.vpow 0.00001 i

def bystander : TravelAt ℝ :=
  let rest : Sim ℝ := (0, 1, 0)
  ((rest, 0), (rest, 0), rest)

-- Norms through big product payload.
set_option synthInstance.maxSize 1000

/-- Two poses, used to price from nominal and to charge oscillation.
Includes both the payload bound itself and the induced kinematic
bounds; they are useful separately. -/
structure Parallel (i : ℕ) (b b' : Bundle) (t u ε : ℝ) : Prop where
  scale : |m b - m b'| ≤ ε
  rate : |α b t - α b' u| ≤ ε
  regular : ‖regular b t - regular b' u‖ ≤ ε
  port : ‖portJ b t - portJ b' u‖ ≤ ε
  main : PhysicalCascade.Aligned (P b t) (P b' u) ε
  track : PhysicalCascade.Tracking (arm i b t) (arm i b' u) ε
  frame : PhysicalCascade.Tracking (F b t) (F b' u) ε
  speed : ‖(mainRide b t).c' - (mainRide b' u).c'‖ ≤ ε
  pace : |a b t - a b' u| ≤ ε
  travel : ‖lookTravel (travel b) t - lookTravel (travel b') u‖ ≤ ε
  look : ‖look b t - look b' u‖ ≤ ε

/-- Left payload of a comparison to preset, with its size.
The pairs of inequalities specialize the comparison to nominal
positions and the nominal gauge/boost. -/
structure Snug [Score] (i : ℕ) (b : Bundle) : Prop where
  pose (t) : ‖look b t‖ ≤ tariff i
  scale : |m b - 1| ≤ thinness i
  rate (t) : |α b t - 1| ≤ thinness i
  travel {t} : t ∈ Age.R.life i → ‖lookTravel (travel b) t - bystander‖ ≤ thinness i
  frame {t} : t ∈ Age.R.life i → PhysicalCascade.Tracking (F b t) .refl (thinness i)
  main {t} : t ∈ Age.R.life i → PhysicalCascade.Aligned (P b t) .refl (thinness i)
  track {t} : t ∈ cavity i → PhysicalCascade.Tracking (arm i b t)
    (PhysicalCascade.nominal i t) (thinness i)
  speed {t} : t ∈ Age.R.life i → ‖(mainRide b t).c'‖ ≤ thinness i
  pace (t) : |a b t - 1| ≤ thinness i
  regular {t} : t ∈ Age.R.life i → ‖regular b t - rawH i t‖ ≤ thinness i
  port {t} : t ∈ cavity i → ‖portJ b t - rawJ i (Age.R.up i t)‖ ≤ thinness i

variable [Score] {i : ℕ} {b : Bundle}

theorem Snug.usual (h : Snug i b) (t) : ‖Raw.regular b t‖ ≤ tariff i :=
  le_of_max_le_left <| le_of_max_le_left <|
    le_of_max_le_left <| le_of_max_le_left (h.pose t)

theorem Snug.foreign (h : Snug i b) (t) : ‖portJ b t‖ ≤ tariff i :=
  le_of_max_le_left <| le_of_max_le_right <| le_of_max_le_right <|
    le_of_max_le_right <| le_of_max_le_right <| le_of_max_le_left <| le_of_max_le_left (h.pose t)

end StableCascade.FrameRegistration.Raw

/-! ## Tuning the mesh -/

namespace StableCascade.Helm

/-- Tolerance wanted for oscillation within a slice and for the length
of time slices. Helps pay for oscillation of trip emissions. -/
class Pinpoint where
  tol : ℕ → ℝ
  pos i : 0 < tol i

end StableCascade.Helm

namespace StableCascade.FrameRegistration.Raw

open Analysis.AsymptoticField Set Score Calendar
open scoped FastVector

variable [Scale] [Params]

abbrev faded (i : ℕ) := PhysicalCascade.chilly 0.2 i
abbrev bar [Helm.Pinpoint] (i : ℕ) := min (faded i) (Helm.Pinpoint.tol i)

/-- Tuning: reference oscillation. -/
structure Tuned [Score] [Calendar] (i : ℕ) : Prop where
  osc {a j t u} : a ≤ PhysicalCascade.maxAge → t ∈ slice i a j → u ∈ slice i a j →
    ‖rawH i t - rawH i u‖ ≤ faded i ∧
    ‖rawH' i t - rawH' i u‖ ≤ faded i ∧
    ‖rawJ i t - rawJ i u‖ ≤ faded i

end StableCascade.FrameRegistration.Raw

namespace StableCascade.FrameRegistration.Windows

open Analysis.AsymptoticField Set Filter Calendar Raw

variable [Scale] [Params] [Score] [Helm.Pinpoint] [Motor]

structure Calm [Calendar] (i : ℕ) : Prop where
  tuned : Tuned i
  short (a j) : delta i a j ≤ bar i
  osc {x : Raw.Input} {a j t u} :
    x.2.2.2 = 0 → ‖x‖ ≤ 1 → Snug i (Motor.run i x) → a ≤ PhysicalCascade.maxAge →
    t ∈ slice i a j → u ∈ slice i a j → Level i x t u →
    Parallel i (Motor.run i x) (Motor.run i x) t u (bar i)

class Ready [Calendar] : Prop where
  fee : Ev i, Calm i

class Request : Prop where
  fine : ∀ᶠ c in Calendar.fine, @Ready _ _ _ _ _ c

end StableCascade.FrameRegistration.Windows

/-! ## The pose line -/

namespace StableCascade.Mesh.PoseLine

open Analysis.AsymptoticField Calendar Set FrameRegistration.Raw

variable [Scale] [Params] [Width] [SlotSession] [Intake]

/-- Absolute incoming messages, child j and d in child time. -/
def input {i} (s : Session i) : Input := (Intake.k s, Intake.d s, Intake.j s, 0)

variable [Calendar] [Helm.Pinpoint] [FrameRegistration.Score] [PoseLine]

/-- Expose the wiring and small inputs for secant estimates on the raw circuit. -/
class Installed [Motor] : Prop where
  run {i} (s : SlotSession.Session i) : bundle s = Motor.run i (input s)
  size : Ev i, ∀ s : SlotSession.Session i, ‖input s‖ ≤ (PhysicalCascade.high 935 i)⁻¹

structure Given (i : ℕ) : Prop where
  geared (s : Session i) : Geared i (input s) (bundle s)
  snug (s : Session i) : Snug i (bundle s)
  tuned : Tuned i
  elapsed {a j t u} : t ∈ slice i a j → u ∈ slice i a j → |t - u| ≤ Helm.Pinpoint.tol i
  osc (s : Session i) {a j t u} : a ≤ PhysicalCascade.maxAge → t ∈ slice i a j → u ∈ slice i a j →
    Parallel i (bundle s) (bundle s) t u (bar i)
  past {s s' : Session i} {a j} : Past s s' a j →
    ViewMatch i (time i a j) (bundle s) (bundle s')
  hasRate {s s' : Session i} {a j} : HasRate s s' a j →
    RateMatch (time i a (j + 1)) (bundle s) (bundle s')
  hasReg {s s' : Session i} {a j} : HasReg s s' a j →
    RegularMatch i (time i a (j + 1)) (bundle s) (bundle s')
  now {s s' : Session i} {a j} : Now s s' a j →
    ViewMatch i (time i a (j + 1)) (bundle s) (bundle s')

/-- Combined posing guarantee. -/
class Charged : Prop where
  good : Ev i, Given i

end StableCascade.Mesh.PoseLine

end

end OAI.MathematicalPhysics.NavierStokes
