module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.SlotSessions
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Transit
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp

/-!
# Raw wires within the meshed slot

All through one session. Goals of this factoring:

* localized causality and pricing through the session;
* raw solvers can have any other data or claims besides these;
* give names to the payloads corresponding to the *actual messages*
  (cf. IV GM), as opposed to e.g. pilot carriers in the calibration
  game.

Notation: classes for bundles of wires; we generally don't export
their fields, so the location is clear (e.g. `Arrival.cargo` is
after arrival trip).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Mesh

open Analysis.AsymptoticField CapsuleExposure Calendar Set
open ResponseSwitch (Phase)
open scoped FastCol

variable [Scale] [p : Params] [Width]

abbrev RawFax (i : ℕ) := SmTime 1000200 (AmbientField.P i)
abbrev RawWater (c : Phase) (i : ℕ) := (CascadeTransport.Cell c i → Breeze 1000000) × RawFax i
abbrev RawBell (i : ℕ) := SmTime 1000000 (AmbientField.P i)
abbrev RawFog (i : ℕ) := RawBell i × ℝ
abbrev RawSky (i : ℕ) := RawBell i × ℝ × ℝ

example (c) : RawWater c = (CascadeTransport.Water c).raw := rfl
example : RawFax = Fax.raw := rfl
example : RawFog = Fog.raw := rfl
example : RawSky = Sky.raw := rfl

abbrev WaterValue (c : Phase) (i : ℕ) :=
  (CascadeTransport.Cell c i → Sm 1000000) × Sol 1000200 (AmbientField.P i)

def waterAt {c i} (x : RawWater c i) (t : ℝ) : WaterValue c i :=
  (fun k => x.1 k t, x.2 t)

abbrev WallValue (i : ℕ) :=
  SolG (AmbientField.radiusLow i) (AmbientField.P i) ×
    SolG (AmbientField.radiusHigh i) (AmbientField.P i)

def wallAt {i} (x : AmbientField.Raw.Wall i) (t : ℝ) : WallValue i :=
  (x.1 t, x.2 t)

variable [SlotSession]

/-- Port inputs (absolute) and water walls (held). See also Command. -/
class Intake where
  k : ∀ {i}, Session i → FrameRegistration.Raw.Jet
  j : ∀ {i}, Session i → FrameRegistration.Raw.Jet
  d : ∀ {i}, Session i → FrameRegistration.Raw.Rate
  w : ∀ {i}, Session i → FrameRegistration.Raw.Rate
  packet : ∀ {i}, Session i → (CascadeTransport.SideQ .issue).raw i
  water0 : ∀ {i}, Session i → RawWater .late i
  water1 : ∀ {i}, Session i → RawWater .late i
  waterM : ∀ {i}, Session i → RawWater .early i
  water2 : ∀ {i}, Session i → RawWater .late i
  wall : ∀ {i}, Session i → AmbientField.Raw.Wall i

class PoseLine where
  bundle : ∀ {i}, Session i → FrameRegistration.Raw.Bundle

/-- Atmosphere payloads. Fog and sky (input for main writing)
include the hardware velocity input; late environment doesn't
(the late solver accounts for it separately). -/
class ClimateLine where
  fog : ∀ {i}, Session i → RawFog i
  sky : ∀ {i}, Session i → RawSky i
  env : ∀ {i}, Session i → AmbientField.Raw.WEnv i

/-- From the arriving trip. -/
class Arrival where
  cargo : ∀ {i}, Session i → (CascadeTransport.SideQ .accept).raw i
  water0 : ∀ {i}, Session i → RawWater .late i
  proxy : ∀ {i}, Session i → RawFax i

/-- From the minus chamber. -/
class Departure where
  side : ∀ {i}, Session i → (CascadeTransport.SideQ .send).raw i
  direct : ∀ {i}, Session i → (CascadeTransport.Direct .send).raw i
  proxy : ∀ {i}, Session i → RawFax i

/-- From the concurrent trips. -/
class Midpoint where
  pass : ∀ {i}, Session i → (CascadeTransport.SideQ .pass).raw i
  cargo : ∀ {i}, Session i → (CascadeTransport.Direct .pass).raw i
  water1 : ∀ {i}, Session i → RawWater .late i
  waterM : ∀ {i}, Session i → RawWater .early i
  proxy : ∀ {i}, Session i → RawFax i

/-- From the main chamber. -/
class Lighthouse where
  proxy : ∀ {i}, Session i → RawFax i

/-- From the issuing trip. -/
class Post where
  packet : ∀ {i}, Session i → (CascadeTransport.SideQ .issue).raw i
  water2 : ∀ {i}, Session i → RawWater .late i
  wall : ∀ {i}, Session i → AmbientField.Raw.Wall i
  proxy : ∀ {i}, Session i → RawFax i

/-! ## Billing the raw wires

Unlike calibration claims this is about the order in which the actual
player can read values, right through the year knot actions and across
repeated times.
-/

variable [Calendar]

section
variable {X : Type*}

/-- A message input history. For jd(w) this is in child time. -/
structure EdgeHeld [Zero X] (i : ℕ) (f : ℝ → X) : Prop where
  support : ∀ t ∉ Ico 0 (Age.R.start i (Budget.width + 1)), f t = 0
  held : ∀ a ≤ Budget.width, ∀ j, ∀ t ∈ slice i a j, f t = f (time i a j)

/-- Incoming water wall, through year zero. -/
structure Stored [Zero X] (i : ℕ) (f : Session i → ℝ → X) : Prop where
  support (s) : ∀ t ∉ Ico 0 1, f s t = 0
  held (s) : ∀ j, ∀ t ∈ slice i 0 j, f s t = f s (time i 0 j)
  earlier {s s' a j} : Past s s' a j → ∀ t < time i a j, f s t = f s' t

/-- Wall output, available at slice samples without knowledge of
the current wall input (even if the solver was phrased with a whole
incoming trajectory). Oscillation charge covers feedback by left
samples. -/
structure Fresh [SeminormedAddCommGroup X] (i : ℕ) (f : Session i → ℝ → X) : Prop where
  support (s) : ∀ t ∉ Ico 0 1, f s t = 0
  quiet (s) : ∀ j, ∀ t ∈ slice i 0 j, ‖f s t - f s (time i 0 j)‖ ≤ PhysicalCascade.chilly 0.1 i
  sample {s s' j} : Now s s' 0 j → Positive i j → f s (time i 0 j) = f s' (time i 0 j)

/-- Packet delivery at a time (e.g. 0.055 includes before the action). -/
def Delivered (i : ℕ) (t : ℝ) (f : Session i → X) : Prop :=
  ∀ {s s' a j}, Past s s' a j → t ≤ time i a j → f s = f s'

end

omit [Width] in
theorem Fresh.prod {i} {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {f : Session i → ℝ → X} {g : Session i → ℝ → Y} (h : Fresh i f) (k : Fresh i g) :
    Fresh i (fun s t => (f s t, g s t)) where
  support _ _ ht := Prod.ext (h.support _ _ ht) (k.support _ _ ht)
  quiet _ _ _ ht := max_le (h.quiet _ _ _ ht) (k.quiet _ _ _ ht)
  sample hn hj := Prod.ext (h.sample hn hj) (k.sample hn hj)

namespace Intake
variable [Intake]

/-- Left samples and cutoff disclosures. Message histories to the
parent are on the child clock; cutoffs are on parent's clock. So at a
cutoff child times earlier under `Age.R.dn` have been seen. -/
class Charged : Prop where
  heldK {i} (s : Session i) : EdgeHeld i (k s)
  heldJ {i} (s : Session i) : EdgeHeld i (j s)
  heldD {i} (s : Session i) : EdgeHeld i (d s)
  heldW {i} (s : Session i) : EdgeHeld i (w s)

  packet {i} {s s' : Session i} {a l} : Past s s' a l → packet s = packet s'
  regular {i} {s s' : Session i} {a l} : Past s s' a l →
    ∀ t < time i a l, k s t = k s' t
  child {i} {s s' : Session i} {a l} : Past s s' a l → ∀ t,
    Age.R.dn i t < time i a l →
      j s t = j s' t ∧ d s t = d s' t ∧ w s t = w s' t

  rate {i} {s s' : Session i} {a l} : HasRate s s' a l → ∀ t,
    Age.R.dn i t < time i a (l + 1) → d s t = d s' t ∧ w s t = w s' t
  reg {i} {s s' : Session i} {a l} : HasReg s s' a l →
    ∀ t < time i a (l + 1), k s t = k s' t
  now {i} {s s' : Session i} {a l} : Now s s' a l → ∀ t,
    Age.R.dn i t < time i a (l + 1) → j s t = j s' t

  water0 (i) : Stored i (fun s => waterAt (water0 s))
  water1 (i) : Stored i (fun s => waterAt (water1 s))
  waterM (i) : Stored i (fun s => waterAt (waterM s))
  water2 (i) : Stored i (fun s => waterAt (water2 s))
  wall (i) : Stored i (fun s => wallAt (wall s))

end Intake

/-!
Delivery at each stage.

Proxy prefix asked for the main chamber: it feeds the issuing trip.
Other prefix agreements (e.g., equality of source at cutoffs) will
also be used for playback and the display, but aren't needed to
solve for the walls.
-/

namespace Arrival
variable [Arrival]

structure Given (i : ℕ) : Prop where
  cargo : Delivered i 0.02 cargo
  water0 : Fresh i (fun s => waterAt (water0 s))

class Charged : Prop where
  good : Ev i, Given i

end Arrival

namespace Departure
variable [Departure]

structure Given (i : ℕ) : Prop where
  side : Delivered i 0.055 side
  direct : Delivered i 0.055 direct

class Charged : Prop where
  good : Ev i, Given i

end Departure

namespace Midpoint
variable [Midpoint]

structure Given (i : ℕ) : Prop where
  pass : Delivered i 0.13 pass
  cargo : Delivered i 0.13 cargo
  water1 : Fresh i (fun s => waterAt (water1 s))
  waterM : Fresh i (fun s => waterAt (waterM s))

class Charged : Prop where
  good : Ev i, Given i

end Midpoint

namespace Lighthouse
variable [Lighthouse]

structure Given (i : ℕ) : Prop where
  proxy {s s' : Session i} {a j} : Past s s' a j → ∀ t ∈ Ico 0.13 1,
    t < time i a j → proxy s t = proxy s' t

class Charged : Prop where
  good : Ev i, Given i

end Lighthouse

namespace Post
variable [Post]

structure Given (i : ℕ) : Prop where
  packet : Delivered i 1 packet
  water2 : Fresh i (fun s => waterAt (water2 s))
  wall : Fresh i (fun s => wallAt (wall s))

class Charged : Prop where
  good : Ev i, Given i

end Post

/-! ## After wall feedback -/

section

variable [Intake] [Arrival] [Midpoint] [Post] [Swept]

structure Fed {X : Type*} [SeminormedAddCommGroup X] (i : ℕ)
    (recv emit : ℝ → X) : Prop where
  read (j) : ∀ t ∈ slice i 0 j, recv t = emit (time i 0 j)
  close (t) : ‖emit t - recv t‖ ≤ PhysicalCascade.chilly 0.1 i

structure Feedback {i} (s : Session i) : Prop where
  water0 : Fed i (waterAt (Intake.water0 s)) (waterAt (Arrival.water0 s))
  water1 : Fed i (waterAt (Intake.water1 s)) (waterAt (Midpoint.water1 s))
  waterM : Fed i (waterAt (Intake.waterM s)) (waterAt (Midpoint.waterM s))
  water2 : Fed i (waterAt (Intake.water2 s)) (waterAt (Post.water2 s))
  wall : Fed i (wallAt (Intake.wall s)) (wallAt (Post.wall s))

class Closed : Prop where
  good : Ev i, ∀ s : Session i, Trial s → Feedback s

end

/-!
## Absolute messages for trials

Point messages in both directions. Knot timing (before use of control) as
needed for GP. We state and bill these without using a whole-board condition
or any recovery hypothesis across slots.
-/

open PhysicalCascade

/-- Messages sent at positive slices.

**Always indexed by child's age** (then knot number), even for k.
Each is just one value for use at the knot; consumers may hold
this value. -/
class Telegraph where
  k : ∀ {i}, Session i → ℕ → ℕ → FrameRegistration.HighJet
  j : ∀ {i}, Session i → ℕ → ℕ → FrameRegistration.HighJet
  d : ∀ {i}, Session i → ℕ → ℕ → ℝ
  w : ∀ {i}, Session i → ℕ → ℕ → ℝ

variable [Swept] [Telegraph]
variable {i : ℕ}

namespace Telegraph

structure Given (a l : ℕ) (s s' : Session i) : Prop where
  rate : HasRate s s' a l → d s a l = d s' a l ∧ w s a l = w s' a l
  regular : HasReg s s' (a + 1) l → k s a l = k s' a l
  singular : Now s s' a l → j s a l = j s' a l

class Charged : Prop where
  good : Ev i, ∀ a < maxAge, ∀ l, Positive i l → ∀ s s' : Session i, Trial s → Trial s' →
    Given a l s s'

end Telegraph

variable [Intake] [Post]

/-- At this knot, parent at age `a + 1`, child at age `a`. -/
def Linked (s s' : Session i) (a l : ℕ) : Prop :=
  Positive i l →
    Intake.k s' (time i a l) = Telegraph.k s a l ∧
    Intake.j s (time i a l) = Telegraph.j s' a l ∧
    Intake.d s (time i a l) = Telegraph.d s' a l ∧
    Intake.w s (time i a l) = Telegraph.w s' a l

/-- Packet match at issue and startup. -/
def Posted (s s' : Session i) : Prop :=
  Intake.packet s' = Post.packet s

/-- In a preload test: at birth receive from blank play; at a later
year, through earlier years agree with blank play on inputs. -/
def Morning (s : Session i) (a : ℕ) : Prop :=
  if a = 0 then Posted (padRun i) s else Past s (padRun i) a 0

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
