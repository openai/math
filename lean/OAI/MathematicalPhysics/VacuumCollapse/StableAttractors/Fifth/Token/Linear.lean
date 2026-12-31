module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TokenMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.CircuitActive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Target
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Correction

-- internal

/-!
# Token programming: definitions

After tuning:

* Specify a scalar target profile. Frequency cap ≤0.2m (in width units). We calibrate
  for nominal delivery on a subpower radius about the center.
* `Token.linear` is the linear token. Leading positive TT component
  exact in powers (on the radius), at LF zero.
* `Token.gain` is the nonlinear version, using the linear token
  input to the gain line, and taking full steps.
* `Token.program` produces a witness to implement this to high
  precision with actual runs. Uses B-periodic target data.

Here the epoch convention is by **delivery**.
The regularity class `Target` and its basic calculus are re-exported here.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open Ep (K)

/-- Effective radius for targets, subpower. -/
def radius [Epoch] [Cur] (t : Token) : ℝ := /-impl-/
  t.rad

/-- Slow mask supported within the radius. -/
def unit [Epoch] [Cur] (t : Token) : X 3 → ℂ := /-impl-/
  hood t.rad

/-- Calibrate target by a profile prescription for the DAC. -/
def encode [Epoch] [Cur] (t : Token) : (X 3 → ℂ) → (X 3 → ℂ) := /-impl-/
  fun F => t.load (t.prepared F)

@[expose] section

variable [Epoch]

/-- Support within radius: then the nominal leading component is exact
everywhere, in powers. -/
def Local (t : ℋ Token) (F : ℋ (X 3 → ℂ)) : Prop :=
  ∀ x : ℋ (X 3), Ev (t.radius < ‖x‖) → K.Negl (F x)

variable [Cur]
variable (t : Token)

/-- Drive profile at the start of the gain line, DAC output price.
The epoch argument is still the **final output** epoch. -/
def drive (f : LF) (i : ℤ) (F : X 3 → ℂ) : Profile :=
  Dac.token t.dacRegion t.leafId f (i - ticks) (t.encode F)

/-- Linear token delivered. -/
def linear (f : LF) (i : ℤ) (F : X 3 → ℂ) : Profile :=
  t.line.transfer f (i - ticks) (t.drive f i F)

/-- Nonlinear delivery. -/
def gain (f : LF) (i : ℤ) (F : X 3 → ℂ) : HTrace :=
  t.line.send f (i - ticks) (fundamental (t.drive f i F))

/-- Oscillator prescription using a family of targets,
indexed by final output epoch, modulo the batch. -/
def program (F : ℤ → X 3 → ℂ) : Witness :=
  Witness.union t.dac
    (Dac.program t.dacRegion t.leafId (fun j => t.encode (F ((j + ticks) % Ep.B))))
    t.line.program

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
