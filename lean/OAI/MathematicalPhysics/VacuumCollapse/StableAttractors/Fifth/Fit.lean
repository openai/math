module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitState

/-!
# Split profile balls

Working *after tuning*. Combines frequency caps and other safety conditions with
the split-coordinate cost tests. Used to solve for oscillator cuts, transmit
profiles, etc.

`Fit s δ d c`: socket, shift (typically 0 or .95), cap (width-label exponent),
cost (lower bound). `FitTrace`, `FitTape` include reality in powers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped Est

open Ep (K)

variable [Epoch]

/-- The `-1` in the unsplit rapid bound allows for lift losses. -/
@[estimate f]
structure Fit (s : ℋ Socket) (δ d c : ℝ) (f : ℋ Profile) : Prop
    extends Split s δ c f where
  rapid : K.Rapid d (c - 1) f

@[estimate f]
structure FitTrace (s : ℋ Socket) (δ d c : ℝ) (f : ℋ HTrace) : Prop
    extends SplitTrace s δ c f where
  safe : Ep.Safe d (c - 1) f
  real : K.TrReal f

@[estimate f]
def FitTape (s : ℋ Socket) (δ d c : ℝ) (f : ℋ Tape) : Prop :=
  ∀ i : ℋ ℤ, FitTrace s δ d c (f i)

/-- Lift a positive helicity scalar into the given socket. -/
def Socket.liftPos [Cur] (s : Socket) (f : X 3 → ℂ) : Profile :=
  s.mount (fun y h => if h = .pos then f y else 0)

/-- Real fundamental trace from its positive-frequency profile. -/
def fundamental (f : Profile) : HTrace :=
  pulse 1 f + (pulse 1 f).flip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
