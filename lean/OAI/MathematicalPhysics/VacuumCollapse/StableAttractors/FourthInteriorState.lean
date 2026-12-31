module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBase

/-!
# States for interior inversion

Our nominal operator works with exponential weights (for prescribed
nonnegative growth rates), on the entire time axis. We build the scale
change coefficient into the state rather than defining it directly from
the displacement inside the operator. This simplifies the accounting in
both ordinary and triangular solves.

`SView` is a product of views.
For operations on its bounds see Interior.StateAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Ep

variable [Epoch]

/-- Displacement, frame values, scale bump coefficients.
For a source: acceleration, frame jumps, scale reading errors.
The last two variables are left alone for the rough inversions. -/
abbrev State (ι : Type) := (X 4 → ι → ℝ) × (ℤ → FVec) × (ℤ → ℝ)

/-- Nominal state. -/
abbrev XState := State ER.IdS

variable {ι : Type}

abbrev State.h (s : State ι) := s.1
abbrev State.F (s : State ι) := s.2.1
abbrev State.M (s : State ι) := s.2.2

/-- Embed pure field as state. -/
def State.field (f : X 4 → ι → ℝ) : State ι := (f, 0, 0)

/-- Domains and reference sizes. -/
structure SView where
  bulk : View K (X 4)
  frame : View K ℤ
  scale : View K ℤ

/-- Lift a spacetime test domain to states (both discrete variables tested
with unit reference size, at all epochs). -/
def stateV (d : View K (X 4)) : SView := ⟨d, View.all .., View.all ..⟩

/-- Negligible at values. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Tiny {K : Scale} {E F : Type} [Norm F]
    (d : View K E) (f : ℋ (E → F)) : Prop :=
  ∀ c, d.Bd c f

namespace SView

variable (d : SView)

/-- Use exponential weights. We always use the epoch mark to weight the
discrete variables (even when time-stamped differently for causality). -/
def growth (γ : ℋ ℝ) : SView where
  bulk := d.bulk.growth γ
  frame := d.frame.weigh (fun i => Real.exp (γ * mark i))
  scale := d.scale.weigh (fun i => Real.exp (γ * mark i))

/-- Restriction/weakening: testing on e suffices for d. -/
structure Sub (e : SView) : Prop where
  bulk : d.bulk.Sub e.bulk
  frame : d.frame.Sub e.frame
  scale : d.scale.Sub e.scale

variable [Fintype ι]

/-- Value growth bound on all three components. -/
structure Bd (c : ℝ) (s : ℋ (State ι)) : Prop where
  h : d.bulk.Bd c s.h
  F : d.frame.Bd c s.F
  M : d.scale.Bd c s.M

/-- Band bound on field (order n, cap x, growth c), and value bound
with same growth on discrete streams. -/
structure Band (n : ℕ) (x c : ℝ) (s : ℋ (State ι)) : Prop where
  h : d.bulk.Band n x c s.h
  F : d.frame.Bd c s.F
  M : d.scale.Bd c s.M

/-- Band bound at the cap x with unspecified growth. -/
def Cap (x : ℝ) (s : ℋ (State ι)) : Prop :=
  ∃ c, d.Band 0 x c s

/-- Zero in powers (including through all fixed derivatives on the field). -/
structure Null (s : ℋ (State ι)) : Prop where
  h : d.bulk.Null s.h
  F : d.frame.Tiny s.F
  M : d.scale.Tiny s.M

end SView

/-- For unweighted histories, the combined spacetime + discrete comparison:
values agree to all powers after shifting by a specified number of epochs,
optionally only testing in the macroscopic past. See Fifth.RefTime. -/
structure RefTime.SyncState (τ : RefTime) (d : View K (X 4)) [Fintype ι]
    (s r : ℋ (State ι)) : Prop where
  h : τ.Agrees d s.h r.h
  F : τ.Sync s.F r.F
  M : τ.Sync s.M r.M

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
