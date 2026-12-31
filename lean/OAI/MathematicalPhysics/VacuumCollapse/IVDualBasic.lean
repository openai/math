module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Formal transpose of reduced wave blocks

For IV.Ha6 and Mc: real coefficients, plain coordinate pairing of a
residual (not normalized back to stress) against a test. In particular
there is no scale exponent in the transpose. Later we convert such a
dual solution to a physical metric variation, which *does* shift weights.

These definitions concern transposition itself, not time reversal.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Stabilization.Branching

open Set Stabilization.Branching.Ha SmoothBranching.WJ MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type}

namespace Stabilization
open SmoothBranching

/-- Closed slab used for spacetime pairing. Spatial cube corresponds to
the torus: side one. -/
def brick (a b : ℝ) : Set (V 4) :=
  {x | x 0 ∈ Icc a b ∧ sp x ∈ cube}

/-- Spacetime pairing on a slab. -/
def brickPair [Fintype I] (a b : ℝ) (u v : Ground (I → ℝ)) : ℝ :=
  ∫ x in brick a b, u.uncurry x ⬝ᵥ v.uncurry x

end Stabilization

namespace SmoothBranching.WJ.LC

variable (l : Ground (LC I ℝ))

/-- Apply the linear local wave residual. -/
def run [Fintype I] (u : Ground (I → ℝ)) : Ground (I → ℝ) :=
  fun t x => (l t x).resid (u.j2 t x)

/-- Divergence of principal matrix, in curried notation. -/
def divAg : Ground (V 4) := fun t x j =>
  ∑ i, pd i (fun z => (l.uncurry z).a) (tx t x) i j

variable [DecidableEq I]

/-- First-order matrices after putting second-order terms into
divergence form; same sign convention as `LC`. -/
def remainder : Ground (Fin 4 → Matrix I I ℝ) := fun t x i =>
  (l t x).b i - divAg l t x i • 1

variable [Fintype I]

/-- Local literal transpose coefficients for symmetric principal matrix. -/
def formal : Ground (LC I ℝ) := fun t x =>
  ((l t x).a, fun i => (divAg l t x i • 1 - remainder l t x i)ᵀ,
    ((l t x).c - ∑ i, pd i (remainder l).uncurry (tx t x) i)ᵀ)

end SmoothBranching.WJ.LC

namespace SmoothBranching.Ha.Delay
open Stabilization.Branching.Ha.Delay

open Stabilization

variable [Fintype I] (d : Delay I)

/-- Sensor as a zeroth-order test after integration by parts. -/
def demodSensor (j : ℕ) : Ground (I → ℝ) := fun t x =>
  (d.sensor j t x).1 - ∑ i, (pd i (d.sensor j).uncurry (tx t x)).2 i

/-- Sending functional in the reverse direction, in the original clock. -/
def sendReading (v : Ground (I → ℝ)) : Slots ℝ :=
  fun n j => brickPair (n * d.span) ((n + 1) * d.span) (d.sender j) v

/-- Delay transpose action on tests. -/
def formal (v : Ground (I → ℝ)) : Ground (I → ℝ) :=
  push d.span d.count d.demodSensor (d.sendReading v)

end SmoothBranching.Ha.Delay

end
end

end OAI.MathematicalPhysics.VacuumCollapse
