module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WP

/-!
# Incoming pulses

This is common language on the initial slice, between the construction
of pulses with constraints (`Foundation`) and their propagation against
an existing sufficiently regular sweep (`Concert`). See ADp.

We use the `State` variables of the PEC reduction in the ball. Pulses are
specified by a pair of amplitude sequences used with `Paint`. We start
with the leading amplitudes independent after projection to the mode of
interest: a nondegeneracy criterion is given in `Launch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix PayGrade

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open Sweep CEFE
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- Regularity used to play packets through order `m`. -/
def volume (m : ℕ) : ℕ := 4*m + 100

attribute [fees] volume

def drum : Drum :=
  .ball radius (by norm_num [radius])

abbrev Part := Fin 2

abbrev Script := ℕ → V 3 → State

/-- Raw symbol (α=1). -/
def raySymbol (m : Mat 4 4) (ξ : V 4) (c : State) : State :=
  principal m (fun i => ξ i • c)

/-- Incoming vibrations with coframe and frequency at a point. -/
structure Launch (n : ℕ) (x : V 3) (m : Mat 4 4) (ξ : V 4)
    (a : Part → Script) : Prop where
  cd : ∀ i j, ContDiff ℝ n (a i j)
  /-- No nonzero combination of the leading amplitudes has zero projection.
      We write this without explicit projectors, using that
      the image of the evolution symbol is exactly the space of states with
      zero projection onto the ξ mode. -/
  independent : ∀ (c : Part → ℝ) (u : State),
    raySymbol m (Pi.single 0 1) (∑ i, c i • a i 0 x) = raySymbol m ξ u →
    ∀ i, c i = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
