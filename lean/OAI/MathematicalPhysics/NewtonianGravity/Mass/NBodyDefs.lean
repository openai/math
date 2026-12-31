module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs

/-!
# Symplectic form on N-body phase space
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Symp

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Symplectic form for Newtonian gravity, laboratory frame (positions, velocities). -/
def symp (m : Mass ι) (d : ℕ) : Bil (Phase ι d) := ofPairing m.pairing

theorem symp_apply (m : Mass ι) (x y : Phase ι d) :
    m.symp d x y = m.pairing x.1 y.2 - m.pairing y.1 x.2 :=
  ofPairing_apply ..

end OAI.MathematicalPhysics.NewtonianGravity.Mass
