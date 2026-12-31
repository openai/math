module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationAtelier

/-!
# Arena

A stage for the genericity arguments (Xp, Cd–Cf): an atelier with fixed
gallery. This is the *post*-stabilization chart. We will use it with a
box radius large enough for all the beams in the gallery and for a small
neighborhood still.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stab Cal

structure Arena where
  env : Env
  n : ℕ
  B : Finset Meter
  s : Console env.θ
  a : Atelier env.θ n B
  R : ℝ
  U : Set (View B)
  V : Set (View B)
  gallery : Set (SmoothBranching.V 4 × SmoothBranching.V 3)

abbrev Arena.θ (u : Arena) := u.env.θ

def Arena.Has (u : Arena) (p : Page) := (p, 0) ∈ u.U

def Arena.star (u : Arena) (p : Page) := u.a.play (p, 0)

class Stadium where
  Good : Arena → Prop

abbrev Arena.Good [Stadium] (u : Arena) := Stadium.Good u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
