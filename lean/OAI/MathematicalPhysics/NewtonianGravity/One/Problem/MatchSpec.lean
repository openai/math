module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Atlas
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Install
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Range

/-!
# Matching theorem interface (Paper I)

For the scheduled construction, after scalar design and installations,
we may choose valid atlases (thus models and local assignments with
matching guarantees). Any desired remoteness rule for the terminals.
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Three (Knobs hierarchy)

namespace Problem
open Match

variable (P : Problem)

def matchRig (k : Knobs) (far : ℝ → ℝ) : Rig P.D P.r where
  k := k
  t := P.theme k
  m := P.m
  col := P.col k
  profile := P.profile k
  station j := (P.install k j).toTerminal
  triple j := (P.t.dock j).body
  wall := Train.split
  rule := far
  hint y flip w i := NC.code (flip, P.hint k y flip w i)

irreducible_def atlasFor (k : Knobs) (far : ℝ → ℝ) : Atlas P.D P.r :=
  select fun A => A.Valid (P.matchRig k far)

def Matched : Prop :=
  ∀ᶠ k in hierarchy, ∀ far, (P.atlasFor k far).Valid (P.matchRig k far)

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.One
