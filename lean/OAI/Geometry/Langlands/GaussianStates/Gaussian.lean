module

public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian states

A convex set in a BT geometry on which displacements have centered Gaussian law.
Typically the image of the state space.
-/

@[expose] public section

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands
open ProbabilityTheory

/-- A convex Gaussian set in a BT lattice of unit mass.
Assumes the d₂ metric in applications. -/
structure GaussianStates {X : Type*} [Lattice X] [Ranked X] [BT X] [Dist X]
    (S : Set X) : Prop where
  mass : BT.mass X = 1
  convex : GeoConvex S
  gaussian {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal

end OAI.Geometry.Langlands
