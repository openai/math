module

public import OAI.NumberTheory.Langlands.AG.WeakCut
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k}

/-- Equivariant semi-ampleness test used on pieces. -/
def Radiant (G : GD X) (L : EPicR G) : Prop :=
  ∀ x : X.Pt, ∃ U, EPicR.Shade L U ∧ x ∈ U

/-- In addition to the semi-ampleness test, separate geometric orbits
from constant ones by sections. This is for rational classes
(use a rational representative along the positive ray). -/
structure Stellar (G : GD X) (L : EPicR G) : Prop where
  radiant : G.Radiant L
  separates (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    (x : X (CommAlgCat.of k K)) (y : X (baseAlg k)) :
    (¬ ∃ a, G.Edge a x (X.map (fromBase _) y)) →
    ∃ U, EPicR.Shade L U ∧ point x ⊥ ∈ U ∧ point y ⊥ ∉ U

end OAI.NumberTheory.Langlands.AG.GD
