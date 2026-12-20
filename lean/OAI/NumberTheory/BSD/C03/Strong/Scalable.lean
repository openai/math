module

public import OAI.NumberTheory.BSD.C03.Tensor

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

variable (A : AC) [A.Tensor]

/-- A choice of rank scaler and its inverse. We include that the
self-braid is trivial on both components. -/
structure Scaler (r : ℝ) where
  U : A.Bundle
  V : A.Bundle
  rank_U : U.rank = r
  rank_V : V.rank = r⁻¹
  neutral_U : U.Neutral
  neutral_V : V.Neutral
  braid_U : U.obj.braid U.obj = .refl _
  braid_V : V.obj.braid V.obj = .refl _
  iso : U ⊗ᵦ V ≅ᵦ A.unit

class Scalable : Prop where
  has (r : ℝ) (h : 0 < r) : Nonempty (A.Scaler r)

def scaler [A.Scalable] (r : ℝ) (h : 0 < r) : A.Scaler r :=
  Classical.choice (Scalable.has _ h)

end OAI.NumberTheory.BSD.AC
