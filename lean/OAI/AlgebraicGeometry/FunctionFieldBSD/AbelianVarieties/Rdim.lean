module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! # Smooth relative dimension over field -/

public section
open _root_.AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.AGp

lemma Good.rdim_eq {k : Type} [Field k] {A : AGp (Sp k)}
    (h : A.Good) (x : A.alg.X) : A.alg.π.rdim x = A.dim := by
  have := h.geo
  have := h.smooth
  have := GeometricallyConnected.connectedSpace_of_subsingleton A.alg.π
  exact_mod_cast (A.alg.π.rdim_eq_dim x).trans h.topologicalKrullDim

end OAI.NumberTheory.Transcendence.AGp
