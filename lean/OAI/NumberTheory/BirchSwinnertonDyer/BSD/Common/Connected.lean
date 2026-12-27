module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.ConnectedImpl

/-!
# Connectedness of complex analytification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common

open scoped Analytic

variable {R : Type} [CommRing R]

namespace Sch

theorem connected_complex (X : Sch ℂ)
    [LocallyOfFiniteType X.scheme.hom] [ConnectedSpace X.scheme.left] :
    ConnectedSpace (X.pt (.id ℂ)) := by
  exact Impl.connected_complex X

theorem connected_pt (X : Sch R) (f : R →+* ℂ)
    [LocallyOfFiniteType X.scheme.hom] [GeometricallyConnected X.scheme.hom] :
    ConnectedSpace (X.pt f) := by
  have : ConnectedSpace (X.bc f).scheme.left :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (X.isPullback_bc f)
  have : LocallyOfFiniteType (X.bc f).scheme.hom :=
    MorphismProperty.of_isPullback (X.isPullback_bc f) inferInstance
  exact connected_complex (X.bc f)

end Sch

theorem GS.connected_pt (G : GS R) (f : R →+* ℂ)
    [G.LocallyFiniteType] [G.GeomConnected] :
    ConnectedSpace (G.pt f) :=
  have : LocallyOfFiniteType G.space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType G.scheme.hom)
  have : GeometricallyConnected G.space.scheme.hom :=
    inferInstanceAs (GeometricallyConnected G.scheme.hom)
  G.space.connected_pt f

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
