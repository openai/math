module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.SpecialImpl

/-! ### Good reduction from a good cubic equation -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic

open AlgebraicGeometry CategoryTheory WeierstrassCurve

set_option backward.isDefEq.respectTransparency false

public theorem good_of_cubic {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (V : WeierstrassCurve (LocalInt F)) [V.IsElliptic]
    (A : AV F) (e : grp (V.map (algebraMap _ F)) ≅ A.toGS) :
    A.Good := by
  let M : GroupModel (LocalInt F) A.toGS := ⟨grp V, e.hom⟩
  obtain ⟨s,g⟩ := space_good V
  have : M.scheme.IsSmooth := ⟨(space V).model, SmoothOfRelativeDimension.smooth 1 _⟩
  have : M.scheme.GeomConnected := ⟨(space V).model,
    GS.geomConn_of_geomInt (space V).scheme.hom⟩
  have : IsProper M.scheme.scheme.hom := inferInstanceAs (IsProper (space V).scheme.hom)
  have : IsIso M.generic := inferInstanceAs (IsIso e.hom)
  exact Neron.Impl.good_of_proper A M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
