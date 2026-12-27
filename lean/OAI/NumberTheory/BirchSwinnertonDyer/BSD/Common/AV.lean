module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw

/-! Packaging abelian varieties. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD.Plate
namespace BSD.Common
variable {K : Type} [Field K]

theorem AV.qProj (A : AV K) : QProj A.space := by
  obtain ⟨_, h⟩ := A.exists_veryAmple; exact QProj.of_veryAmple h

/-- View abelian variety as smooth quasi-projective variety. -/
@[instance_reducible]
def AV.qp (A : AV K) : QP K :=
  ⟨A.space, inferInstance, inferInstance, A.qProj⟩

theorem AV.qp_proj (A : AV K) : A.qp.Proj :=
  inferInstanceAs (IsProper A.scheme.hom)

theorem AV.qp_dim (A : AV K) : A.qp.Dim A.dim := by
  exact A.smooth_dim

theorem EC.qp_dim (E : EC K) : E.qp.Dim 1 :=
  E.dim_eq_one ▸ E.toAV.qp_dim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
