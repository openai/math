module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Complete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf.FiniteMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Instances

/-!
# Event completeness on objects of finite extended length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Topology

namespace BSD.SharedCat

open scoped RankMetric ERankMetric

variable {C : Type*} [Category* C] [Abelian C] [LengthInf C]

namespace LengthInf

variable (V : Fin C)

/-- Lift endomorphisms to the finite-length subcategory. -/
def liftEnd : End V.obj ≃+* End V where
  toFun a := ⟨a⟩
  invFun b := (show V ⟶ V from b).hom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem isometry_liftEnd : Isometry (liftEnd V) :=
  fun a b => edist_hom_fin (X := V) (Y := V) ⟨a⟩ ⟨b⟩

theorem isClosedEmbedding_liftEnd : IsClosedEmbedding (liftEnd V) :=
  ⟨(isometry_liftEnd V).isEmbedding, by rw [(liftEnd V).surjective.range_eq]; exact isClosed_univ⟩

end LengthInf

namespace Events

variable [Length.Complete (LengthInf.Fin C)] {V : C}

theorem hasCube_of_elen (h : elen V ≠ ⊤) : HasCube (End V) :=
  HasCube.of_isClosedEmbedding (LengthInf.liftEnd ⟨V,h⟩).toRingHom
    (LengthInf.isClosedEmbedding_liftEnd _)


theorem hasPasting_of_elen (h : elen V ≠ ⊤) : HasPasting (End V) :=
  HasPasting.of_isClosedEmbedding (LengthInf.liftEnd ⟨V,h⟩).toRingHom
    (LengthInf.isClosedEmbedding_liftEnd _)

end Events
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
