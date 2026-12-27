module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test.Sample

/-! The rank test. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory Log

attribute [local instance 2000] Preorder.smallCategory

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
  [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

variable [SymmetricCategory C] [Length.Complete C] [Length.Multiplicative C]

theorem exists_test (h : Ready W f) (A : Type) [Infinite A] :
    ∃ (D : Type u) (_ : Category.{max u v} D) (_ : Abelian D) (_ : Length D)
      (_ : Length.Complete D) (B : Box A Pole.H ⥤ D),
      Nonempty (Proofbench W f B) := by
  exact ⟨(space h A).UL, inferInstance, inferInstance, inferInstance, inferInstance, board h A,
    ⟨(station h A).bench h.pos (len_base h)⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Test
