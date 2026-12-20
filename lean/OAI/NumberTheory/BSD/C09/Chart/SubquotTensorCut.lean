module
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor
public import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat

@[expose] public noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable {C : Stage} [C.Tensor] [C.TensorFlat]
variable {ι : Type*} [Finite ι] {A X : ι → C.Obj} (q : ∀ i, (A i).Subquot (X i))

theorem tensor_pull_top : (tensor q).pull ⊤ = Cut.tensor (fun i => (q i).pull ⊤) := by
  rw [(span_tensor q).pull_top, Hom.range_tensor]
  simp only [fun i => (q i).canonical.pull_top]

theorem pull_crossMany (U : ∀ i, (X i).Cut) :
    (tensor q).pull (Cut.crossMany U) =
      Cut.tensor (fun i => (q i).pull ⊤) ⊓ Cut.crossMany (fun i => (q i).pull (U i)) := by
  rw [(span_tensor q).pull, Hom.comap_crossMany, Hom.map_crossMany]
  simp only [fun i => (q i).canonical.pull_top]
  rfl

theorem tensor_pull_bot :
    (tensor q).pull ⊥ =
      Cut.tensor (fun i => (q i).pull ⊤) ⊓ Cut.crossMany (fun i => (q i).pull ⊥) := by
  simpa only [Cut.crossMany_bot] using pull_crossMany q (fun _ => ⊥)

theorem pull_tensor (U : ∀ i, (X i).Cut) :
    (tensor q).pull (Cut.tensor U) = (tensor q).pull ⊥ ⊔ Cut.tensor (fun i => (q i).pull (U i)) := by
  rw [(span_tensor q).pull, Hom.comap_tensor, Hom.map_sup, Hom.map_tensor,
      (span_tensor q).pull_bot, Hom.ker_tensor]
  rfl

theorem part_tensor (U : ∀ i, (A i).Cut) :
    (tensor q).part (Cut.tensor U) = Cut.tensor (fun i => (q i).part (U i)) := by
  rw [(span_tensor q).part,
    Hom.comap_tensor_of_injective (fun i => (q i).incl_injective), Hom.map_tensor]
  rfl

theorem part_crossMany (U : ∀ i, (A i).Cut) :
    (tensor q).part (Cut.crossMany U) = Cut.crossMany (fun i => (q i).part (U i)) := by
  rw [(span_tensor q).part, Hom.comap_crossMany,
    Hom.map_crossMany_of_surjective (fun i => (q i).proj_surjective)]
  rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
