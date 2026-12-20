module

public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word

/-!
# Word label

The word law is product without normalization.
Use with multiplicative length, completeness and standard Borel target.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Label
open Sheet

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor]
variable {α : Type*} [MeasurableSpace α] [Nonempty α] {X : C.Ob}

def power (L : Label X.End α) (I : Type) [Fintype I] :
    Label (X.word I).End (I → α) :=
  pick (fun J => ∀ E : I → Set α, (∀ i, MeasurableSet (E i)) →
    J.proj (Set.pi Set.univ E) = Finset.univ.ten (fun i => L.proj (E i)))
    (fun _ => inferInstance)

end OAI.NumberTheory.BSD.RADCOM.Label
