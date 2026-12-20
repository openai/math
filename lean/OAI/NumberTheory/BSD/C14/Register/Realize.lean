module

public import OAI.NumberTheory.BSD.C14.Register.UnionBundle
public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Realizing structural isomorphisms integrally
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor]


namespace C14
open Obj

namespace Realized

theorem tens {X Y X' Y' : A.Bundle}
    {e : X.fiber ≅ₒ X'.fiber} {f : Y.fiber ≅ₒ Y'.fiber}
    (he : Realized X X' e) (hf : Realized Y Y' f) :
    Realized (X ⊗ᵦ Y) (X' ⊗ᵦ Y') (e.tens f) :=
  ⟨he.iso.tens hf.iso, rfl⟩

end Realized

namespace Word
open AddFun.Link
variable (w : Word A)
variable {S T U : Sites A}

theorem real_merge (d : Disjoint S T) (h : S ∪ T = U) :
    Realized (w.base S ⊗ᵦ w.base T) (w.base U) (w.merge d h) :=
  ⟨AC.Bundle.tensorUnion w.cell d h, rfl⟩

private theorem real_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) (X : κ → A.Bundle) :
    Realized (AC.Bundle.tensor fun i => X (e i)) (AC.Bundle.tensor X)
      (tensorEquiv e fun i => (X i).fiber) := by
  refine ⟨⟨?_, _, ?_⟩, rfl⟩
  exact tensorEquiv e fun i => (X i).obj
  exact rel_tensorEquiv e fun i => (X i).link

theorem real_reindex (r : Rename (Register A)) (h : r.map S = T) :
    Realized (w.base S) (w.base T) (w.reindex r h) :=
  real_equiv (mapEquiv r h) (fun i => w.cell i)

theorem real_page (s) :
    Realized (w.page s) (w.base (bits s)) (w.pageIso s) :=
  real_equiv (bitsEquiv A s) (fun i => w.cell i)

private theorem real_tensorOne {ι : Type*} [Finite ι] [Unique ι]
    (X : ι → A.Bundle) :
    Realized (AC.Bundle.tensor X) (X default) (tensorOne (fun i => (X i).fiber)) := by
  refine ⟨⟨?_, _, ?_⟩, rfl⟩
  exact tensorOne fun i => (X i).obj
  exact rel_tensorOne fun i => (X i).link

theorem real_one (a) :
    Realized (w.cell a) (w.base {a}) (w.one a) :=
  (real_tensorOne (fun i : ({a} : Sites A) => w.cell i)).symm

private theorem real_tensorEmpty {ι : Type*} [Finite ι] [IsEmpty ι]
    (X : ι → A.Bundle) :
    Realized (AC.Bundle.tensor X) A.unit (tensorEmpty (fun i => (X i).fiber)) := by
  refine ⟨⟨?_, _, ?_⟩, rfl⟩
  exact tensorEmpty fun i => (X i).obj
  exact rel_tensorEmpty fun i => (X i).link

theorem real_empty :
    Realized A.unit (w.base ∅) w.empty :=
  (real_tensorEmpty (fun i : (∅ : Sites A) => w.cell i)).symm

end Word
end C14

end OAI.NumberTheory.BSD
