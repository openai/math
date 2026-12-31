module

public import OAI.NumberTheory.Langlands.DG.Arity.Induction
public import OAI.NumberTheory.Langlands.DG.ReflectCone
public import OAI.NumberTheory.Langlands.DG.Strict.SumReflection
public import OAI.NumberTheory.Langlands.DG.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {I : Type}


variable {C : DGCat} [Stable C] {D : DGCat} [Stable D] {F : Strict C D}

theorem hasReflection_shift {X} (r : F.HasReflection X) (n) :
    F.HasReflection (D.triCat.shift X n) :=
  (r.change (F' := F) _ _ (F.shiftIso n).symm).iso (D.shift X n).tri_iso.some

theorem reflectionClosed [HasCoproducts.{0} C.Obj] : Closed (F.HasReflection) :=
  ⟨fun a => Strict.hasReflection_sum a,fun t x y => x.cone y t⟩

theorem CompactGen.reflection [HasCoproducts.{0} C.Obj] [HasCoproducts.{0} D.Obj]
    {G : I → D.Obj} (k : CompactGen G) (h : ∀ i, F.HasReflection (G i)) (X) :
    F.HasReflection X :=
  k.all reflectionClosed (fun i => hasReflection_shift (h i)) X

end Arity
end OAI.NumberTheory.Langlands.DG
