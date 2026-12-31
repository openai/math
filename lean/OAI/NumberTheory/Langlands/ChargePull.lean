module

public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Pullback of charges by enhanced functors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open CategoryTheory DG

variable {G : Type*} {A B C : DGCat.{0}}

/-- Precomposition on object functions. -/
def DG.DMap.pull (F : A ⟶ B) (q : B.Obj → G) : A.Obj → G :=
  fun X => q (F.h.obj X)

variable [AddCommGroup G] [Stable A] [Stable B] [Stable C]

namespace IsCharge

lemma pull (F : A ⟶ B) {q : B.Obj → G} (h : IsCharge (C := B.triCat) q) :
    IsCharge (C := A.triCat) (F.pull q) :=
  fun _ _ _ k => h (k.map F.exact)

variable {q : C.Obj → G} (h : IsCharge (C := C.triCat) q)
include h

lemma pull_id : DMap.pull (𝟙 C) q = q :=
  funext fun X => h.iso ((DMap.hId C).app X)

omit [Stable A] [Stable B] in
lemma pull_comp (F : A ⟶ B) (E : B ⟶ C) :
    (F ≫ E).pull q = F.pull (E.pull q) :=
  funext fun X => h.iso ((F.hComp E).app X)

omit [Stable A]

lemma inv_pull (F : A ⟶ C) [IsIso F] :
    (inv F).pull (F.pull q) = q := by
  rw [← h.pull_comp, IsIso.inv_hom_id, h.pull_id]

lemma pull_inv (F : C ⟶ A) [IsIso F] :
    F.pull ((inv F).pull q) = q := by
  rw [← h.pull_comp, IsIso.hom_inv_id, h.pull_id]

end IsCharge

end OAI.NumberTheory.Langlands
