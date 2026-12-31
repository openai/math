module

public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.MapTrans
public import OAI.NumberTheory.Langlands.DG.TwHull
import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.DG.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open _root_.CategoryTheory

variable {A : DGCat.{0}} {D : DGCat}

theorem isIso_of_pre {K : Shape} (j : Diag K A) (q : (j.pre D).QFF)
    {F G : Enh A D} (α : F ⟶ G) (h : ∀ i, IsIso (atV α (j.ob i))) : IsIso α := by
  have := q.full
  have := q.faithful
  suffices IsIso ((j.pre D).h.map α) from isIso_of_reflects_iso _ (j.pre D).h
  apply isIso_of_atV
  intro i
  rw [atV_pre]
  exact h i

theorem isIso_map_atV_of_pre {K : Shape} (j : Diag K A) (q : (j.pre D).QFF)
    {B : DGCat.{0}} (p : Enh B D) {F G : Enh A B} (α : F ⟶ G)
    (h : ∀ i, IsIso (p.h.map (atV α (j.ob i)))) (X : A.Obj) :
    IsIso (p.h.map (atV α X)) := by
  have : IsIso ((p.post A.bar).h.map α) := by
    apply isIso_of_pre j q _ (fun i => ?_)
    rw [atV_post_enh]
    exact h i
  rw [← atV_post_enh]
  unfold atV
  infer_instance


namespace cpx

private theorem isoSquare {C D : Type*} [Category C] [Category D] (p : C ⥤ D)
    {X Y X' Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} {i : X ≅ X'} {j : Y ≅ Y'}
    (e : f ≫ j.hom = i.hom ≫ g) (h : IsIso (p.map g)) : IsIso (p.map f) := by
  have k : f = (i.hom ≫ g) ≫ j.inv := by rw [← e,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rw [k,p.map_comp,p.map_comp]
  infer_instance

variable [MoritaLaw] {C B : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  [Category.{0} B] [Preadditive B] [Linear ℚ B]
  {F G : C ⥤ B} [F.Additive] [G.Additive]

theorem isIso_mapped [Stable D] (p : Enh (cpx B) D) (α : F ⟶ G)
    (h : ∀ x, IsIso (p.h.map ((ι B).map (α.app x)))) (X) :
    IsIso (p.h.map ((mapTrans α).h.app X)) := by
  rw [← Strict.Trans.atV_enh]
  refine isIso_map_atV_of_pre _ (tw.pre_ι (lin C) D).2.1 p _ (fun x => ?_) X
  rw [Strict.Trans.atV_enh]
  exact isoSquare p.h (mappedSingleIso_nat α x) (h x)

end cpx
end OAI.NumberTheory.Langlands.DG
