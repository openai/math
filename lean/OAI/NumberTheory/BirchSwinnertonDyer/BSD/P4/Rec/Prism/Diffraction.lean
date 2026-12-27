module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Prism

/-! # Transport for the low cube -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec.Prism
open SharedCat SplitCube

variable {C : Type*} [Category* C] [Preadditive C]
  {L M : Face ⥤ C} {J K : C} (P : Prism L J) (Q : Prism M K)

/-- Transport of prisms. -/
structure Map where
  tint : L ⟶ M
  mast : J ⟶ K
  aug : P.aug ⟶ Q.aug
  drop I : P.drop I ≫ tint.app I = aug.app I ≫ Q.drop I
  head : P.head.hom ≫ aug.app ∅ = mast ≫ Q.head.hom
  rm {i I K} (a : Adds i I K) : P.cut.rm a ≫ aug.app I = aug.app K ≫ Q.cut.rm a

namespace Map
variable {P Q} (f : Map P Q)

@[instance_reducible]
def push {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Map (P.map F) (Q.map F) where
  tint := Functor.whiskerRight f.tint F
  mast := F.map f.mast
  aug := Functor.whiskerRight f.aug F
  drop I := by simpa using! congrArg F.map (f.drop I)
  head := by simpa using! congrArg F.map f.head
  rm a := by simpa using! congrArg F.map (f.rm a)

omit [Preadditive C] in
lemma join (I) : P.join.app I ≫ f.aug.app I = f.tint.app I ≫ Q.join.app I := by
  by_cases e : I = ∅
  · subst I; exact P.zero.eq_of_src ..
  rw [← comp_id (f.aug.app I), ← Q.retr' e, ← reassoc_of% (f.drop I), P.retr_assoc]

omit [Preadditive C] in
lemma inter : Inter P.cut Q.cut f.aug.app where
  u I := by rw [P.unit,Q.unit,id_comp,comp_id]
  ins a := by rw [P.ins, Q.ins]; exact f.aug.naturality a.hom
  rm a := f.rm a

variable [box.HasCochain C]
abbrev film : co L ⟶ co M := box.cochainMap f.tint
abbrev full : co P.aug ⟶ co Q.aug := box.cochainMap f.aug

@[reassoc] lemma inc (i) :
    P.inc.f i ≫ f.full.f i = f.film.f i ≫ Q.inc.f i := by
  apply box.π_ext
  intro I _
  rw [assoc,full,Cell.cochainMap_π,inc_π_assoc,join,
    assoc,inc_π,film,Cell.cochainMap_π_assoc]

lemma grid_drop (i) :
    grid P.drop i ≫ f.film.f i = f.full.f i ≫ grid Q.drop i := by
  apply box.π_ext
  intro I _
  rw [assoc,film,Cell.cochainMap_π,grid_π_assoc,drop,
    assoc,grid_π,full,Cell.cochainMap_π_assoc]

@[reassoc] lemma root_inv :
    P.root.inv ≫ f.mast = f.full.f 0 ≫ Q.root.inv := by
  rw [root,root]
  dsimp only
  rw [assoc, full, Cell.cochainMap_π_assoc]
  congr 1
  rw [← cancel_epi P.head.hom, P.head.hom_inv_id_assoc, reassoc_of% f.head,
    Q.head.hom_inv_id, comp_id]

@[reassoc] lemma high (i j) :
    P.cut.h P.aug i j ≫ f.full.f j = f.full.f i ≫ Q.cut.h Q.aug i j :=
  h_naturality f.aug f.inter i j

@[reassoc] lemma back :
    P.back ≫ f.mast = f.film.f 1 ≫ Q.back := by
  rw [Prism.back,Prism.back,assoc,assoc,root_inv,high_assoc,inc_assoc]

lemma seed :
    P.seed ≫ f.film.f 1 = f.mast ≫ Q.seed := by
  rw [Prism.seed,Prism.seed, ← cancel_epi P.root.inv,root_inv_assoc,Q.root.inv_hom_id_assoc,
    assoc, P.root.inv_hom_id_assoc,assoc,grid_drop,f.full.comm_assoc]

lemma h (i j) :
    P.h i j ≫ f.film.f j = f.film.f i ≫ Q.h i j := by
  rw [Prism.h,Prism.h,assoc,assoc,grid_drop,high_assoc,inc_assoc]

variable {H H' : Head C} {e : J ≅ H.val 1} {e' : K ≅ H'.val 1}
    {cap : ∀ i, H.val i ⟶ H'.val i}
    (sq : e.hom ≫ cap 1 = f.mast ≫ e'.hom)
include sq

lemma v (i) :
    (P.v e).f i ≫ cap i = f.film.f i ≫ (Q.v e').f i := by
  by_cases hi : i=1
  · subst i
    rw [v_one,v_one,assoc,sq,back_assoc]
  · simp [Prism.v,hi]

lemma j (i) :
    (P.j e).f i ≫ f.film.f i = cap i ≫ (Q.j e').f i := by
  by_cases hi : i=1
  · subst i
    rw [j_one,j_one,assoc,← cancel_epi e.hom,e.hom_inv_id_assoc,seed,
      reassoc_of% sq, e'.hom_inv_id_assoc]
  · simp [Prism.j,hi]

end Map
end BSD.P4.Rec.Prism

end OAI.NumberTheory.BirchSwinnertonDyer
