module

public import OAI.NumberTheory.Langlands.DG.CpxMatrix
public import OAI.NumberTheory.Langlands.DG.Strict.Trans

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace cpx
open _root_.CategoryTheory

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
  {A T : (cpx C).Obj}

/-- All-cochain version of `ent`. -/
def entry (f : (cpx C).hom A T) : cmat A T := f

theorem entry_ext {f g : (cpx C).hom A T}
    (h : ∀ i j, entry f i j = entry g i j) : f = g :=
  funext fun i => funext (h i)

variable (A) (B : (cpx C).Obj) (e : A.idx ≃ B.idx)
    (sh : ∀ i, A.shift i = B.shift (e i)) (η : ∀ i, A.cell i ⟶ B.cell (e i))
    (w : ∀ i j, η i ≫ B.d (e i) (e j) = A.d i j ≫ η j)

theorem entry_comp {A B : (cpx C).Obj} (f : (cpx C).hom A B) (g : (cpx C).hom B T) (i j) :
    entry ((cpx C).comp g f) i j = ∑ k, entry f i k ≫ entry g k j := rfl

theorem entry_comp_along (g : (cpx C).hom B T) (i j) :
    entry ((cpx C).comp g (along A B e sh η w)) i j = η i ≫ entry g (e i) j := by
  rw [entry_comp]
  exact col_sum (Y := B.cell) (η i) (fun k => entry g k j)


theorem entry_along_comp (f : (cpx C).hom T A) (i j) :
    entry ((cpx C).comp (along A B e sh η w) f) i (e j) = entry f i j ≫ η j := by
  rw [entry_comp]
  change ∑ k, entry f i k ≫ col B.cell (e k) (η k) (e j) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),col_eq]
  intro k _ h
  rw [col_ne _ (e.injective.ne h),Limits.comp_zero]

theorem ent_comp_along (g : (cpx C).Z B T) (i j) :
    ent ((cpx C).zcomp g (along A B e sh η w)) i j = η i ≫ ent g (e i) j :=
  entry_comp_along A B e sh η w g.1 i j

theorem ent_along_comp (f : (cpx C).Z T A) (i j) :
    ent ((cpx C).zcomp (along A B e sh η w) f) i (e j) = ent f i j ≫ η j :=
  entry_along_comp A B e sh η w f.1 i j

variable {D : Type*} [Category.{0} D] [Preadditive D] [Linear ℚ D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]

def mapTrans (α : F ⟶ G) : (map F).Trans (map G) where
  app X := along _ _ (Equiv.refl X.idx) (fun _ => rfl)
    (fun i => α.app (X.cell i)) (fun i j => (α.naturality (X.d i j)).symm)
  nat {X Y} f := by
    apply entry_ext
    intro i j
    erw [entry_comp_along]
    refine Eq.trans (entry_along_comp ((map F).obj Y) ((map G).obj Y)
      (Equiv.refl Y.idx) _ _ _ _ _ j) ?_
    exact α.naturality (entry f i j)


theorem ent_mapTrans (α : F ⟶ G) (i) :
    ent ((mapTrans α).app A) i =
      col ((map G).obj A).cell i (α.app (A.cell i)) := rfl

theorem ent_comp_mapTrans (α : F ⟶ G) {X} (g : (cpx D).Z ((map G).obj A) X) (i j) :
    ent ((cpx D).zcomp g ((mapTrans α).app A)) i j =
      α.app (A.cell i) ≫ ent g i j := by
  dsimp only [mapTrans]; erw [ent_comp_along]; rfl

theorem ent_mapTrans_comp (α : F ⟶ G) {X} (f : (cpx D).Z X ((map F).obj A)) (i j) :
    ent ((cpx D).zcomp ((mapTrans α).app A) f) i j =
      ent f i j ≫ α.app (A.cell j) := by
  dsimp only [mapTrans]
  exact ent_along_comp ((map F).obj A) ((map G).obj A) (Equiv.refl A.idx) _ _ _ _ _ j


theorem mapTrans_id (F : C ⥤ D) [F.Additive] :
    (mapTrans (𝟙 F)).app A = (cpx D).zid _ := by
  refine ent_ext fun i j => ?_
  rw [ent_mapTrans]
  obtain rfl | h := eq_or_ne i j
  · rw [col_eq,ent_zid]
    rfl
  · rw [col_ne _ h,ent_zid_zero h]

theorem mapTrans_comp {H : C ⥤ D} [H.Additive] (α : F ⟶ G) (β : G ⟶ H) :
    (mapTrans (α ≫ β)).app A =
      (cpx D).zcomp ((mapTrans β).app A) ((mapTrans α).app A) := by
  refine ent_ext fun (i j : A.idx) => ?_
  rw [ent_comp_mapTrans,ent_mapTrans,ent_mapTrans]
  obtain rfl | h := eq_or_ne i j
  · rw [col_eq,col_eq]
    rfl
  · rw [col_ne _ h,col_ne _ h,Limits.comp_zero]

theorem mapTrans_add (α β : F ⟶ G) :
    (mapTrans (α + β)).app A = (mapTrans α).app A + (mapTrans β).app A := by
  refine ent_ext fun (i j : A.idx) => ?_
  rw [ent_add,ent_mapTrans,ent_mapTrans,ent_mapTrans]
  obtain rfl | h := eq_or_ne i j
  · rw [col_eq,col_eq,col_eq]
    rfl
  · rw [col_ne _ h,col_ne _ h,col_ne _ h,zero_add]


def mapIso (α : F ≅ G) : (map F).h ≅ (map G).h where
  hom := (mapTrans α.hom).h
  inv := (mapTrans α.inv).h
  hom_inv_id := by
    refine NatTrans.ext (funext fun X => ?_)
    rw [NatTrans.comp_app,Strict.Trans.h_app,Strict.Trans.h_app,← DGCat.π_zcomp,
      ← mapTrans_comp,Iso.hom_inv_id,mapTrans_id]
    rfl
  inv_hom_id := by
    refine NatTrans.ext (funext fun X => ?_)
    rw [NatTrans.comp_app,Strict.Trans.h_app,Strict.Trans.h_app,← DGCat.π_zcomp,
      ← mapTrans_comp,Iso.inv_hom_id,mapTrans_id]
    rfl

/-- Single-generator cycle. -/
def ιZ {X Y : C} (f : X ⟶ Y) : (cpx C).Z (single C X) (single C Y) :=
  (tw.ι (lin C)).zmap (lin.z C f)

theorem π_ιZ {X Y : C} (f : X ⟶ Y) : (cpx C).π (ιZ f) = (ι C).map f := rfl

theorem ent_ιZ {X Y : C} (f : X ⟶ Y) (i j) : ent (ιZ f) i j = f := rfl

variable (F)

theorem rowSquare (X : C) (i j) :
    𝟙 _ ≫ (single D (F.obj X)).d i j =
      ((map F).obj (single C X)).d i j ≫ 𝟙 _ := by
  change 𝟙 _ ≫ (0 : F.obj X ⟶ _) = F.map (0 : X ⟶ X) ≫ 𝟙 _
  simp


def mappedSingle (X : C) :
    (cpx D).Z ((map F).obj (single C X)) (single D (F.obj X)) :=
  along _ _ (Equiv.refl Unit) (fun _ => rfl) (fun _ => 𝟙 _) (rowSquare F X)

def mappedSingleIso (X : C) :
    (map F).obj (single C X) ≅ single D (F.obj X) :=
  permIso _ _ (Equiv.refl Unit) (fun _ => rfl) (fun _ => Iso.refl _) (rowSquare F X)

theorem π_mappedSingle (X : C) :
    (cpx D).π (mappedSingle F X) = (mappedSingleIso F X).hom := rfl

theorem ent_mappedSingle (X : C) : ent (mappedSingle F X) () () = 𝟙 _ := by
  rw [mappedSingle,ent_along]
  exact col_eq _

variable {F}

theorem mappedSingle_nat (α : F ⟶ G) (X : C) :
    (cpx D).zcomp (mappedSingle G X) ((mapTrans α).app (single C X)) =
      (cpx D).zcomp (ιZ (α.app X)) (mappedSingle F X) := by
  refine ent_ext fun () () => ?_
  rw [ent_comp_mapTrans,ent_mappedSingle]
  rw [mappedSingle,ent_comp_along,ent_ιZ]
  change α.app X ≫ 𝟙 _ = 𝟙 _ ≫ α.app X
  rw [Category.comp_id,Category.id_comp]


theorem mappedSingleIso_nat (α : F ⟶ G) (X : C) :
    (mapTrans α).h.app (single C X) ≫ (mappedSingleIso G X).hom =
      (mappedSingleIso F X).hom ≫ (ι D).map (α.app X) := by
  have e := congrArg (cpx D).π (mappedSingle_nat α X)
  rw [DGCat.π_zcomp,DGCat.π_zcomp,π_mappedSingle,π_mappedSingle,π_ιZ] at e
  exact e

theorem mappedSingle_app (F : C ⥤ D) [F.Additive] {X Y} (f : X ⟶ Y) :
    (cpx D).zcomp (mappedSingle F Y) ((map F).zmap (ιZ f)) =
      (cpx D).zcomp (ιZ (F.map f)) (mappedSingle F X) := by
  refine ent_ext fun () () => ?_
  rw [mappedSingle,mappedSingle,ent_comp_along,ent_ιZ]
  refine Eq.trans (ent_along_comp ((map F).obj (single C Y)) (single D (F.obj Y))
    (Equiv.refl Unit) _ _ _ _ _ ()) ?_
  change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
  rw [Category.comp_id,Category.id_comp]

end cpx
end OAI.NumberTheory.Langlands.DG
