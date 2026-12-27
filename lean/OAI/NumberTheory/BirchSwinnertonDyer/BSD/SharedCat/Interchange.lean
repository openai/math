module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fubini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Reorient

/-!
# Interchanging iterated cellular constructions

For a curried diagram on cells c,d, totalizing in c and d commutes up
to natural isomorphism. The isomorphism is given by the Koszul sign on
each pair of cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

variable {I J : Type*} [Preorder I] [Preorder J]
  {C : Type*} [Category* C]

open CellProd

namespace CellProd

def eta (X : I ⥤ J ⥤ C) : X ≅ curry (uncurry X) :=
  NatIso.ofComponents
    (fun i => NatIso.ofComponents (fun j => Iso.refl ((X.obj i).obj j)) (by
      intro j j' f
      rw [curry_obj_map, uncurry_map]
      change (X.obj i).map f ≫ 𝟙 ((X.obj i).obj j') =
        𝟙 ((X.obj i).obj j) ≫ (X.map (𝟙 i)).app j ≫ (X.obj i).map f
      simp)) (by
    intro i k f
    ext j
    rw [NatTrans.comp_app, NatTrans.comp_app, curry_map_app, uncurry_map]
    change (X.map f).app j ≫ 𝟙 ((X.obj k).obj j) =
      𝟙 ((X.obj i).obj j) ≫ (X.map f).app j ≫ (X.obj k).map (𝟙 j)
    simp)

end CellProd

namespace Cell

variable (c : Cell I) (d : Cell J)

def prodSwap : Change (c.prod d) (d.prod c) 0 where
  e := CellProd.swap
  sign := c.prodSign d
  deg x := by rw [prod_deg, prod_deg, add_zero, add_comm]; rfl
  inc := c.prod_swap_inc d

lemma prodSign_swap (i j) : d.prodSign c ⟨j,i⟩ = c.prodSign d ⟨i,j⟩ := by
  simp [prodSign, mul_comm]

def flipEta (X : I ⥤ J ⥤ C) :
    X.flip ≅ curry ((d.prodSwap c).pull (uncurry X)) :=
  (flipFunctor I J C).mapIso (CellProd.eta X)

variable [Preadditive C]

section cochain

variable [d.HasCochain C]

/-- Apply column cochains on a curried diagram.
Defeq `X ⋙ d.cochainFunctor`. -/
abbrev byCochain (X : I ⥤ J ⥤ C) : ChDiagram I C where
  obj i := d.cochain (X.obj i)
  map f := d.cochainMap (X.map f)
  map_id i := (X ⋙ d.cochainFunctor).map_id i
  map_comp f g := (X ⋙ d.cochainFunctor).map_comp f g

abbrev byCochainMap {X Y : I ⥤ J ⥤ C} (a : X ⟶ Y) :
    d.byCochain X ⟶ d.byCochain Y where
  app i := d.cochainMap (a.app i)
  naturality _ _ f := (Functor.whiskerRight a d.cochainFunctor).naturality f

variable [HasLimitsOfShape (Discrete I) C]

abbrev iterCochain (X : I ⥤ J ⥤ C) := c.total (d.byCochain X)

def iterπ (X : I ⥤ J ⥤ C) (n i j) :
    (c.iterCochain d X).X n ⟶ (X.obj i).obj j :=
  c.totalπ _ n (n - c.deg i) i ≫ d.π (X.obj i) _ j

lemma iterπ_ext (X : I ⥤ J ⥤ C) {n} {A : C}
    {a b : A ⟶ (c.iterCochain d X).X n}
    (h : ∀ i j, a ≫ c.iterπ d X n i j = b ≫ c.iterπ d X n i j) :
    a = b := by
  apply totalπ_ext; rintro q i rfl
  apply π_ext; intro j _
  rw [Category.assoc, Category.assoc]
  exact h i j

@[reassoc] lemma totalMap_iterπ {X Y : I ⥤ J ⥤ C}
    (a : X ⟶ Y) (n i j) :
    (c.totalMap (d.byCochainMap a)).f n ≫ c.iterπ d Y n i j =
    c.iterπ d X n i j ≫ (a.app i).app j := by
  rw [iterπ, totalMap_totalπ_assoc, iterπ, Category.assoc,
    show (d.byCochainMap a).app i = d.cochainMap (a.app i) from rfl, cochainMap_π]

variable [(c.prod d).HasCochain C]

section flatten

variable {X : I ⥤ J ⥤ C} {Y : CellProd I J ⥤ C} (e : X ≅ curry Y)

/-- Curried variant of Fubini. -/
def flattenCochain : c.iterCochain d X ≅ (c.prod d).cochain Y :=
  c.totalFunctor.mapIso (Functor.isoWhiskerRight e d.cochainFunctor) ≪≫
    c.cochainFubini d Y

@[reassoc] lemma flattenCochain_π (n i j) :
    (c.flattenCochain d e).hom.f n ≫ (c.prod d).π Y n ⟨i,j⟩ =
    c.iterπ d X n i j ≫ (e.hom.app i).app j := by
  change ((c.totalMap (d.byCochainMap e.hom)).f n ≫
    (c.cochainFubini d Y).hom.f n) ≫ _ = _
  erw [Category.assoc, cochainFubini_π _ _ _ _ _ _ _ rfl]
  exact totalMap_iterπ ..

end flatten

def uncurryCochain (X : I ⥤ J ⥤ C) :
    c.iterCochain d X ≅ (c.prod d).cochain (uncurry X) :=
  c.flattenCochain d (CellProd.eta X)

@[reassoc] lemma uncurryCochain_π (X : I ⥤ J ⥤ C) (n i j) :
    (c.uncurryCochain d X).hom.f n ≫ (c.prod d).π _ n ⟨i,j⟩ =
    c.iterπ d X n i j := by
  rw [uncurryCochain, flattenCochain_π]
  exact Category.comp_id _

@[reassoc] lemma uncurryCochain_naturality {X Y : I ⥤ J ⥤ C} (a : X ⟶ Y) :
    c.totalMap (d.byCochainMap a) ≫ (c.uncurryCochain d Y).hom =
    (c.uncurryCochain d X).hom ≫ (c.prod d).cochainMap (currying.functor.map a) := by
  ext n
  apply π_ext; rintro ⟨i,j⟩ _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, uncurryCochain_π, cochainMap_π,
    uncurryCochain_π_assoc]
  exact totalMap_iterπ c d a n i j

variable [c.HasCochain C] [HasLimitsOfShape (Discrete J) C]
  [(d.prod c).HasCochain C]

/-- Interchange the two cellular operations (cochain case). -/
def flipCochain (X : I ⥤ J ⥤ C) :
    c.iterCochain d X ≅ d.iterCochain c X.flip :=
  c.uncurryCochain d X ≪≫
    ((d.prodSwap c).cochainIso₀ (uncurry X)).symm ≪≫
    (d.flattenCochain c (c.flipEta d X)).symm

open HomologicalComplex in
@[reassoc] lemma flipCochain_iterπ (X : I ⥤ J ⥤ C) (n i j) :
    (c.flipCochain d X).hom.f n ≫ d.iterπ c X.flip n j i =
    (c.prodSign d ⟨i,j⟩ : ℤ) • c.iterπ d X n i j := by
  have h : (d.flattenCochain c (c.flipEta d X)).hom.f n ≫ (d.prod c).π _ n ⟨j,i⟩ =
      d.iterπ c X.flip n j i :=
    (flattenCochain_π ..).trans (Category.comp_id _)
  refine (congrArg ((c.flipCochain d X).hom.f n ≫ ·) h).symm.trans ?_
  rw [← Category.assoc, ← comp_f, flipCochain, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, comp_f, Category.assoc,
    Change.cochainIso₀_inv_π, Preadditive.comp_zsmul]
  erw [uncurryCochain_π c d X n i j, ← prodSign_swap c d]
  rfl

@[reassoc] lemma flipCochain_naturality {X Y : I ⥤ J ⥤ C} (a : X ⟶ Y) :
    c.totalMap (d.byCochainMap a) ≫ (c.flipCochain d Y).hom =
    (c.flipCochain d X).hom ≫ d.totalMap (c.byCochainMap ((flipFunctor _ _ _).map a)) := by
  ext n
  apply iterπ_ext; intro j i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, flipCochain_iterπ]
  erw [Preadditive.comp_zsmul, totalMap_iterπ, Category.assoc ((c.flipCochain d X).hom.f n),
    totalMap_iterπ,
    flipCochain_iterπ_assoc, Preadditive.zsmul_comp]
  rfl

@[reassoc] lemma flipCochain_twice (X : I ⥤ J ⥤ C) :
    (c.flipCochain d X).hom ≫ (d.flipCochain c X.flip).hom = 𝟙 _ := by
  ext n
  apply iterπ_ext; intro i j
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Category.assoc, flipCochain_iterπ, prodSign_swap]
  erw [Preadditive.comp_zsmul, flipCochain_iterπ, ← mul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, Category.id_comp]
  rfl

def flipCochainNat :
    (Functor.whiskeringRight I _ _).obj (d.cochainFunctor (C := C)) ⋙ c.totalFunctor ≅
    flipFunctor _ _ _ ⋙
      (Functor.whiskeringRight J _ _).obj c.cochainFunctor ⋙ d.totalFunctor :=
  NatIso.ofComponents (fun X => c.flipCochain d X)
    (fun a => c.flipCochain_naturality d a)

end cochain

section total

variable [HasLimitsOfShape (Discrete J) C]

/-- Apply column totals on a curried diagram.
Defeq `X ⋙ d.totalFunctor`. -/
abbrev byTotal (X : I ⥤ ChDiagram J C) : ChDiagram I C where
  obj i := d.total (X.obj i)
  map f := d.totalMap (X.map f)
  map_id i := (X ⋙ d.totalFunctor).map_id i
  map_comp f g := (X ⋙ d.totalFunctor).map_comp f g

abbrev byTotalMap {X Y : I ⥤ ChDiagram J C} (a : X ⟶ Y) :
    d.byTotal X ⟶ d.byTotal Y where
  app i := d.totalMap (a.app i)
  naturality _ _ f := (Functor.whiskerRight a d.totalFunctor).naturality f

variable [HasLimitsOfShape (Discrete I) C]

abbrev iterTotal (X : I ⥤ ChDiagram J C) := c.total (d.byTotal X)

def iterTotalπ (X : I ⥤ ChDiagram J C) (n r i j) :
    (c.iterTotal d X).X n ⟶ ((X.obj i).obj j).X r :=
  c.totalπ _ n (n - c.deg i) i ≫ d.totalπ (X.obj i) _ r j

lemma iterTotalπ_ext (X : I ⥤ ChDiagram J C) {n} {A : C}
    {a b : A ⟶ (c.iterTotal d X).X n}
    (h : ∀ r i j, a ≫ c.iterTotalπ d X n r i j = b ≫ c.iterTotalπ d X n r i j) :
    a = b := by
  apply totalπ_ext; rintro q i rfl
  apply totalπ_ext; intro r j _
  rw [Category.assoc, Category.assoc]
  exact h r i j

@[reassoc] lemma totalMap_iterTotalπ {X Y : I ⥤ ChDiagram J C}
    (a : X ⟶ Y) (n r i j) :
    (c.totalMap (d.byTotalMap a)).f n ≫ c.iterTotalπ d Y n r i j =
    c.iterTotalπ d X n r i j ≫ ((a.app i).app j).f r := by
  rw [iterTotalπ, totalMap_totalπ_assoc, iterTotalπ, Category.assoc,
    show (d.byTotalMap a).app i = d.totalMap (a.app i) from rfl, totalMap_totalπ]

variable [HasLimitsOfShape (Discrete (CellProd I J)) C]

section flatten

variable {X : I ⥤ ChDiagram J C} {Y : ChDiagram (CellProd I J) C} (e : X ≅ curry Y)

/-- Curried variant of Fubini. -/
def flattenTotal : c.iterTotal d X ≅ (c.prod d).total Y :=
  c.totalFunctor.mapIso (Functor.isoWhiskerRight e d.totalFunctor) ≪≫
    c.totalFubini d Y

@[reassoc] lemma flattenTotal_totalπ (n r i j) :
    (c.flattenTotal d e).hom.f n ≫ (c.prod d).totalπ Y n r ⟨i,j⟩ =
    c.iterTotalπ d X n r i j ≫ ((e.hom.app i).app j).f r := by
  change ((c.totalMap (d.byTotalMap e.hom)).f n ≫
    (c.totalFubini d Y).hom.f n) ≫ _ = _
  erw [Category.assoc, totalFubini_totalπ _ _ _ _ _ _ _ _ rfl]
  exact totalMap_iterTotalπ ..

end flatten

def uncurryTotal (X : I ⥤ ChDiagram J C) :
    c.iterTotal d X ≅ (c.prod d).total (uncurry X) :=
  c.flattenTotal d (CellProd.eta X)

@[reassoc] lemma uncurryTotal_totalπ (X : I ⥤ ChDiagram J C) (n r i j) :
    (c.uncurryTotal d X).hom.f n ≫ (c.prod d).totalπ _ n r ⟨i,j⟩ =
    c.iterTotalπ d X n r i j := by
  rw [uncurryTotal, flattenTotal_totalπ]
  exact Category.comp_id _

@[reassoc] lemma uncurryTotal_naturality {X Y : I ⥤ ChDiagram J C} (a : X ⟶ Y) :
    c.totalMap (d.byTotalMap a) ≫ (c.uncurryTotal d Y).hom =
    (c.uncurryTotal d X).hom ≫ (c.prod d).totalMap (currying.functor.map a) := by
  ext n
  apply totalπ_ext; rintro r ⟨i,j⟩ _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, uncurryTotal_totalπ, totalMap_totalπ,
    uncurryTotal_totalπ_assoc]
  exact totalMap_iterTotalπ c d a n r i j

variable [HasLimitsOfShape (Discrete (CellProd J I)) C]

/-- Interchange the two cellular operations (total case). -/
def flipTotal (X : I ⥤ ChDiagram J C) :
    c.iterTotal d X ≅ d.iterTotal c X.flip :=
  c.uncurryTotal d X ≪≫
    ((d.prodSwap c).totalIso₀ (uncurry X)).symm ≪≫
    (d.flattenTotal c (c.flipEta d X)).symm

open HomologicalComplex in
@[reassoc] lemma flipTotal_iterTotalπ (X : I ⥤ ChDiagram J C) (n r i j) :
    (c.flipTotal d X).hom.f n ≫ d.iterTotalπ c X.flip n r j i =
    (c.prodSign d ⟨i,j⟩ : ℤ) • c.iterTotalπ d X n r i j := by
  have h : (d.flattenTotal c (c.flipEta d X)).hom.f n ≫ (d.prod c).totalπ _ n r ⟨j,i⟩ =
      d.iterTotalπ c X.flip n r j i :=
    (flattenTotal_totalπ ..).trans (Category.comp_id _)
  refine (congrArg ((c.flipTotal d X).hom.f n ≫ ·) h).symm.trans ?_
  rw [← Category.assoc, ← comp_f, flipTotal, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, comp_f, Category.assoc,
    Change.totalIso₀_inv_totalπ, Preadditive.comp_zsmul]
  erw [uncurryTotal_totalπ c d X n r i j, ← prodSign_swap c d]
  rfl

@[reassoc] lemma flipTotal_naturality {X Y : I ⥤ ChDiagram J C} (a : X ⟶ Y) :
    c.totalMap (d.byTotalMap a) ≫ (c.flipTotal d Y).hom =
    (c.flipTotal d X).hom ≫ d.totalMap (c.byTotalMap ((flipFunctor _ _ _).map a)) := by
  ext n
  apply iterTotalπ_ext; intro r j i
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, flipTotal_iterTotalπ]
  erw [Preadditive.comp_zsmul, totalMap_iterTotalπ, Category.assoc ((c.flipTotal d X).hom.f n),
    totalMap_iterTotalπ,
    flipTotal_iterTotalπ_assoc, Preadditive.zsmul_comp]
  rfl

@[reassoc] lemma flipTotal_twice (X : I ⥤ ChDiagram J C) :
    (c.flipTotal d X).hom ≫ (d.flipTotal c X.flip).hom = 𝟙 _ := by
  ext n
  apply iterTotalπ_ext; intro r i j
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Category.assoc, flipTotal_iterTotalπ, prodSign_swap]
  erw [Preadditive.comp_zsmul, flipTotal_iterTotalπ, ← mul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, Category.id_comp]
  rfl

def flipTotalNat :
    (Functor.whiskeringRight I _ _).obj (d.totalFunctor (C := C)) ⋙ c.totalFunctor ≅
    flipFunctor _ _ _ ⋙
      (Functor.whiskeringRight J _ _).obj c.totalFunctor ⋙ d.totalFunctor :=
  NatIso.ofComponents (fun X => c.flipTotal d X)
    (fun a => c.flipTotal_naturality d a)

end total

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
