module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain

/-!
# Fubini isomorphisms

Cellular cochain and total on a product cell are naturally isomorphic
to applying that construction on the right factor then total on the left.
Signs: none on the isomorphism (the product incidence already includes
the Koszul sign on the vertical differential).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open Preadditive

variable {I J : Type*} [Preorder I] [Preorder J] {C : Type*} [Category* C]

namespace CellProd

/-- Vary the right coordinate keeping the left fixed. Same as
`(curry X).obj i`. -/
abbrev col (X : CellProd I J ⥤ C) (i : I) : J ⥤ C where
  obj j := X.obj ⟨i,j⟩
  map f := X.map (homOfLE ⟨le_rfl,f.le⟩)
  map_id _ := X.map_id _
  map_comp _ _ := X.map_comp _ _

/-- Vary the left coordinate keeping the right fixed. -/
abbrev row (X : CellProd I J ⥤ C) (j : J) : I ⥤ C where
  obj i := X.obj ⟨i,j⟩
  map f := X.map (homOfLE ⟨f.le,le_rfl⟩)
  map_id _ := X.map_id _
  map_comp _ _ := X.map_comp _ _

abbrev colArrow (X : CellProd I J ⥤ C) {i i' : I} (f : i ⟶ i') :
    col X i ⟶ col X i' where
  app j := (row X j).map f
  naturality _ _ g := ((curry X).map f).naturality g

abbrev colMap {X Y : CellProd I J ⥤ C} (a : X ⟶ Y) (i : I) :
    col X i ⟶ col Y i where
  app j := a.app ⟨i,j⟩
  naturality _ _ _ := a.naturality _

end CellProd

namespace Cell

open CellProd

variable [Preadditive C] (c : Cell I) (d : Cell J)

lemma prod_δ (X : CellProd I J ⥤ C) {A : C} (g : ∀ x, A ⟶ X.obj x) (i j) :
    (c.prod d).δ X g ⟨i,j⟩ =
    c.δ (row X j) (fun a => g ⟨a,j⟩) i +
    ((c.deg i).negOnePow : ℤ) • d.δ (col X i) (fun b => g ⟨i,b⟩) j := by
  classical
  let v (x : CellProd I J) : A ⟶ X.obj ⟨i,j⟩ :=
    if h : x ≤ ⟨i,j⟩ then g x ≫ X.map (homOfLE h) else 0
  calc
    _ = ∑ᶠ x, (c.prod d).inc x ⟨i,j⟩ • v x := by
      unfold δ
      rw [finsum_eq_sum_of_support_subset _ (s := (c.prod d).faces ⟨i,j⟩)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have h := (c.prod d).le ((c.prod d).mem_faces.mp hx)
        unfold v
        rw [edge_of_le _ _ h, comp_zsmul, _root_.dite_eq_left h]
      · intro x hx
        exact (c.prod d).mem_faces.mpr fun h => hx (by simp [h])
    _ = _ := by
      refine (prod.finsum c d v i j).trans ?_
      rw [δ, δ, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a ha => ?_
        have h := c.le (c.mem_faces.mp ha)
        unfold v
        rw [edge_of_le _ _ h, comp_zsmul, _root_.dite_eq_left ⟨h,le_rfl⟩]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have h := d.le (d.mem_faces.mp hb)
        unfold v
        rw [edge_of_le _ _ h, comp_zsmul, _root_.dite_eq_left ⟨le_rfl,h⟩, mul_smul]

lemma prod_Δ (X : ChDiagram (CellProd I J) C) {A : C}
    (g : ∀ q x, A ⟶ (X.obj x).X q) (q i j) :
    (c.prod d).Δ X g q ⟨i,j⟩ =
    c.δRow (row X j) q (fun a => g q ⟨a,j⟩) i +
    ((c.deg i).negOnePow : ℤ) • d.Δ (col X i) (fun p b => g p ⟨i,b⟩) q j := by
  rw [Δ, δRow, prod_δ, prod_deg, Int.negOnePow_add, Units.val_mul,
    mul_smul, Δ, smul_add]
  exact add_assoc ..

section cochain

variable [d.HasCochain C] (X : CellProd I J ⥤ C)

/-- Column cochains (defeq `curry X ⋙ d.cochainFunctor`). -/
abbrev colCochain : ChDiagram I C where
  obj i := d.cochain (col X i)
  map f := d.cochainMap (colArrow X f)
  map_id _ := (curry X ⋙ d.cochainFunctor).map_id _
  map_comp f g := (curry X ⋙ d.cochainFunctor).map_comp f g

abbrev colCochainMap {X Y : CellProd I J ⥤ C} (a : X ⟶ Y) :
    d.colCochain X ⟶ d.colCochain Y where
  app i := d.cochainMap (colMap a i)
  naturality _ _ f := (Functor.whiskerRight (currying.inverse.map a) d.cochainFunctor).naturality f

namespace Fubini

variable [HasLimitsOfShape (Discrete I) C]

/-- Projection of the iterated cochain at total degree n. -/
def proj (n) (x : CellProd I J) :
    (c.total (d.colCochain X)).X n ⟶ X.obj x :=
  c.totalπ _ n (n - c.deg x.fst) x.fst ≫ d.π (col X x.fst) _ x.snd

lemma proj_eq (n i j q) (hi : n - c.deg i = q) :
    proj c d X n ⟨i,j⟩ =
    c.totalπ _ n q i ≫ d.π (col X i) q j := by subst q; rfl

lemma proj_zero (n x) (hx : (c.prod d).deg x ≠ n) : proj c d X n x = 0 := by
  unfold proj
  rw [prod_deg] at hx
  rw [π_zero _ _ (by omega), comp_zero]

lemma d_proj (n x) :
    (c.total (d.colCochain X)).d n (n+1) ≫ proj c d X (n+1) x =
    (c.prod d).δ X (proj c d X n) x := by
  obtain ⟨i,j⟩ := x
  let q := n - c.deg i
  have hq : n+1 - c.deg i = q+1 := by omega
  rw [proj_eq _ _ _ _ _ _ _ hq, ← Category.assoc, d_totalπ,
    Δ, prod_δ, add_comp, zsmul_comp]
  congr 1
  · let πs : d.colCochain X ⋙ HomologicalComplex.eval C _ (q+1) ⟶ row X j :=
      { app := fun a => d.π (col X a) _ j
        naturality := fun _ _ f => d.cochainMap_π (colArrow X f) _ j }
    refine (c.δ_naturality (c.totalπ (d.colCochain X) n (q+1)) πs i).trans ?_
    exact c.δ_congr _ _ _ i fun a ha =>
      (proj_eq c d X _ _ _ _ (by have := c.step ha; omega)).symm
  · rw [add_sub_cancel_right, Category.assoc, d_π, comp_δ]
    rfl

variable [(c.prod d).HasCochain C]

def term (n) :
    (c.total (d.colCochain X)).X n ⟶ ((c.prod d).cochain X).X n :=
  (c.prod d).lift X n fun x _ => proj c d X n x

@[reassoc] lemma term_π (n x) :
    Fubini.term c d X n ≫ (c.prod d).π X n x = proj c d X n x := by
  by_cases h : (c.prod d).deg x = n
  · unfold term
    exact lift_π _ _ _ _ h
  rw [π_zero _ _ h, proj_zero _ _ _ _ _ h, comp_zero]

def termInv (n) :
    ((c.prod d).cochain X).X n ⟶ (c.total (d.colCochain X)).X n :=
  c.totalLift _ n fun q i _ => d.lift (col X i) q fun j _ => (c.prod d).π X n ⟨i,j⟩

lemma termInv_proj (n x) :
    termInv c d X n ≫ proj c d X n x = (c.prod d).π X n x := by
  by_cases h : (c.prod d).deg x = n
  · rw [prod_deg] at h
    unfold termInv proj
    rw [← Category.assoc, totalLift_totalπ _ _ _ _ _ rfl, lift_π _ _ _ _ (by omega)]
  rw [π_zero _ _ h, proj_zero _ _ _ _ _ h, comp_zero]

def termIso (n) :
    (c.total (d.colCochain X)).X n ≅ ((c.prod d).cochain X).X n where
  hom := Fubini.term c d X n
  inv := termInv c d X n
  hom_inv_id := by
    apply totalπ_ext; intro q i hi
    apply π_ext; intro j _
    rw [Category.assoc, Category.assoc, Category.id_comp, ← proj_eq _ _ _ _ _ _ _ hi]
    rw [termInv_proj, term_π]
  inv_hom_id := by
    apply π_ext; intro x _
    rw [Category.assoc, term_π, termInv_proj, Category.id_comp]

end Fubini

open Fubini
variable [HasLimitsOfShape (Discrete I) C] [(c.prod d).HasCochain C]

/-- Fubini for cochains. -/
def cochainFubini :
    c.total (d.colCochain X) ≅ (c.prod d).cochain X :=
  HomologicalComplex.Hom.isoOfComponents (termIso c d X) (by
    rintro n _ rfl
    change Fubini.term c d X n ≫ _ = _ ≫ Fubini.term c d X (n+1)
    apply π_ext; intro x _
    rw [Category.assoc, Category.assoc, term_π, d_proj, d_π, comp_δ]
    simp only [term_π])

@[reassoc] lemma cochainFubini_π (n i j q) (hq : n - c.deg i = q) :
    (c.cochainFubini d X).hom.f n ≫ (c.prod d).π X n ⟨i,j⟩ =
    c.totalπ _ n q i ≫ d.π (col X i) q j :=
  (term_π c d X n ⟨i,j⟩).trans (proj_eq c d X _ _ _ _ hq)

@[reassoc] lemma cochainFubini_inv_π (n i j q) (hq : n - c.deg i = q) :
    (c.cochainFubini d X).inv.f n ≫ c.totalπ _ n q i ≫ d.π (col X i) q j =
    (c.prod d).π X n ⟨i,j⟩ := by
  rw [← proj_eq _ _ _ _ _ _ _ hq]
  exact termInv_proj ..

@[reassoc] lemma cochainFubini_naturality {X Y : CellProd I J ⥤ C} (a : X ⟶ Y) :
    c.totalMap (d.colCochainMap a) ≫ (c.cochainFubini d Y).hom =
    (c.cochainFubini d X).hom ≫ (c.prod d).cochainMap a := by
  ext n
  apply π_ext; rintro ⟨i,j⟩ _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, cochainFubini_π _ _ _ _ _ _ _ rfl,
    cochainMap_π, cochainFubini_π_assoc _ _ _ _ _ _ _ rfl,
    totalMap_totalπ_assoc]
  rw [show (d.colCochainMap a).app i = d.cochainMap (colMap a i) from rfl, cochainMap_π]

/-- Fubini for cochains, as a natural isomorphism. -/
def cochainFubiniNat :
    currying.inverse ⋙ (Functor.whiskeringRight I _ _).obj (d.cochainFunctor (C := C)) ⋙
      c.totalFunctor ≅ (c.prod d).cochainFunctor :=
  NatIso.ofComponents (c.cochainFubini d ·) (fun a => c.cochainFubini_naturality d a)

end cochain

section total

variable [HasLimitsOfShape (Discrete J) C] (X : ChDiagram (CellProd I J) C)

/-- Column totals (defeq `curry X ⋙ d.totalFunctor`). -/
abbrev colTotal : ChDiagram I C where
  obj i := d.total (col X i)
  map f := d.totalMap (colArrow X f)
  map_id _ := (curry X ⋙ d.totalFunctor).map_id _
  map_comp f g := (curry X ⋙ d.totalFunctor).map_comp f g

abbrev colTotalMap {X Y : ChDiagram (CellProd I J) C} (a : X ⟶ Y) :
    d.colTotal X ⟶ d.colTotal Y where
  app i := d.totalMap (colMap a i)
  naturality _ _ f := (Functor.whiskerRight (currying.inverse.map a) d.totalFunctor).naturality f

namespace FubiniTot

variable [HasLimitsOfShape (Discrete I) C]

/-- Projection of the iterated total at total degree n. -/
def proj (n r) (x : CellProd I J) :
    (c.total (d.colTotal X)).X n ⟶ (X.obj x).X r :=
  c.totalπ _ n (n - c.deg x.fst) x.fst ≫ d.totalπ (col X x.fst) _ r x.snd

lemma proj_eq (n r i j q) (hi : n - c.deg i = q) :
    proj c d X n r ⟨i,j⟩ =
    c.totalπ _ n q i ≫ d.totalπ (col X i) q r j := by subst q; rfl

lemma proj_zero (n r x) (hx : n - (c.prod d).deg x ≠ r) : proj c d X n r x = 0 := by
  unfold proj
  rw [prod_deg] at hx
  rw [d.totalπ_zero _ (by omega), comp_zero]

lemma d_proj (n r x) :
    (c.total (d.colTotal X)).d n (n+1) ≫ proj c d X (n+1) r x =
    (c.prod d).Δ X (proj c d X n) r x := by
  obtain ⟨i,j⟩ := x
  let q := n - c.deg i
  have hq : n+1 - c.deg i = q+1 := by omega
  rw [proj_eq _ _ _ _ _ _ _ _ hq, ← Category.assoc, d_totalπ,
    Δ, prod_Δ, add_comp, zsmul_comp]
  congr 1
  · let πs : d.colTotal X ⋙ HomologicalComplex.eval C _ (q+1) ⟶ row X j ⋙ HomologicalComplex.eval C _ r :=
      { app := fun a => d.totalπ (col X a) _ r j
        naturality := fun _ _ f => d.totalMap_totalπ (colArrow X f) _ r j }
    refine (c.δ_naturality (c.totalπ (d.colTotal X) n (q+1)) πs i).trans ?_
    exact c.δ_congr _ _ _ i fun a ha =>
      (proj_eq c d X _ _ _ _ _ (by have := c.step ha; omega)).symm
  · rw [add_sub_cancel_right, Category.assoc, d_totalπ, comp_Δ]
    rfl

variable [HasLimitsOfShape (Discrete (CellProd I J)) C]

def term (n) :
    (c.total (d.colTotal X)).X n ⟶ ((c.prod d).total X).X n :=
  (c.prod d).totalLift X n fun r x _ => proj c d X n r x

@[reassoc] lemma term_totalπ (n r x) :
    FubiniTot.term c d X n ≫ (c.prod d).totalπ X n r x = proj c d X n r x := by
  by_cases h : n - (c.prod d).deg x = r
  · unfold term
    exact totalLift_totalπ _ _ _ _ _ h
  rw [totalπ_zero _ _ h, proj_zero _ _ _ _ _ _ h, comp_zero]

def termInv (n) :
    ((c.prod d).total X).X n ⟶ (c.total (d.colTotal X)).X n :=
  c.totalLift _ n fun q i _ => d.totalLift (col X i) q fun r j _ => (c.prod d).totalπ X n r ⟨i,j⟩

lemma termInv_proj (n r x) :
    termInv c d X n ≫ proj c d X n r x = (c.prod d).totalπ X n r x := by
  by_cases h : n - (c.prod d).deg x = r
  · rw [prod_deg] at h
    unfold termInv proj
    rw [← Category.assoc, totalLift_totalπ _ _ _ _ _ rfl, totalLift_totalπ _ _ _ _ _ (by omega)]
  rw [totalπ_zero _ _ h, proj_zero _ _ _ _ _ _ h, comp_zero]

def termIso (n) :
    (c.total (d.colTotal X)).X n ≅ ((c.prod d).total X).X n where
  hom := FubiniTot.term c d X n
  inv := termInv c d X n
  hom_inv_id := by
    apply totalπ_ext; intro q i hi
    apply totalπ_ext; intro r j _
    rw [Category.assoc, Category.assoc, Category.id_comp, ← proj_eq _ _ _ _ _ _ _ _ hi]
    rw [termInv_proj, term_totalπ]
  inv_hom_id := by
    apply totalπ_ext; intro r x _
    rw [Category.assoc, term_totalπ, termInv_proj, Category.id_comp]

end FubiniTot

open FubiniTot
variable [HasLimitsOfShape (Discrete I) C] [HasLimitsOfShape (Discrete (CellProd I J)) C]

/-- Fubini for totals. -/
def totalFubini :
    c.total (d.colTotal X) ≅ (c.prod d).total X :=
  HomologicalComplex.Hom.isoOfComponents (termIso c d X) (by
    rintro n _ rfl
    change FubiniTot.term c d X n ≫ _ = _ ≫ FubiniTot.term c d X (n+1)
    apply totalπ_ext; intro r x _
    rw [Category.assoc, Category.assoc, term_totalπ, d_proj, d_totalπ, comp_Δ]
    simp only [term_totalπ])

@[reassoc] lemma totalFubini_totalπ (n r i j q) (hq : n - c.deg i = q) :
    (c.totalFubini d X).hom.f n ≫ (c.prod d).totalπ X n r ⟨i,j⟩ =
    c.totalπ _ n q i ≫ d.totalπ (col X i) q r j :=
  (term_totalπ c d X n r ⟨i,j⟩).trans (proj_eq c d X _ _ _ _ _ hq)

@[reassoc] lemma totalFubini_inv_totalπ (n r i j q) (hq : n - c.deg i = q) :
    (c.totalFubini d X).inv.f n ≫ c.totalπ _ n q i ≫ d.totalπ (col X i) q r j =
    (c.prod d).totalπ X n r ⟨i,j⟩ := by
  rw [← proj_eq _ _ _ _ _ _ _ _ hq]
  exact termInv_proj ..

@[reassoc] lemma totalFubini_naturality {X Y : ChDiagram (CellProd I J) C} (a : X ⟶ Y) :
    c.totalMap (d.colTotalMap a) ≫ (c.totalFubini d Y).hom =
    (c.totalFubini d X).hom ≫ (c.prod d).totalMap a := by
  ext n
  apply totalπ_ext; rintro r ⟨i,j⟩ _
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    Category.assoc, Category.assoc, totalFubini_totalπ _ _ _ _ _ _ _ _ rfl,
    totalMap_totalπ, totalFubini_totalπ_assoc _ _ _ _ _ _ _ _ rfl,
    totalMap_totalπ_assoc]
  rw [show (d.colTotalMap a).app i = d.totalMap (colMap a i) from rfl, totalMap_totalπ]

/-- Fubini for totals, as a natural isomorphism. -/
def totalFubiniNat :
    currying.inverse ⋙ (Functor.whiskeringRight I _ _).obj (d.totalFunctor (C := C)) ⋙
      c.totalFunctor ≅ (c.prod d).totalFunctor :=
  NatIso.ofComponents (c.totalFubini d ·) (fun a => c.totalFubini_naturality d a)

end total

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
