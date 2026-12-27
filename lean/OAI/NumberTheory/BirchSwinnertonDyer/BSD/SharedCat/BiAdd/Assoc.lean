module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.BoxBasic

/-!
# Associativity of exterior products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

open CategoryTheory Category Limits Preadditive HomologicalComplex

@[ext]
structure Tri (n : ℤ) where
  i : ℤ
  j : ℤ
  k : ℤ
  sum : i+j+k=n

open Bichain

def triL (n) : Tri n ≃ (Σ t : Ind n, Ind t.1.1) where
  toFun x := ⟨⟨(x.i+x.j,x.k), x.sum⟩, ⟨(x.i,x.j), rfl⟩⟩
  invFun
    | ⟨⟨(m,k), hm⟩, ⟨(i,j), h⟩⟩ => ⟨i,j,k, by change i+j=m at h; rwa [h]⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨m,k⟩, hm⟩, ⟨⟨i,j⟩, h⟩⟩; cases h; rfl

def triR (n) : Tri n ≃ (Σ t : Ind n, Ind t.1.2) where
  toFun x := ⟨⟨(x.i,x.j+x.k), by dsimp; rw [← add_assoc, x.sum]⟩, ⟨(x.j,x.k), rfl⟩⟩
  invFun
    | ⟨⟨(i,s), hs⟩, ⟨(j,k), h⟩⟩ => ⟨i,j,k, by change j+k=s at h; rwa [add_assoc,h]⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨i,s⟩, hs⟩, ⟨⟨j,k⟩, h⟩⟩; cases h; rfl

namespace Assoc

variable {A B C D E J : Type*} [Category* A] [Category* B] [Category* C]
  [Category* D] [Category* E] [Category* J] [Preadditive A] [Preadditive B]
  [Preadditive C] [Preadditive D] [Preadditive E] [Preadditive J]
  [HasFiniteBiproducts D] [HasFiniteBiproducts E] [HasFiniteBiproducts J]
  (F : BiAdd A B D) (G : BiAdd B C E) (H : BiAdd D C J) (K : BiAdd A E J)
  (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ) (Z : CochainComplex C ℤ)
  [CochainLower X] [CochainLower Y] [CochainLower Z]

def partsL (n : ℤ) :
    Parts (fun t : Tri n => H.obj (F.obj (X.X t.i) (Y.X t.j)) (Z.X t.k))
      ((H.box (F.box X Y) Z).X n) :=
  ((H.boxParts _ _ n).nest (fun _ =>
    (F.boxParts _ _ _).map (H.right _))).reindex (triL n)

def partsR (n : ℤ) :
    Parts (fun t : Tri n => K.obj (X.X t.i) (G.obj (Y.X t.j) (Z.X t.k)))
      ((K.box X (G.box Y Z)).X n) :=
  ((K.boxParts _ _ n).nest (fun _ =>
    (G.boxParts _ _ _).map (K.left _))).reindex (triR n)

section
variable (i j k n : ℤ)

def ιL (h : i+j+k=n) :
    H.obj (F.obj (X.X i) (Y.X j)) (Z.X k) ⟶ (H.box (F.box X Y) Z).X n :=
  (partsL F H X Y Z n).ι ⟨i,j,k,h⟩

def ιR (h : i+j+k=n) :
    K.obj (X.X i) (G.obj (Y.X j) (Z.X k)) ⟶ (K.box X (G.box Y Z)).X n :=
  (partsR G K X Y Z n).ι ⟨i,j,k,h⟩

lemma ιL_def (m : ℤ) (h : i+j+k=n) (hm : i+j=m) :
    ιL F H X Y Z i j k n h = H.map (F.boxι X Y i j m hm) (𝟙 _) ≫
      H.boxι _ Z m k n (by omega) := by cases hm; rfl

lemma ιR_def (s : ℤ) (h : i+j+k=n) (hs : j+k=s) :
    ιR G K X Y Z i j k n h = K.map (𝟙 _) (G.boxι Y Z j k s hs) ≫
      K.boxι X _ i s n (by omega) := by cases hs; rfl

@[reassoc]
lemma ιL_d (h : i+j+k=n) :
    ιL F H X Y Z i j k n h ≫ (H.box (F.box X Y) Z).d n (n+1) =
      H.map (F.map (X.d i _) (𝟙 _)) (𝟙 _) ≫
        ιL F H X Y Z (i+1) j k _ (by omega) +
      (i.negOnePow : ℤ) • (H.map (F.map (𝟙 _) (Y.d j _)) (𝟙 _) ≫
        ιL F H X Y Z i (j+1) k _ (by omega)) +
      ((i+j).negOnePow : ℤ) • (H.map (𝟙 _) (Z.d k _) ≫
        ιL F H X Y Z i j (k+1) _ (by omega)) := by
  rw [ιL_def F H X Y Z i j k n _ h rfl, assoc, boxι_d, comp_add, comp_zsmul,
    comp_map_assoc, boxι_d, map_add₁, map_zsmul₁, add_comp, zsmul_comp,
    ιL_def F H X Y Z (i+1) j k _ (i+j+1) _ (by omega),
    ιL_def F H X Y Z i (j+1) k _ (i+j+1) _ (by omega),
    ιL_def F H X Y Z i j (k+1) _ _ _ rfl]
  simp only [comp_map_assoc, comp_id, id_comp]

@[reassoc]
lemma ιR_d (h : i+j+k=n) :
    ιR G K X Y Z i j k n h ≫ (K.box X (G.box Y Z)).d n (n+1) =
      K.map (X.d i _) (𝟙 _) ≫
        ιR G K X Y Z (i+1) j k _ (by omega) +
      (i.negOnePow : ℤ) • (K.map (𝟙 _) (G.map (Y.d j _) (𝟙 _)) ≫
        ιR G K X Y Z i (j+1) k _ (by omega)) +
      ((i+j).negOnePow : ℤ) • (K.map (𝟙 _) (G.map (𝟙 _) (Z.d k _)) ≫
        ιR G K X Y Z i j (k+1) _ (by omega)) := by
  rw [ιR_def G K X Y Z i j k n _ h rfl, assoc, boxι_d, comp_add, comp_zsmul,
    comp_map_assoc, comp_map_assoc, boxι_d, map_add₂, map_zsmul₂, add_comp, zsmul_comp,
    ιR_def G K X Y Z (i+1) j k _ _ _ rfl,
    ιR_def G K X Y Z i (j+1) k _ (j+k+1) _ (by omega),
    ιR_def G K X Y Z i j (k+1) _ (j+k+1) _ (by omega)]
  simp only [comp_map_assoc, comp_id, id_comp, smul_add, smul_smul,
    Int.negOnePow_add, Units.val_mul, add_assoc]

end

lemma ιL_ext {n W} {f g : (H.box (F.box X Y) Z).X n ⟶ W}
    (h : ∀ i j k h, ιL F H X Y Z i j k n h ≫ f = ιL F H X Y Z i j k n h ≫ g) :
    f = g := (partsL F H X Y Z n).ι_ext (fun _ => h ..)

variable {F G H K}

section
variable (α : Assoc F G H K)

def termIso (n : ℤ) :
    (H.box (F.box X Y) Z).X n ≅ (K.box X (G.box Y Z)).X n :=
  (partsL F H X Y Z n).diagIso (partsR G K X Y Z n) (fun _ => α.app _ _ _)

@[reassoc]
lemma ιL_term (i j k n h) :
    ιL F H X Y Z i j k n h ≫ (α.termIso X Y Z n).hom =
      (α.app _ _ _).hom ≫ ιR G K X Y Z i j k n h :=
  (partsL F H X Y Z n).ι_diag _ _ ⟨i,j,k,h⟩

/-- Associativity isomorphism. -/
def box :
    H.box (F.box X Y) Z ≅ K.box X (G.box Y Z) :=
  HomologicalComplex.Hom.isoOfComponents (α.termIso X Y Z) (by
    rintro n _ rfl
    refine ιL_ext _ _ _ _ _ (fun i j k h => ?_)
    rw [ιL_term_assoc, ιR_d, ιL_d_assoc, comp_add, comp_add,
      add_comp, add_comp, comp_zsmul, comp_zsmul, zsmul_comp, zsmul_comp]
    simp only [assoc, ιL_term, α.naturality_assoc, ← F.map_id, G.map_id])

@[reassoc]
lemma ιL_box (i j k n h) :
    ιL F H X Y Z i j k n h ≫ (α.box X Y Z).hom.f n =
      (α.app _ _ _).hom ≫ ιR G K X Y Z i j k n h :=
  α.ιL_term ..

end

variable {X Y Z}
  {X' : CochainComplex A ℤ} {Y' : CochainComplex B ℤ} {Z' : CochainComplex C ℤ}
  [CochainLower X'] [CochainLower Y'] [CochainLower Z']
  (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')

@[reassoc]
lemma ιL_map (i j k n h) :
    ιL F H X Y Z i j k n h ≫ (H.boxMap (F.boxMap x y) z).f n =
      H.map (F.map (x.f i) (y.f j)) (z.f k) ≫ ιL F H X' Y' Z' i j k n h := by
  rw [ιL_def F H X Y Z _ _ _ _ _ h rfl, assoc, boxι_map,
    ιL_def F H X' Y' Z' _ _ _ _ _ h rfl]
  simp only [comp_map_assoc, boxι_map, comp_id, id_comp]

@[reassoc]
lemma ιR_map (i j k n h) :
    ιR G K X Y Z i j k n h ≫ (K.boxMap x (G.boxMap y z)).f n =
      K.map (x.f i) (G.map (y.f j) (z.f k)) ≫ ιR G K X' Y' Z' i j k n h := by
  rw [ιR_def G K X Y Z _ _ _ _ _ h rfl, assoc, boxι_map,
    ιR_def G K X' Y' Z' _ _ _ _ _ h rfl]
  simp only [comp_map_assoc, boxι_map, comp_id, id_comp]

@[reassoc]
lemma box_nat (α : Assoc F G H K) :
    H.boxMap (F.boxMap x y) z ≫ (α.box X' Y' Z').hom =
      (α.box X Y Z).hom ≫ K.boxMap x (G.boxMap y z) := by
  ext n
  refine ιL_ext _ _ _ _ _ (fun i j k h => ?_)
  rw [comp_f, comp_f, ιL_map_assoc, ιL_box, α.naturality_assoc, ιL_box_assoc, ιR_map]

end Assoc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
