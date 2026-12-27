module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Exterior product of bounded below complexes
Wrappers around mathlib's `mapBifunctor`, with a small interface for biadditive functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive

namespace BSD.SharedCat.BiAdd

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Preadditive A] [Preadditive B] [Preadditive C] (F : BiAdd A B C)
  (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ)

/-- Underlying bicomplex before totalization. -/
def bic : Bichain C :=
  ((F.toFunctor.mapBifunctorHomologicalComplex _ _).obj X).obj Y

instance [CochainLower X] [CochainLower Y] : (F.bic X Y).Lower := by
  obtain ⟨a,_⟩ := CochainLower.bound (X := X)
  obtain ⟨b,_⟩ := CochainLower.bound (X := Y)
  refine ⟨⟨a,b,fun i j h ↦ ?_⟩⟩
  change IsZero (F.obj (X.X i) (Y.X j))
  rcases h with h|h
  · exact F.isZero₁ (X.isZero_of_isStrictlyGE a i) _
  · exact F.isZero₂ _ (Y.isZero_of_isStrictlyGE b j)

instance [CochainUpper X] [CochainUpper Y] : (F.bic X Y).Upper := by
  obtain ⟨a,_⟩ := CochainUpper.bound (X := X)
  obtain ⟨b,_⟩ := CochainUpper.bound (X := Y)
  refine ⟨⟨a,b,fun i j h ↦ ?_⟩⟩
  change IsZero (F.obj (X.X i) (Y.X j))
  rcases h with h|h
  · exact F.isZero₁ (X.isZero_of_isStrictlyLE a i) _
  · exact F.isZero₂ _ (Y.isZero_of_isStrictlyLE b j)

variable [HasFiniteBiproducts C] [CochainLower X] [CochainLower Y]

/-- Exterior product. -/
def box : CochainComplex C ℤ := (F.bic X Y).tot

instance : CochainLower (F.box X Y) := by unfold box; infer_instance
instance [CochainUpper X] [CochainUpper Y] : CochainUpper (F.box X Y) := by
  unfold box; infer_instance

section
variable (i j n : ℤ) (h : i+j=n)

def boxι (h : i+j=n) : F.obj (X.X i) (Y.X j) ⟶ (F.box X Y).X n := (F.bic X Y).ι _ _ _ h

def boxπ (h : i+j=n) : (F.box X Y).X n ⟶ F.obj (X.X i) (Y.X j) := (F.bic X Y).π _ _ _ h

@[reassoc (attr := simp)]
lemma boxι_π : F.boxι X Y i j n h ≫ F.boxπ X Y i j n h = 𝟙 _ :=
  (F.bic X Y).ι_π _ _ _ h

@[reassoc]
lemma boxι_π_ne {i' j'} (h' : i'+j'=n) (hne : i ≠ i') :
    F.boxι X Y i j n h ≫ F.boxπ X Y i' j' n h' = 0 :=
  (F.bic X Y).ι_π_ne _ _ _ h h' hne

@[reassoc]
lemma boxι_d' {i' j' m} (hi : i+1=i') (hj : j+1=j') (hm : n+1=m) :
    F.boxι X Y i j n h ≫ (F.box X Y).d n m =
      F.map (X.d i i') (𝟙 _) ≫ F.boxι X Y i' j m (by omega) +
      (i.negOnePow : ℤ) • (F.map (𝟙 _) (Y.d j j') ≫ F.boxι X Y i j' m (by omega)) :=
  (F.bic X Y).ι_d' _ _ _ h hi hj hm

@[reassoc]
lemma boxι_d :
    F.boxι X Y i j n h ≫ (F.box X Y).d n (n+1) =
      F.map (X.d i (i+1)) (𝟙 _) ≫ F.boxι X Y (i+1) j (n+1) (by omega) +
      (i.negOnePow : ℤ) • (F.map (𝟙 _) (Y.d j (j+1)) ≫ F.boxι X Y i (j+1) (n+1) (by omega)) :=
  F.boxι_d' _ _ _ _ _ h rfl rfl rfl

@[reassoc]
lemma d_boxπ' {i' j' m} (hi : i'+1=i) (hj : j'+1=j) (hm : m+1=n) :
    (F.box X Y).d m n ≫ F.boxπ X Y i j n h =
      F.boxπ X Y i' j m (by omega) ≫ F.map (X.d i' i) (𝟙 _) +
      (i.negOnePow : ℤ) • (F.boxπ X Y i j' m (by omega) ≫ F.map (𝟙 _) (Y.d j' j)) :=
  (F.bic X Y).d_π' _ _ _ h hi hj hm

end

def boxParts (n : ℤ) :
    Parts (fun x : Bichain.Ind n ↦ F.obj (X.X x.1.1) (Y.X x.1.2)) ((F.box X Y).X n) :=
  (F.bic X Y).parts n

@[simp]
lemma boxParts_ι (n) (x) : (F.boxParts X Y n).ι x = F.boxι X Y _ _ n x.2 := rfl

@[simp]
lemma boxParts_π (n) (x) : (F.boxParts X Y n).π x = F.boxπ X Y _ _ n x.2 := rfl

lemma boxι_ext {n Z} {f g : (F.box X Y).X n ⟶ Z}
    (h : ∀ i j h, F.boxι X Y i j n h ≫ f = F.boxι X Y i j n h ≫ g) : f=g :=
  (F.boxParts X Y n).ι_ext (fun _ ↦ h ..)

lemma boxπ_ext {n Z} {f g : Z ⟶ (F.box X Y).X n}
    (h : ∀ i j h, f ≫ F.boxπ X Y i j n h = g ≫ F.boxπ X Y i j n h) : f=g :=
  (F.boxParts X Y n).π_ext (fun _ ↦ h ..)

variable {X Y} {X' X'' : CochainComplex A ℤ} {Y' Y'' : CochainComplex B ℤ}

omit [HasFiniteBiproducts C] [CochainLower X] [CochainLower Y] in
def bicMap (f : X ⟶ X') (g : Y ⟶ Y') : F.bic X Y ⟶ F.bic X' Y' :=
  ((F.toFunctor.mapBifunctorHomologicalComplex _ _).map f).app Y ≫
    ((F.toFunctor.mapBifunctorHomologicalComplex _ _).obj X').map g

omit [HasFiniteBiproducts C] [CochainLower X] [CochainLower Y] in
lemma bicMap_f_f (f : X ⟶ X') (g : Y ⟶ Y') (i j) :
    ((F.bicMap f g).f i).f j = F.map (f.f i) (g.f j) := by
  change F.map (f.f i) (𝟙 _) ≫ F.map (𝟙 _) (g.f j) = F.map (f.f i) (g.f j)
  simp [comp_map]

variable [CochainLower X'] [CochainLower Y'] [CochainLower X''] [CochainLower Y'']

def boxMap (f : X ⟶ X') (g : Y ⟶ Y') : F.box X Y ⟶ F.box X' Y' :=
  Bichain.map (F.bicMap f g)

@[reassoc (attr := simp)]
lemma boxι_map (f : X ⟶ X') (g : Y ⟶ Y') (i j n h) :
    F.boxι X Y i j n h ≫ (F.boxMap f g).f n =
      F.map (f.f i) (g.f j) ≫ F.boxι X' Y' i j n h := by
  rw [← bicMap_f_f]
  exact Bichain.ι_map _ _ _ _ h

@[reassoc]
lemma map_boxπ (f : X ⟶ X') (g : Y ⟶ Y') (i j n h) :
    (F.boxMap f g).f n ≫ F.boxπ X' Y' i j n h =
      F.boxπ X Y i j n h ≫ F.map (f.f i) (g.f j) := by
  rw [← bicMap_f_f]
  exact Bichain.map_π _ _ _ _ h

@[simp]
lemma boxMap_id : F.boxMap (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  ext
  apply boxι_ext
  simp

@[reassoc]
lemma comp_boxMap (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    F.boxMap f g ≫ F.boxMap f' g' = F.boxMap (f ≫ f') (g ≫ g') := by
  ext
  apply boxι_ext
  simp [map_comp]

@[simps]
def boxIso (f : X ≅ X') (g : Y ≅ Y') : F.box X Y ≅ F.box X' Y' where
  hom := F.boxMap f.hom g.hom
  inv := F.boxMap f.inv g.inv
  hom_inv_id := by simp [comp_boxMap]
  inv_hom_id := by simp [comp_boxMap]

lemma has (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ)
    [CochainLower X] [CochainLower Y] :
    HomologicalComplex.HasMapBifunctor X Y F.toFunctor (.up ℤ) := by
  change (F.bic X Y).HasTotal _
  infer_instance

def boxHomotopy {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (hf : Homotopy f f') (hg : Homotopy g g') :
    Homotopy (F.boxMap f g) (F.boxMap f' g') :=
  have _h := has F X Y
  have := has F X' Y'
  (HomologicalComplex.mapBifunctorMapHomotopy₁ hf g F.toFunctor (.up ℤ)).trans
    (HomologicalComplex.mapBifunctorMapHomotopy₂ f' hg F.toFunctor (.up ℤ))
end BSD.SharedCat.BiAdd

end OAI.NumberTheory.BirchSwinnertonDyer
