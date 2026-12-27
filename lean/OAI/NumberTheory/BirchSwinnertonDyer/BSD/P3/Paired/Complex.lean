module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair
public import Mathlib.Algebra.Homology.Linear

/-! # Passing to ordinary cochain complexes -/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD.P3.Paired

variable {C : Type*} [Category C] [Preadditive C]
  {I : Type*} [AddCommGroup I] [One I] {R S T : I → C}
  {D : Type*} [Category D] [Preadditive D]

namespace Blocks

variable (x : Blocks R) (hx : IsDiff x) (s : Sums R)

open Classical in
/-- Assemble a cochain complex with explicit choice of sums. -/
@[instance_reducible]
def complex' (x : Blocks R) (hx : IsDiff x) (s : Sums R) : CochainComplex C I :=
  CochainComplex.of (fun j ↦ (s j).pt) (x.d s) (hx.d_sq s)

@[simp]
lemma complex'_X (j : I) : (x.complex' hx s).X j = (s j).pt := rfl

@[simp]
lemma complex'_d (j : I) : (x.complex' hx s).d j (j + 1) = x.d s j := by
  classical
  exact CochainComplex.of_d (fun j ↦ (s j).pt) (x.d s) j

variable [HasBinaryBiproducts C]

@[instance_reducible]
def complex (x : Blocks R) (hx : IsDiff x) : CochainComplex C I :=
  x.complex' hx (std R)

@[simp]
lemma complex_X (j : I) : (x.complex hx).X j = (R (j - 1) ⊞ R j) := rfl

@[simp]
lemma complex_d (j : I) : (x.complex hx).d j (j + 1) = x.d (std R) j :=
  complex'_d ..

end Blocks

namespace Pair

variable (X : Pair C I) (s : Sums X.R)

@[instance_reducible]
def complex' (X : Pair C I) (s : Sums X.R) : CochainComplex C I :=
  X.blocks.complex' X.isDiff s

@[simp]
lemma complex'_X (j : I) : (X.complex' s).X j = (s j).pt := rfl

@[simp]
lemma complex'_d (j : I) : (X.complex' s).d j (j + 1) = X.blocks.d s j :=
  Blocks.complex'_d ..

section
variable {X Y Z : Pair C I} (s : Sums X.R) (t : Sums Y.R) (u : Sums Z.R)

def complexMap' (f : X ⟶ Y) : X.complex' s ⟶ Y.complex' t :=
  CochainComplex.ofHom (fun j ↦ (s j).map (t j) (f.f (j - 1)) (f.f j)) <|
    fun j ↦ by rw [complex'_d, complex'_d]; exact f.comm.d ..

@[simp]
lemma complexMap'_f (f : X ⟶ Y) (j : I) :
    (complexMap' s t f).f j = (s j).map (t j) (f.f (j - 1)) (f.f j) := rfl

@[simp] lemma complexMap'_id : complexMap' s s (𝟙 X) = 𝟙 _ := by ext; simp

@[reassoc]
lemma complexMap'_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    complexMap' s t f ≫ complexMap' t u g = complexMap' s u (f ≫ g) := by
  ext; simp [BinSum.map_map]

lemma complexMap'_injective : Function.Injective (complexMap' s t) := by
  intro f g h
  ext j
  exact ((s j).map_inj (t j) _ _ _ _).mp (congrArg (fun h ↦ h.f j) h) |>.2

@[simps]
def complexMapIso' (e : X ≅ Y) : X.complex' s ≅ Y.complex' t where
  hom := complexMap' s t e.hom
  inv := complexMap' t s e.inv
  hom_inv_id := by simp [complexMap'_comp]
  inv_hom_id := by simp [complexMap'_comp]

instance (f : X ⟶ Y) [IsIso f] : IsIso (complexMap' s t f) :=
  (complexMapIso' s t (asIso f)).isIso_hom

end

/-- Compare two choices of binary sums. -/
def changeSums (t : Sums X.R) : X.complex' s ≅ X.complex' t :=
  complexMapIso' s t (Iso.refl _)

@[simp] lemma changeSums_hom (t : Sums X.R) :
    (X.changeSums s t).hom = complexMap' s t (𝟙 X) := rfl

@[simp] lemma changeSums_inv (t : Sums X.R) :
    (X.changeSums s t).inv = complexMap' t s (𝟙 X) := rfl

variable {K : Type*} [Semiring K] [Linear K C]

section
variable (s : ∀ X : Pair C I, Sums X.R)

/-- Assemble cochain complexes with any explicit choice of sums. -/
@[instance_reducible]
def complexFunctor' : Pair C I ⥤ CochainComplex C I where
  obj X := X.complex' (s X)
  map := complexMap' (s _) (s _)
  map_id _ := complexMap'_id _
  map_comp _ _ := (complexMap'_comp ..).symm

@[simp]
lemma complexFunctor'_obj (X : Pair C I) :
    (complexFunctor' s).obj X = X.complex' (s X) := rfl

@[simp]
lemma complexFunctor'_map_f {X Y : Pair C I} (f : X ⟶ Y) (j : I) :
    ((complexFunctor' s).map f).f j = (s X j).map (s Y j) (f.f (j - 1)) (f.f j) := rfl

instance : (complexFunctor' s).Faithful where
  map_injective h := complexMap'_injective (s _) (s _) h

instance : (complexFunctor' s).Additive where
  map_add := by intros; ext; simp [BinSum.map_add]

instance : Functor.Linear K (complexFunctor' s) where
  map_smul := by intros; ext; simp [BinSum.map_smul]

end

section
variable (F : C ⥤ D) [F.Additive]

variable (t : Sums (X.map F).R)

/-- Mapping the blocks has the same effect as mapping the complex. -/
def complexCompare' :
    (F.mapHomologicalComplex _).obj (X.complex' s) ≅ (X.map F).complex' t :=
  HomologicalComplex.Hom.isoOfComponents (fun j ↦ ((s j).image F).iso (t j)) <| by
    intro i j h
    change i + 1 = j at h
    subst j
    simpa [Blocks.map_d] using!
      (Inter.id (X.blocks.map F)).d (fun j ↦ (s j).image F) t i

@[simp]
lemma complexCompare'_hom_f (j : I) :
    (X.complexCompare' s F t).hom.f j = ((s j).image F).map (t j) (𝟙 _) (𝟙 _) := rfl

@[simp]
lemma complexCompare'_inv_f (j : I) :
    (X.complexCompare' s F t).inv.f j = (t j).map ((s j).image F) (𝟙 _) (𝟙 _) := rfl

@[reassoc]
lemma complexCompare'_naturality {X Y : Pair C I}
    (s : Sums X.R) (t : Sums Y.R) (s' : Sums (X.map F).R) (t' : Sums (Y.map F).R)
    (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map (complexMap' s t f) ≫ (Y.complexCompare' t F t').hom =
      (X.complexCompare' s F s').hom ≫ complexMap' s' t' (mapHom F f) := by
  ext j
  simp [BinSum.image_map]
  erw [BinSum.map_map, BinSum.map_map]
  simp

end

/-! ### Standard sums -/

variable [HasBinaryBiproducts C]

@[instance_reducible]
def complex : CochainComplex C I := X.complex' (std X.R)

@[simp] lemma complex_X (j : I) : X.complex.X j = (X.R (j - 1) ⊞ X.R j) := rfl

@[simp] lemma complex_d (j : I) :
    X.complex.d j (j + 1) = X.blocks.d (std X.R) j := complex'_d ..

variable (C I) in
@[instance_reducible]
def complexFunctor : Pair C I ⥤ CochainComplex C I :=
  complexFunctor' (fun X ↦ std X.R)

@[simp] lemma complexFunctor_obj : (complexFunctor C I).obj X = X.complex := rfl

@[simp]
lemma complexFunctor_map_f {X Y : Pair C I} (f : X ⟶ Y) (j : I) :
    ((complexFunctor C I).map f).f j = biprod.map (f.f (j - 1)) (f.f j) :=
  BinSum.std_map ..

instance : (complexFunctor C I).Faithful := by unfold complexFunctor; infer_instance
instance : (complexFunctor C I).Additive := by unfold complexFunctor; infer_instance
instance : Functor.Linear K (complexFunctor C I) := by unfold complexFunctor; infer_instance

variable (F : C ⥤ D) [F.Additive] [HasBinaryBiproducts D]

variable (I) in
def complexCompare :
    complexFunctor C I ⋙ F.mapHomologicalComplex _ ≅ mapFunctor I F ⋙ complexFunctor D I :=
  NatIso.ofComponents
    (fun X ↦ X.complexCompare' (std X.R) F (std (X.map F).R))
    (fun _ ↦ complexCompare'_naturality ..)

@[simp]
lemma complexCompare_hom_app_f (j : I) :
    ((complexCompare I F).hom.app X).f j =
      biprod.lift (F.map (biprod.fst : X.R (j - 1) ⊞ X.R j ⟶ _)) (F.map biprod.snd) := by
  change ((std X.R j).image F).map (BinSum.std ..) (𝟙 _) (𝟙 _) = _
  simp [BinSum.map, BinSum.mat, BinSum.std_lift]
  rfl

@[simp]
lemma complexCompare_inv_app_f (j : I) :
    ((complexCompare I F).inv.app X).f j =
      biprod.desc (F.map (biprod.inl : _ ⟶ X.R (j - 1) ⊞ X.R j)) (F.map biprod.inr) := by
  change (BinSum.std ..).map ((std X.R j).image F) (𝟙 _) (𝟙 _) = _
  simp [BinSum.map, BinSum.mat', BinSum.std_desc]
  rfl

end Pair

end BSD.P3.Paired

end
end OAI.NumberTheory.BirchSwinnertonDyer
