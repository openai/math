module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# An explicit binary biproduct in a preadditive category

It is often useful to have control over the choice of biproduct point and legs. We
provide matrix API for such choices. Convention: `mat` is target-row, source-column:
`mat a b c d` signifies matrix with first row `(a,b)`, second row `(c,d)`.

No ambient instances are required or registered: the parameter is explicit and so
e.g. source and target choices need not agree.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD

variable {C : Type*} [Category C] [Preadditive C]

/-- Binary biproduct data. -/
structure BinSum (X Y : C) extends BinaryBicone X Y where
  total : fst ≫ inl + snd ≫ inr = 𝟙 pt

attribute [simp] BinSum.total

namespace BinSum

variable {A B X Y Z X' Y' : C} (s : BinSum A B)

def isBilimit : s.toBinaryBicone.IsBilimit := isBinaryBilimitOfTotal _ s.total

include s in
lemma hasBinaryBiproduct : HasBinaryBiproduct A B := hasBinaryBiproduct_of_total _ s.total

/-- Column. -/
def lift (f : X ⟶ A) (g : X ⟶ B) : X ⟶ s.pt := f ≫ s.inl + g ≫ s.inr

/-- Row. -/
def desc (f : A ⟶ X) (g : B ⟶ X) : s.pt ⟶ X := s.fst ≫ f + s.snd ≫ g

@[reassoc (attr := simp)]
lemma lift_fst (f : X ⟶ A) (g : X ⟶ B) : s.lift f g ≫ s.fst = f := by simp [lift]

@[reassoc (attr := simp)]
lemma lift_snd (f : X ⟶ A) (g : X ⟶ B) : s.lift f g ≫ s.snd = g := by simp [lift]

@[reassoc (attr := simp)]
lemma inl_desc (f : A ⟶ X) (g : B ⟶ X) : s.inl ≫ s.desc f g = f := by simp [desc]

@[reassoc (attr := simp)]
lemma inr_desc (f : A ⟶ X) (g : B ⟶ X) : s.inr ≫ s.desc f g = g := by simp [desc]

@[simp]
lemma lift_fst_snd (f : X ⟶ s.pt) : s.lift (f ≫ s.fst) (f ≫ s.snd) = f := by
  simp [lift, ← Preadditive.comp_add]

@[simp]
lemma desc_inl_inr (f : s.pt ⟶ X) : s.desc (s.inl ≫ f) (s.inr ≫ f) = f := by
  simp [desc, ← Category.assoc, ← Preadditive.add_comp]

lemma hom_ext {f g : X ⟶ s.pt}
    (hf : f ≫ s.fst = g ≫ s.fst) (hs : f ≫ s.snd = g ≫ s.snd) : f = g := by
  rw [← s.lift_fst_snd f, hf, hs, lift_fst_snd]

lemma hom_ext' {f g : s.pt ⟶ X}
    (hl : s.inl ≫ f = s.inl ≫ g) (hr : s.inr ≫ f = s.inr ≫ g) : f = g := by
  rw [← s.desc_inl_inr f, hl, hr, desc_inl_inr]

@[reassoc (attr := simp)]
lemma lift_desc (f : X ⟶ A) (g : X ⟶ B) (a : A ⟶ Y) (b : B ⟶ Y) :
    s.lift f g ≫ s.desc a b = f ≫ a + g ≫ b := by simp [lift]

@[reassoc]
lemma comp_lift (f : X ⟶ A) (g : X ⟶ B) (h : Y ⟶ X) :
    h ≫ s.lift f g = s.lift (h ≫ f) (h ≫ g) := by
  apply s.hom_ext <;> simp

@[reassoc]
lemma desc_comp (f : A ⟶ X) (g : B ⟶ X) (h : X ⟶ Y) :
    s.desc f g ≫ h = s.desc (f ≫ h) (g ≫ h) := by
  apply s.hom_ext' <;> simp

@[simp] lemma lift_id : s.lift s.fst s.snd = 𝟙 s.pt := s.total

@[simp] lemma desc_id : s.desc s.inl s.inr = 𝟙 s.pt := s.total

@[simp] lemma lift_left (f : X ⟶ A) : s.lift f 0 = f ≫ s.inl := by simp [lift]

@[simp] lemma lift_right (g : X ⟶ B) : s.lift 0 g = g ≫ s.inr := by simp [lift]

@[simp] lemma desc_left (f : A ⟶ X) : s.desc f 0 = s.fst ≫ f := by simp [desc]

@[simp] lemma desc_right (g : B ⟶ X) : s.desc 0 g = s.snd ≫ g := by simp [desc]

variable (t : BinSum X Y) (u : BinSum X' Y')

section Matrix

variable (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y)

/-- Matrix in row-major order. -/
def mat : s.pt ⟶ t.pt := t.lift (s.desc a b) (s.desc c d)

@[reassoc (attr := simp)]
lemma mat_fst : s.mat t a b c d ≫ t.fst = s.desc a b := by simp [mat]

@[reassoc (attr := simp)]
lemma mat_snd : s.mat t a b c d ≫ t.snd = s.desc c d := by simp [mat]

@[reassoc (attr := simp)]
lemma inl_mat : s.inl ≫ s.mat t a b c d = t.lift a c := by
  apply t.hom_ext <;> simp

@[reassoc (attr := simp)]
lemma inr_mat : s.inr ≫ s.mat t a b c d = t.lift b d := by
  apply t.hom_ext <;> simp

lemma mat' : s.mat t a b c d = s.desc (t.lift a c) (t.lift b d) := by
  apply s.hom_ext' <;> simp

@[simp] lemma mat_zero : s.mat t 0 0 0 0 = 0 := by simp [mat]

@[simp] lemma mat_id : s.mat s (𝟙 _) 0 0 (𝟙 _) = 𝟙 _ := by simp [mat]

@[reassoc]
lemma lift_mat (f : Z ⟶ A) (g : Z ⟶ B) :
    s.lift f g ≫ s.mat t a b c d = t.lift (f ≫ a + g ≫ b) (f ≫ c + g ≫ d) := by
  apply t.hom_ext <;> simp

@[reassoc]
lemma mat_desc (f : X ⟶ Z) (g : Y ⟶ Z) :
    s.mat t a b c d ≫ t.desc f g = s.desc (a ≫ f + c ≫ g) (b ≫ f + d ≫ g) := by
  apply s.hom_ext' <;> simp

@[reassoc]
lemma mat_mat (a' : X ⟶ X') (b' : Y ⟶ X') (c' : X ⟶ Y') (d' : Y ⟶ Y') :
    s.mat t a b c d ≫ t.mat u a' b' c' d' =
      s.mat u (a ≫ a' + c ≫ b') (b ≫ a' + d ≫ b') (a ≫ c' + c ≫ d') (b ≫ c' + d ≫ d') := by
  apply s.hom_ext' <;> simp [lift_mat]

@[simp]
lemma mat_eta (f : s.pt ⟶ t.pt) :
    s.mat t (s.inl ≫ f ≫ t.fst) (s.inr ≫ f ≫ t.fst)
      (s.inl ≫ f ≫ t.snd) (s.inr ≫ f ≫ t.snd) = f := by
  simp [mat]

lemma mat_inj (a' b' c' d') :
    s.mat t a b c d = s.mat t a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using s.inl ≫= (h =≫ t.fst)
  · simpa using s.inr ≫= (h =≫ t.fst)
  · simpa using s.inl ≫= (h =≫ t.snd)
  · simpa using s.inr ≫= (h =≫ t.snd)
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

end Matrix

section Map

variable (f : A ⟶ X) (g : B ⟶ Y)

/-- Map graded over two slots. -/
def map : s.pt ⟶ t.pt := s.mat t f 0 0 g

@[simp] lemma map_zero : s.map t 0 0 = 0 := mat_zero ..

@[simp] lemma map_id : s.map s (𝟙 _) (𝟙 _) = 𝟙 _ := mat_id ..

@[reassoc (attr := simp)]
lemma map_fst : s.map t f g ≫ t.fst = s.fst ≫ f := by simp [map]

@[reassoc (attr := simp)]
lemma map_snd : s.map t f g ≫ t.snd = s.snd ≫ g := by simp [map]

@[reassoc (attr := simp)]
lemma inl_map : s.inl ≫ s.map t f g = f ≫ t.inl := by simp [map]

@[reassoc (attr := simp)]
lemma inr_map : s.inr ≫ s.map t f g = g ≫ t.inr := by simp [map]

@[reassoc]
lemma lift_map (a : Z ⟶ A) (b : Z ⟶ B) :
    s.lift a b ≫ s.map t f g = t.lift (a ≫ f) (b ≫ g) := by simp [map, lift_mat]

@[reassoc]
lemma map_desc (a : X ⟶ Z) (b : Y ⟶ Z) :
    s.map t f g ≫ t.desc a b = s.desc (f ≫ a) (g ≫ b) := by simp [map, mat_desc]

@[reassoc]
lemma map_map (f' : X ⟶ X') (g' : Y ⟶ Y') :
    s.map t f g ≫ t.map u f' g' = s.map u (f ≫ f') (g ≫ g') := by simp [map, mat_mat]

@[reassoc]
lemma map_mat (a : X ⟶ X') (b : Y ⟶ X') (c : X ⟶ Y') (d : Y ⟶ Y') :
    s.map t f g ≫ t.mat u a b c d =
      s.mat u (f ≫ a) (g ≫ b) (f ≫ c) (g ≫ d) := by simp [map, mat_mat]

@[reassoc]
lemma mat_map (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    s.mat t a b c d ≫ t.map u f g =
      s.mat u (a ≫ f) (b ≫ f) (c ≫ g) (d ≫ g) := by simp [map, mat_mat]

@[simps]
def mapIso (i : A ≅ X) (j : B ≅ Y) : s.pt ≅ t.pt where
  hom := s.map t i.hom j.hom
  inv := t.map s i.inv j.inv
  hom_inv_id := by simp [map_map]
  inv_hom_id := by simp [map_map]

instance [IsIso f] [IsIso g] : IsIso (s.map t f g) :=
  (s.mapIso t (asIso f) (asIso g)).isIso_hom

lemma map_inj (f' g') : s.map t f g = s.map t f' g' ↔ f = f' ∧ g = g' := by
  simp [map, mat_inj]

/-- Canonical isomorphism between binary sums on the same two objects. -/
@[simps!]
def iso (t : BinSum A B) : s.pt ≅ t.pt := s.mapIso t (.refl _) (.refl _)

end Map

/-! ### Linearity -/

section

variable (a : X ⟶ A) (b : X ⟶ B)

lemma lift_add (a' : X ⟶ A) (b' : X ⟶ B) :
    s.lift (a + a') (b + b') =
      s.lift a b + s.lift a' b' := by
  apply s.hom_ext <;> simp

lemma lift_sub (a' : X ⟶ A) (b' : X ⟶ B) :
    s.lift (a - a') (b - b') =
      s.lift a b - s.lift a' b' := by
  apply s.hom_ext <;> simp

lemma lift_neg :
    s.lift (-a) (-b) = -s.lift a b := by
  apply s.hom_ext <;> simp

lemma lift_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    s.lift (r • a) (r • b) = r • s.lift a b := by
  apply s.hom_ext <;> simp

end

section

variable (a : A ⟶ X) (b : B ⟶ X)

lemma desc_add (a' : A ⟶ X) (b' : B ⟶ X) :
    s.desc (a + a') (b + b') =
      s.desc a b + s.desc a' b' := by
  apply s.hom_ext' <;> simp

lemma desc_sub (a' : A ⟶ X) (b' : B ⟶ X) :
    s.desc (a - a') (b - b') =
      s.desc a b - s.desc a' b' := by
  apply s.hom_ext' <;> simp

lemma desc_neg :
    s.desc (-a) (-b) = -s.desc a b := by
  apply s.hom_ext' <;> simp

lemma desc_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    s.desc (r • a) (r • b) = r • s.desc a b := by
  apply s.hom_ext' <;> simp

end

section

variable (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y)

lemma mat_add (a' : A ⟶ X) (b' : B ⟶ X) (c' : A ⟶ Y) (d' : B ⟶ Y) :
    s.mat t (a + a') (b + b') (c + c') (d + d') =
      s.mat t a b c d + s.mat t a' b' c' d' := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

lemma mat_sub (a' : A ⟶ X) (b' : B ⟶ X) (c' : A ⟶ Y) (d' : B ⟶ Y) :
    s.mat t (a - a') (b - b') (c - c') (d - d') =
      s.mat t a b c d - s.mat t a' b' c' d' := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

lemma mat_neg :
    s.mat t (-a) (-b) (-c) (-d) = -s.mat t a b c d := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

lemma mat_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    s.mat t (r • a) (r • b) (r • c) (r • d) = r • s.mat t a b c d := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

end

section

variable (a : A ⟶ X) (b : B ⟶ Y)

lemma map_add (a' : A ⟶ X) (b' : B ⟶ Y) :
    s.map t (a + a') (b + b') =
      s.map t a b + s.map t a' b' := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

lemma map_sub (a' : A ⟶ X) (b' : B ⟶ Y) :
    s.map t (a - a') (b - b') =
      s.map t a b - s.map t a' b' := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

lemma map_neg :
    s.map t (-a) (-b) = -s.map t a b := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

lemma map_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    s.map t (r • a) (r • b) = r • s.map t a b := by
  apply t.hom_ext <;> apply s.hom_ext' <;> simp

end

/-! ### Additive functors -/

section

variable {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The image binary sum under an additive functor. -/
@[instance_reducible, simps -isSimp]
def image : BinSum (F.obj A) (F.obj B) where
  pt := F.obj s.pt
  fst := F.map s.fst
  snd := F.map s.snd
  inl := F.map s.inl
  inr := F.map s.inr
  inl_fst := by simp [← F.map_comp]
  inl_snd := by simp [← F.map_comp]
  inr_fst := by simp [← F.map_comp]
  inr_snd := by simp [← F.map_comp]
  total := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, s.total, F.map_id]

lemma image_lift (f : X ⟶ A) (g : X ⟶ B) :
    F.map (s.lift f g) = (s.image F).lift (F.map f) (F.map g) := by
  simp [lift, image]

lemma image_desc (f : A ⟶ X) (g : B ⟶ X) :
    F.map (s.desc f g) = (s.image F).desc (F.map f) (F.map g) := by
  simp [desc, image]

lemma image_mat (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y) :
    F.map (s.mat t a b c d) =
      (s.image F).mat (t.image F) (F.map a) (F.map b) (F.map c) (F.map d) := by
  simp [mat, image_lift, image_desc]

lemma image_map (f : A ⟶ X) (g : B ⟶ Y) :
    F.map (s.map t f g) = (s.image F).map (t.image F) (F.map f) (F.map g) := by
  simp [map, image_mat]

lemma image_naturality (G : C ⥤ D) [G.Additive] (α : F ⟶ G) :
    α.app s.pt = (s.image F).map (s.image G) (α.app A) (α.app B) := by
  apply (s.image F).hom_ext'
  · rw [inl_map, image_inl, image_inl, α.naturality]
  · rw [inr_map, image_inr, image_inr, α.naturality]

end

/-! ### Other explicit choices -/

@[instance_reducible, simps -isSimp]
def swap : BinSum B A where
  pt := s.pt
  fst := s.snd
  snd := s.fst
  inl := s.inr
  inr := s.inl
  total := by rw [add_comm]; exact s.total

@[instance_reducible, simps -isSimp]
def changeLegs (a : A ≅ X) (b : B ≅ Y) : BinSum X Y where
  pt := s.pt
  fst := s.fst ≫ a.hom
  snd := s.snd ≫ b.hom
  inl := a.inv ≫ s.inl
  inr := b.inv ≫ s.inr
  total := by simp

@[instance_reducible, simps -isSimp]
def changePt (i : s.pt ≅ X) : BinSum A B where
  pt := X
  fst := i.inv ≫ s.fst
  snd := i.inv ≫ s.snd
  inl := s.inl ≫ i.hom
  inr := s.inr ≫ i.hom
  total := by simpa [-BinSum.total] using i.inv ≫= (s.total =≫ i.hom)

/-- The standard (mathlib) binary biproduct. -/
@[instance_reducible, simps -isSimp]
def std (A B : C) [HasBinaryBiproduct A B] : BinSum A B where
  pt := A ⊞ B
  fst := biprod.fst
  snd := biprod.snd
  inl := biprod.inl
  inr := biprod.inr
  total := biprod.total

lemma std_lift [HasBinaryBiproduct A B] (f : X ⟶ A) (g : X ⟶ B) :
    (std A B).lift f g = biprod.lift f g := biprod.lift_eq.symm

lemma std_desc [HasBinaryBiproduct A B] (f : A ⟶ X) (g : B ⟶ X) :
    (std A B).desc f g = biprod.desc f g := biprod.desc_eq.symm

lemma std_map [HasBinaryBiproduct A B] [HasBinaryBiproduct X Y]
    (f : A ⟶ X) (g : B ⟶ Y) :
    (std A B).map (std X Y) f g = biprod.map f g := by
  apply (std X Y).hom_ext
  · rw [map_fst, std_fst, std_fst, biprod.map_fst]
  · rw [map_snd, std_snd, std_snd, biprod.map_snd]

lemma std_mat [HasBinaryBiproducts C]
    (a : A ⟶ X) (b : B ⟶ X) (c : A ⟶ Y) (d : B ⟶ Y) :
    (std A B).mat (std X Y) a b c d = Biprod.ofComponents a c b d := by
  rw [mat, std_lift, std_desc, std_desc]
  dsimp [std]
  ext <;> simp [Biprod.ofComponents]

end BinSum

end BSD

end
end OAI.NumberTheory.BirchSwinnertonDyer
