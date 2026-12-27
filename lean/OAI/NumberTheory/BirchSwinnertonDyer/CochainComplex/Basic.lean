module
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Explicit cochain mapping fiber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
open _root_.CochainComplex

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
variable {X Y : CochainComplex C ℤ}

variable (φ : X ⟶ Y)

namespace mappingFiber.Raw

/-- The second projection, adjusting the target degree via `h`. -/
def snd (i j : ℤ) (h : j + 1 = i) :
    X.X i ⊞ Y.X (i - 1) ⟶ Y.X j :=
  biprod.snd ≫ eqToHom (congrArg Y.X (by omega))

/-- Single-step fiber differential. -/
def D (i : ℤ) : X.X i ⊞ Y.X (i - 1) ⟶ X.X (i + 1) ⊞ Y.X (i + 1 - 1) :=
  biprod.lift (biprod.fst ≫ X.d _ _)
    ((biprod.fst ≫ φ.f i - biprod.snd ≫ Y.d (i - 1) i) ≫
      eqToHom (congrArg Y.X (by omega)))

@[reassoc]
lemma D_fst (i : ℤ) : D φ i ≫ biprod.fst = biprod.fst ≫ X.d _ _ :=
  biprod.lift_fst _ _

@[reassoc]
lemma D_snd (i j : ℤ) (h : j + 1 = i) :
    D φ i ≫ snd (X := X) (Y := Y) (i + 1) i rfl =
      biprod.fst ≫ φ.f i - snd (X := X) (Y := Y) i j h ≫ Y.d j i := by
  obtain rfl : j = i - 1 := by omega
  simp [D, snd]

lemma ext {i : ℤ} (j : ℤ) (h : j + 1 = i) {Z : C}
    {f g : Z ⟶ X.X i ⊞ Y.X (i - 1)}
    (h₁ : f ≫ biprod.fst = g ≫ biprod.fst)
    (h₂ : f ≫ snd (X := X) (Y := Y) i j h = g ≫ snd (X := X) (Y := Y) i j h) :
    f = g := by
  obtain rfl : j = i - 1 := by omega
  exact biprod.hom_ext _ _ h₁ (by simpa [snd] using h₂)

lemma square (i : ℤ) : D φ i ≫ D φ (i + 1) = 0 := by
  apply ext (i + 1) rfl
  · simp [D_fst, D_fst_assoc]
  · rw [Category.assoc, D_snd φ (i + 1) i rfl, Preadditive.comp_sub, D_fst_assoc,
      D_snd_assoc φ i (i - 1) (by omega)]
    simp

end mappingFiber.Raw

open mappingFiber.Raw in
/-- The mapping fiber of a cochain map, with terms
`X^i ⊞ Y^(i - 1)` and differential `(x,y) ↦ (dx, φx-dy)`. -/
def mappingFiber : CochainComplex C ℤ :=
  CochainComplex.of _ (D φ) (square φ)

namespace mappingFiber

/-- Splitting the term in degree `i`, adjusting the predecessor degree via `h`. -/
def iso (i j : ℤ) (h : j + 1 = i) :
    (mappingFiber φ).X i ≅ X.X i ⊞ Y.X j :=
  eqToIso (congrArg (fun j => X.X i ⊞ Y.X j) (show i - 1 = j by omega))

/-- First projection in degree `i`. -/
def fst (i : ℤ) : (mappingFiber φ).X i ⟶ X.X i :=
  biprod.fst

/-- Second projection from degree `i`, adjusting predecessor degree via `h`. -/
def snd (i j : ℤ) (h : j + 1 = i) : (mappingFiber φ).X i ⟶ Y.X j :=
  Raw.snd (X := X) (Y := Y) i j h

/-- First inclusion in degree `i`. -/
def inl (i : ℤ) : X.X i ⟶ (mappingFiber φ).X i :=
  biprod.inl

/-- Second inclusion in degree `i`, adjusting predecessor degree via `h`. -/
def inr (i j : ℤ) (h : j + 1 = i) : Y.X j ⟶ (mappingFiber φ).X i :=
  eqToHom (congrArg Y.X (show j = i - 1 by omega)) ≫ biprod.inr

section
variable (i j : ℤ) (h : j + 1 = i)

@[reassoc (attr := simp)]
lemma iso_hom_fst : (iso φ i j h).hom ≫ biprod.fst = fst φ i := by
  obtain rfl : j = i - 1 := by omega
  exact Category.id_comp _

@[reassoc (attr := simp)]
lemma inl_iso_inv : biprod.inl ≫ (iso φ i j h).inv = inl φ i := by
  obtain rfl : j = i - 1 := by omega
  exact Category.comp_id _

@[reassoc (attr := simp)]
lemma iso_hom_snd : (iso φ i j h).hom ≫ biprod.snd = snd φ i j h := by
  obtain rfl : j = i - 1 := by omega
  exact (Category.id_comp (@biprod.snd _ _ _ (X.X i) (Y.X _) _)).trans (Category.comp_id _).symm

@[reassoc (attr := simp)]
lemma inr_iso_inv : biprod.inr ≫ (iso φ i j h).inv = inr φ i j h := by
  obtain rfl : j = i - 1 := by omega
  exact (Category.comp_id (@biprod.inr _ _ _ (X.X i) (Y.X _) _)).trans (Category.id_comp _).symm

@[reassoc (attr := simp)]
lemma inl_fst : inl φ i ≫ fst φ i = 𝟙 _ := biprod.inl_fst

@[reassoc (attr := simp)]
lemma inl_snd : inl φ i ≫ snd φ i j h = 0 := by
  rw [← iso_hom_snd, ← inl_iso_inv φ i j h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd]

@[reassoc (attr := simp)]
lemma inr_fst : inr φ i j h ≫ fst φ i = 0 := by
  rw [← iso_hom_fst φ i j h, ← inr_iso_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_fst]

@[reassoc (attr := simp)]
lemma inr_snd : inr φ i j h ≫ snd φ i j h = 𝟙 _ := by
  rw [← iso_hom_snd, ← inr_iso_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]

end

lemma hom_ext {i : ℤ} (j : ℤ) (h : j + 1 = i) {Z : C}
    {f g : Z ⟶ (mappingFiber φ).X i}
    (h₁ : f ≫ fst φ i = g ≫ fst φ i)
    (h₂ : f ≫ snd φ i j h = g ≫ snd φ i j h) : f = g :=
  Raw.ext j h h₁ h₂

@[reassoc]
lemma total (i j : ℤ) (h : j + 1 = i) :
    fst φ i ≫ inl φ i + snd φ i j h ≫ inr φ i j h = 𝟙 _ := by
  apply hom_ext φ j h <;> simp

lemma hom_ext' {i : ℤ} (j : ℤ) (h : j + 1 = i) {Z : C}
    {f g : (mappingFiber φ).X i ⟶ Z}
    (h₁ : inl φ i ≫ f = inl φ i ≫ g)
    (h₂ : inr φ i j h ≫ f = inr φ i j h ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← total φ i j h]
  simp only [Preadditive.add_comp, Category.assoc, h₁, h₂]

section
variable {Z : C} (i j : ℤ) (h : j + 1 = i) (a : Z ⟶ X.X i) (b : Z ⟶ Y.X j)

/-- Constructor into the term of a fiber. -/
def liftX : Z ⟶ (mappingFiber φ).X i :=
  a ≫ inl φ i + b ≫ inr φ i j h

@[reassoc (attr := simp)]
lemma liftX_fst : liftX φ i j h a b ≫ fst φ i = a := by simp [liftX]

@[reassoc (attr := simp)]
lemma liftX_snd : liftX φ i j h a b ≫ snd φ i j h = b := by simp [liftX]

end

section
variable {Z : C} (i j : ℤ) (h : j + 1 = i) (a : X.X i ⟶ Z) (b : Y.X j ⟶ Z)

/-- Constructor out of the term of a fiber. -/
def descX : (mappingFiber φ).X i ⟶ Z :=
  fst φ i ≫ a + snd φ i j h ≫ b

@[reassoc (attr := simp)]
lemma inl_descX : inl φ i ≫ descX φ i j h a b = a := by simp [descX]

@[reassoc (attr := simp)]
lemma inr_descX : inr φ i j h ≫ descX φ i j h a b = b := by simp [descX]

end

@[reassoc (attr := simp)]
lemma d_fst (i k : ℤ) :
    (mappingFiber φ).d i k ≫ fst φ k = fst φ i ≫ X.d i k := by
  by_cases h : i + 1 = k
  · subst k
    rw [show (mappingFiber φ).d i (i + 1) = Raw.D φ i from of_d _ (Raw.D φ) i]
    exact Raw.D_fst φ i
  · rw [X.shape i k h, (mappingFiber φ).shape i k h]
    simp

@[reassoc]
lemma d_snd (i k j : ℤ) (h : i + 1 = k) (h' : j + 1 = i) :
    (mappingFiber φ).d i k ≫ snd φ k i h =
      fst φ i ≫ φ.f i - snd φ i j h' ≫ Y.d j i := by
  subst k
  rw [show (mappingFiber φ).d i (i + 1) = Raw.D φ i from of_d _ (Raw.D φ) i]
  exact Raw.D_snd φ i j h'

@[reassoc]
lemma inl_d (i k : ℤ) (h : i + 1 = k) :
    inl φ i ≫ (mappingFiber φ).d i k =
      X.d i k ≫ inl φ k + φ.f i ≫ inr φ k i h := by
  apply hom_ext φ i h
  · simp
  · simp [d_snd φ i k (i - 1) h (by omega)]

@[reassoc]
lemma inr_d (i k j : ℤ) (h : i + 1 = k) (h' : j + 1 = i) :
    inr φ i j h' ≫ (mappingFiber φ).d i k =
      -(Y.d j i ≫ inr φ k i h) := by
  apply hom_ext φ i h
  · simp
  · simp [d_snd φ i k j h h']

/-- The chain projection. -/
def π : mappingFiber φ ⟶ X where
  f := fst φ
  comm' i k _ := (d_fst φ i k).symm

@[simp] lemma π_f (i : ℤ) : (π φ).f i = fst φ i := rfl

section lift
variable {T : CochainComplex C ℤ}
variable (a : T ⟶ X) (b : ∀ (i j : ℤ), j + 1 = i → (T.X i ⟶ Y.X j))

/-- Degree component used to construct `lift`. -/
def liftComp (i : ℤ) : T.X i ⟶ (mappingFiber φ).X i :=
  liftX φ i (i - 1) (by omega) (a.f i) (b i (i - 1) (by omega))

@[reassoc] lemma liftComp_fst (i : ℤ) :
    liftComp φ a b i ≫ fst φ i = a.f i := by simp [liftComp]

@[reassoc] lemma liftComp_snd (i j : ℤ) (h : j + 1 = i) :
    liftComp φ a b i ≫ snd φ i j h = b i j h := by
  obtain rfl : j = i - 1 := by omega
  simp [liftComp]

variable (hab : ∀ (i k j : ℤ) (h : i + 1 = k) (h' : j + 1 = i),
    a.f i ≫ φ.f i = T.d i k ≫ b k i h + b i j h' ≫ Y.d j i)

/-- Constructor of a chain morphism to the fiber, from a morphism and a nullhomotopy. -/
def lift : T ⟶ mappingFiber φ where
  f := liftComp φ a b
  comm' i k h := by
    change i + 1 = k at h
    have h' : (i - 1)+1 = i := by omega
    apply hom_ext φ i h
    · simp [liftComp_fst, liftComp_fst_assoc]
    · rw [Category.assoc, d_snd φ i k _ h h', Preadditive.comp_sub,
        liftComp_fst_assoc, liftComp_snd_assoc, hab i k _ h h', add_sub_cancel_right,
        Category.assoc, liftComp_snd]

@[reassoc (attr := simp)]
lemma lift_f_fst (i : ℤ) : (lift φ a b hab).f i ≫ fst φ i = a.f i :=
  liftComp_fst _ _ _ _

@[reassoc (attr := simp)]
lemma lift_f_snd (i j : ℤ) (h : j + 1 = i) :
    (lift φ a b hab).f i ≫ snd φ i j h = b i j h :=
  liftComp_snd _ _ _ _ _ _

@[reassoc (attr := simp)]
lemma lift_π : lift φ a b hab ≫ π φ = a := by ext; simp

end lift

section desc
variable {T : CochainComplex C ℤ}
variable (a : ∀ i, X.X i ⟶ T.X i)
  (b : ∀ (i j : ℤ), j + 1 = i → (Y.X j ⟶ T.X i))

/-- Degree component used to construct `desc`. -/
def descComp (i : ℤ) : (mappingFiber φ).X i ⟶ T.X i :=
  descX φ i (i - 1) (by omega) (a i) (b i (i - 1) (by omega))

@[reassoc] lemma inl_descComp (i : ℤ) :
    inl φ i ≫ descComp φ a b i = a i := by simp [descComp]

@[reassoc] lemma inr_descComp (i j : ℤ) (h : j + 1 = i) :
    inr φ i j h ≫ descComp φ a b i = b i j h := by
  obtain rfl : j = i - 1 := by omega
  simp [descComp]

variable (hab : ∀ (i k : ℤ) (h : i + 1 = k),
    a i ≫ T.d i k = X.d i k ≫ a k + φ.f i ≫ b k i h)
  (hb : ∀ (i k j : ℤ) (h : i + 1 = k) (h' : j + 1 = i),
    b i j h' ≫ T.d i k = -(Y.d j i ≫ b k i h))

/-- Constructor of a chain morphism out of the fiber. -/
def desc : mappingFiber φ ⟶ T where
  f := descComp φ a b
  comm' i k h := by
    change i + 1 = k at h
    apply hom_ext' φ (i - 1) (by omega)
    · rw [inl_descComp_assoc, hab i k h, inl_d_assoc φ i k h]
      simp [inl_descComp, inr_descComp]
    · rw [inr_descComp_assoc, hb i k _ h, inr_d_assoc φ i k _ h]
      simp [inr_descComp]

@[reassoc (attr := simp)]
lemma inl_desc_f (i : ℤ) : inl φ i ≫ (desc φ a b hab hb).f i = a i :=
  inl_descComp _ _ _ _

@[reassoc (attr := simp)]
lemma inr_desc_f (i j : ℤ) (h : j + 1 = i) :
    inr φ i j h ≫ (desc φ a b hab hb).f i = b i j h :=
  inr_descComp _ _ _ _ _ _

end desc

section map

variable {X' Y' : CochainComplex C ℤ} (ψ : X' ⟶ Y')
  (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b)

/-- The induced map of fibers. -/
def map : mappingFiber φ ⟶ mappingFiber ψ :=
  lift ψ (π φ ≫ a) (fun i j h => snd φ i j h ≫ b.f j) (by
    intro i k j hik hji
    have hh : a.f i ≫ ψ.f i = φ.f i ≫ b.f i := by
      simpa using congrArg (fun f => f.f i) h
    rw [d_snd_assoc φ i k j hik hji]
    simp [hh])

@[reassoc (attr := simp)]
lemma map_f_fst (i : ℤ) :
    (map φ ψ a b h).f i ≫ fst ψ i = fst φ i ≫ a.f i := by
  simp [map]

@[reassoc (attr := simp)]
lemma map_f_snd (i j : ℤ) (hji : j + 1 = i) :
    (map φ ψ a b h).f i ≫ snd ψ i j hji = snd φ i j hji ≫ b.f j := by
  simp [map]

@[reassoc (attr := simp)]
lemma map_π : map φ ψ a b h ≫ π ψ = π φ ≫ a := by
  ext
  simp

@[reassoc] lemma inl_map_f (i : ℤ) :
    inl φ i ≫ (map φ ψ a b h).f i = a.f i ≫ inl ψ i := by
  apply hom_ext ψ (i - 1) (by omega) <;> simp

@[reassoc] lemma inr_map_f (i j : ℤ) (hji : j + 1 = i) :
    inr φ i j hji ≫ (map φ ψ a b h).f i = b.f j ≫ inr ψ i j hji := by
  apply hom_ext ψ j hji <;> simp

@[simp] lemma map_id :
    map φ φ (𝟙 X) (𝟙 Y) (by simp) = 𝟙 _ := by
  ext i
  apply hom_ext φ (i - 1) (by omega) <;> simp

lemma map_comp {X'' Y'' : CochainComplex C ℤ} (ψ' : X'' ⟶ Y'')
    (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') (h' : a' ≫ ψ' = ψ ≫ b') :
    map φ ψ' (a ≫ a') (b ≫ b') (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) =
      map φ ψ a b h ≫ map ψ ψ' a' b' h' := by
  ext i
  apply hom_ext ψ' (i - 1) (by omega) <;> simp

end map

variable (C)

/-- Functorial mapping fiber. -/
def functor : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj f := mappingFiber f.hom
  map x := map _ _ _ _ (Arrow.w x)
  map_id _ := map_id _
  map_comp x y := map_comp _ _ _ _ (Arrow.w x) _ _ _ (Arrow.w y)


variable {C}

lemma functor_obj (f : Arrow (CochainComplex C ℤ)) : (functor C).obj f = mappingFiber f.hom :=
  rfl

lemma functor_map {f g : Arrow (CochainComplex C ℤ)} (x : f ⟶ g) :
    (functor C).map x = map _ _ _ _ (Arrow.w x) := rfl

end mappingFiber
end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
