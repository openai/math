module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Cuts

/-!
# Transport of biproducts
-/

@[expose] public section

noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep

open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {R : Transport C D}

section

variable {J : Type*}
variable {X : J → ∀ i, C i} {A : J → D}

/-- Families jointly embedding in finitely many admissible families are admissible. -/
lemma property_of_joint_mono [Finite J] (x : ∀ j, R.Rep (X j) (A j))
    {Y : ∀ i, C i} (p : ∀ i j, Y i ⟶ X j i)
    (h : ∀ i Z (f g : Z ⟶ Y i), (∀ j, f ≫ p i j = g ≫ p i j) → f = g) :
    R.P Y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let Y' (j : Fin n) := X (e.symm j)
  let a : Y ⟶ ∏ᶜ Y' := Pi.lift (fun j i => p i _)
  have : Mono a := by
    constructor
    intro Z f g eq
    funext i
    refine h i _ _ _ fun j => ?_
    obtain ⟨k, rfl⟩ := e.symm.surjective j
    have q := eq =≫ Pi.π Y' k
    simp only [Category.assoc, a, Pi.lift_comp_π] at q
    exact congrFun q i
  exact R.P.prop_of_mono a (R.P.prop_pi _ fun j => (x _).property)

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma total [Fintype J] (A : J → D) :
    ∑ j, biproduct.π A j ≫ biproduct.ι A j = 𝟙 _ := by
  refine biproduct.hom_ext _ _ fun j => ?_
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · simp
  · intros k _ h
    simp [h]
  · simp

private lemma isIso_lift [Fintype J] {Y : D} (p : ∀ j, Y ⟶ A j) (i : ∀ j, A j ⟶ Y)
    (w : ∀ j k, i j ≫ p k = biproduct.ι A j ≫ biproduct.π A k)
    (tot : ∑ j, p j ≫ i j = 𝟙 Y) :
    IsIso (biproduct.lift p) := by
  refine ⟨biproduct.desc i, ?_, ?_⟩
  · rw [← Category.comp_id (biproduct.lift p), ← total A]
    simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      biproduct.ι_desc, biproduct.lift_π_assoc]
  · exact biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => by simpa using w j k

variable [Finite J]
variable (x : ∀ j, R.Rep (X j) (A j))

lemma ι_π (j k : J) :
    (x j).Hom (x k)
      (fun i => biproduct.ι (fun j => X j i) j ≫ biproduct.π _ k)
      (biproduct.ι A j ≫ biproduct.π A k) := by
  by_cases e : j = k
  · subst k; simpa using (x j).id
  · simpa [e] using (x j).zero (x k)

lemma exists_biproduct :
    ∃ y : R.Rep (fun i => ⨁ (fun j => X j i)) (⨁ A),
      ∀ j, y.Hom (x j) (fun _ => biproduct.π _ j) (biproduct.π A j) := by
  cases nonempty_fintype J
  have prop : R.P (fun i => ⨁ (fun j => X j i)) :=
    property_of_joint_mono x (fun _ j => biproduct.π _ j)
      (fun _ _ => biproduct.hom_ext)
  let y := R.canon _ prop
  let p := fun j => y.map (x j) (fun _ => biproduct.π _ j)
  let i := fun j => (x j).map y (fun i => biproduct.ι (fun j => X j i) j)
  have hp (j) : y.Hom (x j) (fun _ => biproduct.π _ j) (p j) := ⟨rfl⟩
  have hi (j) : (x j).Hom y (fun i => biproduct.ι (fun j => X j i) j) (i j) := ⟨rfl⟩
  have iso : IsIso (biproduct.lift p) := by
    apply isIso_lift _ i
    · exact fun j k => ((hi j).comp (hp k)).unique (ι_π x j k)
    · exact (Hom.sum Finset.univ (fun j _ => (hp j).comp (hi j))).eq_of y.id
        (fun _ => total _)
  refine ⟨y.trans (asIso (biproduct.lift p)), fun j => ?_⟩
  apply of_epi_comp (y.hom_trans _)
  simpa using hp j

/-- Representation by finite biproducts. -/
def biproduct : R.Rep (fun i => ⨁ (fun j => X j i)) (⨁ A) :=
  (exists_biproduct x).choose

lemma π (j : J) :
    (biproduct x).Hom (x j) (fun _ => biproduct.π _ j) (biproduct.π A j) :=
  (exists_biproduct x).choose_spec j

variable {x}
variable {Y : ∀ i, C i} {B : D} {y : R.Rep Y B}

lemma of_π {f : ∀ i, Y i ⟶ ⨁ (fun j => X j i)} {b : B ⟶ ⨁ A}
    (h : ∀ j, y.Hom (x j) (fun i => f i ≫ biproduct.π _ j) (b ≫ biproduct.π A j)) :
    y.Hom (biproduct x) f b :=
  ⟨biproduct.hom_ext _ _ fun j => ((y.hom_map _ f).comp (π x j)).unique (h j)⟩

variable (x) in
lemma ι (j : J) :
    (x j).Hom (biproduct x) (fun i => biproduct.ι (fun j => X j i) j) (biproduct.ι A j) :=
  of_π (ι_π x j)

lemma of_ι {f : ∀ i, ⨁ (fun j => X j i) ⟶ Y i} {b : ⨁ A ⟶ B}
    (h : ∀ j, (x j).Hom y (fun i => biproduct.ι (fun j => X j i) j ≫ f i)
      (biproduct.ι A j ≫ b)) :
    (biproduct x).Hom y f b :=
  ⟨biproduct.hom_ext' _ _ fun j => ((ι x j).comp ((biproduct x).hom_map y f)).unique (h j)⟩

lemma lift {f : ∀ j i, Y i ⟶ X j i} {b : ∀ j, B ⟶ A j}
    (h : ∀ j, y.Hom (x j) (f j) (b j)) :
    y.Hom (biproduct x) (fun i => biproduct.lift (fun j => f j i)) (biproduct.lift b) :=
  of_π (fun j => by simpa using h j)

lemma desc {f : ∀ j i, X j i ⟶ Y i} {b : ∀ j, A j ⟶ B}
    (h : ∀ j, (x j).Hom y (f j) (b j)) :
    (biproduct x).Hom y (fun i => biproduct.desc (fun j => f j i)) (biproduct.desc b) :=
  of_ι (fun j => by simpa using h j)

lemma biproduct_map {Z : J → ∀ i, C i} {E : J → D} {z : ∀ j, R.Rep (Z j) (E j)}
    {f : ∀ j i, X j i ⟶ Z j i} {b : ∀ j, A j ⟶ E j}
    (h : ∀ j, (x j).Hom (z j) (f j) (b j)) :
    (biproduct x).Hom (biproduct z)
      (fun i => biproduct.map (fun j => f j i)) (biproduct.map b) :=
  of_π (fun j => by simpa using (π x j).comp (h j))

lemma biproduct_unique_of_π
    {z : R.Rep (fun i => ⨁ (fun j => X j i)) (⨁ A)}
    (h : ∀ j, z.Hom (x j) (fun _ => biproduct.π _ j) (biproduct.π A j)) :
    z = biproduct x :=
  ext (of_π (fun j => by simpa using h j))

lemma biproduct_unique_of_ι
    {z : R.Rep (fun i => ⨁ (fun j => X j i)) (⨁ A)}
    (h : ∀ j, (x j).Hom z (fun i => biproduct.ι (fun j => X j i) j) (biproduct.ι A j)) :
    z = biproduct x :=
  (ext (of_ι (fun j => by simpa using h j))).symm

lemma of_entries {K : Type*} [Finite K] {Z : K → ∀ i, C i} {E : K → D}
    {z : ∀ k, R.Rep (Z k) (E k)}
    {f : ∀ i, ⨁ (fun j => X j i) ⟶ ⨁ (fun k => Z k i)} {b : ⨁ A ⟶ ⨁ E}
    (h : ∀ j k, (x j).Hom (z k)
      (fun i => biproduct.ι (fun j => X j i) j ≫ f i ≫ biproduct.π _ k)
      (biproduct.ι A j ≫ b ≫ biproduct.π E k)) :
    (biproduct x).Hom (biproduct z) f b :=
  of_π (fun k => of_ι (fun j => h j k))

lemma matrix {J K : Type} [Finite J] [Finite K]
    {X : J → ∀ i, C i} {Z : K → ∀ i, C i} {A : J → D} {E : K → D}
    {x : ∀ j, R.Rep (X j) (A j)} {z : ∀ k, R.Rep (Z k) (E k)}
    {f : ∀ j k i, X j i ⟶ Z k i} {b : ∀ j k, A j ⟶ E k}
    (h : ∀ j k, (x j).Hom (z k) (f j k) (b j k)) :
    (biproduct x).Hom (biproduct z)
      (fun i => biproduct.matrix (fun j k => f j k i)) (biproduct.matrix b) :=
  of_entries (fun j k => by simpa using h j k)


end

/-! ### Binary biproducts -/

variable {X Y Z : ∀ i, C i} {A B E : D}
variable {x : R.Rep X A} {y : R.Rep Y B} {z : R.Rep Z E}

variable (x y)
include x y in
lemma biprod_property : R.P (fun i => X i ⊞ Y i) := by
  let Z := fun i => X i ⊞ Y i
  let a : Z ⟶ X ⊞ Y := biprod.lift (fun _ => biprod.fst) (fun _ => biprod.snd)
  have : Mono a := by
    constructor
    intro W f g eq
    have q := eq =≫ biprod.fst
    have r := eq =≫ biprod.snd
    simp only [Category.assoc, a, biprod.lift_fst, biprod.lift_snd] at q r
    exact funext fun i => biprod.hom_ext _ _ (congrFun q i) (congrFun r i)
  exact R.P.prop_of_mono a (R.P.prop_biprod x.property y.property)

lemma exists_biprod :
    ∃ z : R.Rep (fun i => X i ⊞ Y i) (A ⊞ B),
      z.Hom x (fun _ => biprod.fst) biprod.fst ∧ z.Hom y (fun _ => biprod.snd) biprod.snd := by
  let z := R.canon _ (x.biprod_property y)
  generalize h₁ : z.map x (fun _ => biprod.fst) = p₁
  generalize h₂ : z.map y (fun _ => biprod.snd) = p₂
  rw [← hom_iff] at h₁ h₂
  have : IsIso (biprod.lift p₁ p₂) := by
    have k₁ := x.hom_map z (fun _ => biprod.inl)
    have k₂ := y.hom_map z (fun _ => biprod.inr)
    refine ⟨biprod.desc (x.map z (fun _ => biprod.inl)) (y.map z (fun _ => biprod.inr)), ?_, ?_⟩
    · rw [biprod.lift_desc]
      exact ((h₁.comp k₁).add (h₂.comp k₂)).eq_of z.id (fun _ => biprod.total)
    · apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp
      · exact (k₁.comp h₁).eq_of x.id (by simp)
      · exact (k₂.comp h₁).eq_of (y.zero x) (by simp)
      · exact (k₁.comp h₂).eq_of (x.zero y) (by simp)
      · exact (k₂.comp h₂).eq_of y.id (by simp)
  refine ⟨z.trans (asIso (biprod.lift p₁ p₂)), ?_, ?_⟩
  · apply of_epi_comp (z.hom_trans _)
    simpa using h₁
  · apply of_epi_comp (z.hom_trans _)
    simpa using h₂

/-- Representation by binary biproducts. -/
def biprod : R.Rep (fun i => X i ⊞ Y i) (A ⊞ B) :=
  (x.exists_biprod y).choose

lemma fst : (x.biprod y).Hom x (fun _ => biprod.fst) biprod.fst :=
  (x.exists_biprod y).choose_spec.1

lemma snd : (x.biprod y).Hom y (fun _ => biprod.snd) biprod.snd :=
  (x.exists_biprod y).choose_spec.2

variable {x y} in
lemma of_proj {f : ∀ i, Z i ⟶ X i ⊞ Y i} {a : E ⟶ A ⊞ B}
    (h : z.Hom x (fun i => f i ≫ biprod.fst) (a ≫ biprod.fst))
    (k : z.Hom y (fun i => f i ≫ biprod.snd) (a ≫ biprod.snd)) :
    z.Hom (x.biprod y) f a := by
  have g := z.hom_map (x.biprod y) f
  exact ⟨biprod.hom_ext _ _ ((g.comp (x.fst y)).unique h) ((g.comp (x.snd y)).unique k)⟩

lemma inl : x.Hom (x.biprod y) (fun _ => biprod.inl) biprod.inl :=
  of_proj (by simpa using x.id) (by simpa using x.zero y)

lemma inr : y.Hom (x.biprod y) (fun _ => biprod.inr) biprod.inr :=
  of_proj (by simpa using y.zero x) (by simpa using y.id)

variable {x y}

lemma of_in {f : ∀ i, X i ⊞ Y i ⟶ Z i} {a : A ⊞ B ⟶ E}
    (h : x.Hom z (fun i => biprod.inl ≫ f i) (biprod.inl ≫ a))
    (k : y.Hom z (fun i => biprod.inr ≫ f i) (biprod.inr ≫ a)) :
    (x.biprod y).Hom z f a := by
  have g := (x.biprod y).hom_map z f
  exact ⟨biprod.hom_ext' _ _ (((x.inl y).comp g).unique h) (((x.inr y).comp g).unique k)⟩

lemma Hom.biprod_lift {f : ∀ i, Z i ⟶ X i} {g : ∀ i, Z i ⟶ Y i}
    {a : E ⟶ A} {b : E ⟶ B} (h : z.Hom x f a) (k : z.Hom y g b) :
    z.Hom (x.biprod y) (fun i => biprod.lift (f i) (g i)) (biprod.lift a b) :=
  of_proj (by simpa using h) (by simpa using k)

lemma Hom.biprod_desc {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ Z i}
    {a : A ⟶ E} {b : B ⟶ E} (h : x.Hom z f a) (k : y.Hom z g b) :
    (x.biprod y).Hom z (fun i => biprod.desc (f i) (g i)) (biprod.desc a b) :=
  of_in (by simpa using h) (by simpa using k)

lemma Hom.biprod_map {W : ∀ i, C i} {G : D} {w : R.Rep W G}
    {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ W i}
    {a : A ⟶ E} {b : B ⟶ G} (h : x.Hom z f a) (k : y.Hom w g b) :
    (x.biprod y).Hom (z.biprod w) (fun i => biprod.map (f i) (g i)) (biprod.map a b) :=
  of_proj (by simpa using (x.fst y).comp h) (by simpa using (x.snd y).comp k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep
