module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Sum

/-! Maps involving finite sums. -/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable (P : Pack C) {I : Type} [Finite I]

namespace Band

namespace sum
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom
variable {X Y : I → Band C} {A : Band C} (i : I)

def desc (f : ∀ i, X i ⟶ A) : sum P X ⟶ A :=
  letI := Fintype.ofFinite I
  ∑ i, π P X i ≫ f i

def lift (f : ∀ i, A ⟶ X i) : A ⟶ sum P X :=
  letI := Fintype.ofFinite I
  ∑ i, f i ≫ ι P X i

def diag (f : ∀ i, X i ⟶ Y i) : sum P X ⟶ sum P Y :=
  lift P fun i => π P X i ≫ f i

@[reassoc (attr := simp)]
theorem ι_desc (f : ∀ i, X i ⟶ A) : ι P X i ≫ desc P f = f i := by
  let := Fintype.ofFinite I
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h
    simp [h.symm]

@[reassoc (attr := simp)]
theorem lift_π (f : ∀ i, A ⟶ X i) : lift P f ≫ π P X i = f i := by
  let := Fintype.ofFinite I
  rw [lift, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h
    simp [h]

theorem ι_ext {f g : sum P X ⟶ A} (h : ∀ i, ι P X i ≫ f = ι P X i ≫ g) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← Category.id_comp g, ← total P X]
  simp only [Preadditive.sum_comp, Category.assoc, h]

theorem π_ext {f g : A ⟶ sum P X} (h : ∀ i, f ≫ π P X i = g ≫ π P X i) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← Category.comp_id g, ← total P X]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

@[reassoc (attr := simp)]
theorem diag_π (f : ∀ i, X i ⟶ Y i) : diag P f ≫ π P Y i = π P X i ≫ f i :=
  lift_π ..

@[reassoc (attr := simp)]
theorem ι_diag (f : ∀ i, X i ⟶ Y i) : ι P X i ≫ diag P f = f i ≫ ι P Y i := by
  apply π_ext
  intro j
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h]


@[simp] theorem desc_allows (f : ∀ i, X i ⟶ A) (a b) :
    (desc P f).Allows a b ↔ ∀ i, (f i).Allows a b := by
  constructor
  · intro h i
    simpa using ((ι_fits P X i).refl a).comp h
  · intro h
    let := Fintype.ofFinite I
    exact Allows.sum _ _ fun i => ((π_fits _ _ _).refl a).comp (h i)

@[simp] theorem lift_allows (f : ∀ i, A ⟶ X i) (a b) :
    (lift P f).Allows a b ↔ ∀ i, (f i).Allows a b := by
  constructor
  · intro h i
    simpa using h.comp ((π_fits P X i).refl b)
  · intro h
    let := Fintype.ofFinite I
    exact Allows.sum _ _ fun i => (h i).comp ((ι_fits _ _ _).refl b)

@[simp] theorem diag_allows (f : ∀ i, X i ⟶ Y i) (a b) :
    (diag P f).Allows a b ↔ ∀ i, (f i).Allows a b := by
  rw [diag, lift_allows]
  exact ⟨fun h i => by simpa using ((ι_fits P X i).refl a).comp (h i),
    fun h i => ((π_fits _ _ _).refl a).comp (h i)⟩


@[simp] theorem desc_fits (f : ∀ i, X i ⟶ A) (t) :
    (desc P f).Fits t ↔ ∀ i, (f i).Fits t := by simp [Fits]; exact forall_comm

@[simp] theorem lift_fits (f : ∀ i, A ⟶ X i) (t) :
    (lift P f).Fits t ↔ ∀ i, (f i).Fits t := by simp [Fits]; exact forall_comm

@[simp] theorem diag_fits (f : ∀ i, X i ⟶ Y i) (t) :
    (diag P f).Fits t ↔ ∀ i, (f i).Fits t := by simp [Fits]; exact forall_comm


variable {k l k' l' : ℝ}

@[reassoc (attr := simp)]
theorem desc_app (f : ∀ i, X i ⟶ A)
    (hk : (desc P f).Allows k k') (hl : (desc P f).Allows l l') :
    (desc P f).app hk hl = P.desc (fun i => (f i).app
      ((desc_allows ..).mp hk i) ((desc_allows ..).mp hl i)) := by
  apply P.ι_ext
  intro i
  rw [P.ι_desc, ← ι_app P X i k l, app_app, Hom.congr_app (ι_desc ..)]

@[reassoc (attr := simp)]
theorem lift_app (f : ∀ i, A ⟶ X i)
    (hk : (lift P f).Allows k k') (hl : (lift P f).Allows l l') :
    (lift P f).app hk hl = P.lift (fun i => (f i).app
      ((lift_allows ..).mp hk i) ((lift_allows ..).mp hl i)) := by
  apply P.π_ext
  intro i
  rw [P.lift_π, ← π_app P X i k' l', app_app, Hom.congr_app (lift_π ..)]

@[reassoc (attr := simp)]
theorem diag_app (f : ∀ i, X i ⟶ Y i)
    (hk : (diag P f).Allows k k') (hl : (diag P f).Allows l l') :
    (diag P f).app hk hl = P.diag (fun i => (f i).app
      ((diag_allows ..).mp hk i) ((diag_allows ..).mp hl i)) := by
  apply P.π_ext
  intro i
  rw [P.diag_π, ← π_app P Y i k' l', ← π_app P X i k l,
    app_app, Hom.congr_app (diag_π ..), app_app]

end sum
end Band

variable [Nonempty V]

namespace sum
open Hom
variable {X Y : I → Wide V C} {A : Wide V C} (i : I)

def desc (f : ∀ i, X i ⟶ A) : sum P X ⟶ A :=
  letI := Fintype.ofFinite I
  ∑ i, π P X i ≫ f i

def lift (f : ∀ i, A ⟶ X i) : A ⟶ sum P X :=
  letI := Fintype.ofFinite I
  ∑ i, f i ≫ ι P X i

def diag (f : ∀ i, X i ⟶ Y i) : sum P X ⟶ sum P Y :=
  lift P fun i => π P X i ≫ f i

@[reassoc (attr := simp)]
theorem ι_desc (f : ∀ i, X i ⟶ A) : ι P X i ≫ desc P f = f i := by
  let := Fintype.ofFinite I
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h
    simp [h.symm]

@[reassoc (attr := simp)]
theorem lift_π (f : ∀ i, A ⟶ X i) : lift P f ≫ π P X i = f i := by
  let := Fintype.ofFinite I
  rw [lift, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h
    simp [h]

theorem ι_ext {f g : sum P X ⟶ A} (h : ∀ i, ι P X i ≫ f = ι P X i ≫ g) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← Category.id_comp g, ← total P X]
  simp only [Preadditive.sum_comp, Category.assoc, h]

theorem π_ext {f g : A ⟶ sum P X} (h : ∀ i, f ≫ π P X i = g ≫ π P X i) :
    f = g := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← Category.comp_id g, ← total P X]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

@[reassoc (attr := simp)]
theorem diag_π (f : ∀ i, X i ⟶ Y i) : diag P f ≫ π P Y i = π P X i ≫ f i :=
  lift_π ..

@[reassoc (attr := simp)]
theorem ι_diag (f : ∀ i, X i ⟶ Y i) : ι P X i ≫ diag P f = f i ≫ ι P Y i := by
  apply π_ext
  intro j
  obtain rfl | h := eq_or_ne i j
  · simp
  · simp [h]

@[simp] theorem desc_allows (f : ∀ i, X i ⟶ A) (a b) :
    (desc P f).Allows a b ↔ ∀ i, (f i).Allows a b := by
  constructor
  · intro h i
    simpa using ((ι_fits P X i).refl a).comp h
  · intro h
    let := Fintype.ofFinite I
    exact Allows.sum _ _ fun i => ((π_fits _ _ _).refl a).comp (h i)

@[simp] theorem lift_allows (f : ∀ i, A ⟶ X i) (a b) :
    (lift P f).Allows a b ↔ ∀ i, (f i).Allows a b := by
  constructor
  · intro h i
    simpa using h.comp ((π_fits P X i).refl b)
  · intro h
    let := Fintype.ofFinite I
    exact Allows.sum _ _ fun i => (h i).comp ((ι_fits _ _ _).refl b)

@[simp] theorem diag_allows (f : ∀ i, X i ⟶ Y i) (a b) :
    (diag P f).Allows a b ↔ ∀ i, (f i).Allows a b := by
  rw [diag, lift_allows]
  exact ⟨fun h i => by simpa using ((ι_fits P X i).refl a).comp (h i),
    fun h i => ((π_fits _ _ _).refl a).comp (h i)⟩

@[simp] theorem desc_localMap (f : ∀ i, X i ⟶ A) (v) :
    (desc P f).localMap v = Band.sum.desc P (fun i => (f i).localMap v) := by
  simp [desc, Band.sum.desc]

@[simp] theorem lift_localMap (f : ∀ i, A ⟶ X i) (v) :
    (lift P f).localMap v = Band.sum.lift P (fun i => (f i).localMap v) := by
  simp [lift, Band.sum.lift]

@[simp] theorem diag_localMap (f : ∀ i, X i ⟶ Y i) (v) :
    (diag P f).localMap v = Band.sum.diag P (fun i => (f i).localMap v) := by
  simp [diag, Band.sum.diag]

@[simp] theorem desc_fits (f : ∀ i, X i ⟶ A) (t) :
    (desc P f).Fits t ↔ ∀ i, (f i).Fits t := by simp [Fits]; exact forall_comm

@[simp] theorem lift_fits (f : ∀ i, A ⟶ X i) (t) :
    (lift P f).Fits t ↔ ∀ i, (f i).Fits t := by simp [Fits]; exact forall_comm

@[simp] theorem diag_fits (f : ∀ i, X i ⟶ Y i) (t) :
    (diag P f).Fits t ↔ ∀ i, (f i).Fits t := by simp [Fits]; exact forall_comm


variable {a b : Pole V}

@[reassoc (attr := simp)]
theorem desc_onE (f : ∀ i, X i ⟶ A) (ha : (sum P X).High a) (hb : A.High b)
    (h : (desc P f).Allows a b) :
    (desc P f).onE ha hb h = P.desc (fun i =>
      (f i).onE (ha.part i) hb ((desc_allows ..).mp h i)) := by
  apply P.ι_ext
  intro i
  rw [P.ι_desc, ← ι_onE P X i ha, onE_onE, congr_onE (ι_desc ..)]

@[reassoc (attr := simp)]
theorem lift_onE (f : ∀ i, A ⟶ X i) (ha : A.High a) (hb : (sum P X).High b)
    (h : (lift P f).Allows a b) :
    (lift P f).onE ha hb h = P.lift (fun i =>
      (f i).onE ha (hb.part i) ((lift_allows ..).mp h i)) := by
  apply P.π_ext
  intro i
  rw [P.lift_π, ← π_onE P X i hb, onE_onE, congr_onE (lift_π ..)]

@[reassoc (attr := simp)]
theorem diag_onE (f : ∀ i, X i ⟶ Y i) (ha : (sum P X).High a) (hb : (sum P Y).High b)
    (h : (diag P f).Allows a b) :
    (diag P f).onE ha hb h = P.diag (fun i =>
      (f i).onE (ha.part i) (hb.part i) ((diag_allows ..).mp h i)) := by
  apply P.π_ext
  intro i
  rw [P.diag_π, ← π_onE P Y i hb, ← π_onE P X i ha,
    onE_onE, congr_onE (diag_π ..), onE_onE]

end sum
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
