module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import Mathlib.Algebra.Homology.HomologicalComplexLimits


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open SharedCat CategoryTheory Limits Opposite HomologicalComplex

variable {ι : Type} [LinearOrder ι] (e : ℕ ↪o ι)

/-- The first n vertices. -/
def block (n : ℕ) : Finset ι :=
  (Finset.range n).map e.toEmbedding

@[simp] lemma card_block (n : ℕ) : (block e n).card = n := by simp [block]

@[simp] lemma mem_block (i n : ℕ) : e i ∈ block e n ↔ i < n := by
  change e.toEmbedding i ∈ _ ↔ _
  rw [block, Finset.mem_map', Finset.mem_range]

lemma block_subset {D : Set ι} (h : ∀ i, e i ∈ D) (n) : (block e n : Set ι) ⊆ D := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact h _

lemma block_mono : Monotone (block e) :=
  fun _ _ h => Finset.map_subset_map.mpr (Finset.range_mono h)

def blocks : ℕ ⥤ Finset ι := (block_mono e).functor


variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] (d : ℤ)

/-- The tower of face cochain complexes on prefixes. -/
def tower : (Finset ι ⥤ C) ⥤ ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  ((blocks e).op ⋙ faceTower d).flip

variable [HasLimitsOfShape ℕᵒᵖ C]

/-- Formal complex on the whole sequence of axes. -/
abbrev whole : (Finset ι ⥤ C) ⥤ CochainComplex C ℤ :=
  tower e d ⋙ lim

variable (X : Finset ι ⥤ C) (i : ℤ)

/-- Projection to a prefix. -/
abbrev project (n : ℕ) :
    (whole e d).obj X ⟶ (faceCochain d (block e n)).obj X :=
  limit.π ((tower e d).obj X) (op n)

@[reassoc]
lemma project_faceRes {n m : ℕ} (h : n ≤ m) :
    project e d X m ≫ (faceRes d (block_mono e h)).app X =
      project e d X n :=
  limit.w ((tower e d).obj X) (homOfLE h).op

@[reassoc]
lemma map_project {X Y : Finset ι ⥤ C} (f : X ⟶ Y) (n : ℕ) :
    (whole e d).map f ≫ project e d Y n =
      project e d X n ≫ (faceCochain d _).map f :=
  limMap_π ((tower e d).map f) (op n)

/-- Projection to a face (zero if it's not a nonempty prefix
subface in the correct degree). -/
def read (s : Finset ι) : ((whole e d).obj X).X i ⟶ X.obj s := by
  classical
  exact if h : ∃ n, s ⊆ block e n ∧ s.Nonempty then
    (project e d X h.choose).f i ≫
      faceCochain.π d _ X i ⟨s,h.choose_spec⟩ else 0

lemma read_eq (s : Finset ι) (n : ℕ) (hs : s ⊆ block e n) (hne : s.Nonempty) :
    read e d X i s =
      (project e d X n).f i ≫ faceCochain.π d _ X i ⟨s, hs, hne⟩ := by
  have h : ∃ m, s ⊆ block e m ∧ s.Nonempty := ⟨n, hs, hne⟩
  rw [read, _root_.dite_eq_left h,
    ← project_faceRes e d X (le_max_left h.choose n),
    ← project_faceRes e d X (le_max_right h.choose n)]
  simp only [comp_f, Category.assoc, faceCochain.faceRes_π]
  rfl

lemma read_zero (s : Finset ι) (hi : (s.card:ℤ) + d ≠ i) :
    read e d X i s = 0 := by
  unfold read
  split
  · rw [faceCochain.π_zero _ _ _ _ _ hi, comp_zero]
  · rfl

@[reassoc]
lemma map_read {X Y : Finset ι ⥤ C} (f : X ⟶ Y) (s : Finset ι) :
    ((whole e d).map f).f i ≫ read e d Y i s = read e d X i s ≫ f.app s := by
  unfold read
  split
  · rw [← Category.assoc, ← comp_f, map_project, comp_f, Category.assoc,
      faceCochain.map_π, Category.assoc]
  · simp

/-- A visible face is a nonempty finite subset of the axis list. -/
def Visible (s : Finset ι) : Prop :=
  ∃ n, s ⊆ block e n ∧ s.Nonempty

lemma Visible.of_subset {e : ℕ ↪o ι} {s t : Finset ι} (h : Visible e t)
    (hst : s ⊆ t) (hs : s.Nonempty) : Visible e s :=
  let ⟨_, ht, _⟩ := h
  ⟨_, hst.trans ht, hs⟩

lemma visible_iff (s : Finset ι) :
    Visible e s ↔ s.Nonempty ∧ ∃ t : Finset ℕ, s = t.map e.toEmbedding := by
  constructor
  · rintro ⟨_,h,h'⟩
    obtain ⟨t,-,rfl⟩ := Finset.subset_map_iff.mp h
    exact ⟨h', t, rfl⟩
  · rintro ⟨h,t,rfl⟩
    exact ⟨t.sup id + 1,
      Finset.map_subset_map.mpr (fun _ hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))), h⟩

variable {A : C}

lemma read_ext {f g : A ⟶ ((whole e d).obj X).X i}
    (h : ∀ s, Visible e s → (s.card:ℤ) + d = i → f ≫ read e d X i s = g ≫ read e d X i s) :
    f = g := by
  apply (isLimitOfPreserves (eval _ _ i) (limit.isLimit ((tower e d).obj X))).hom_ext
  rintro ⟨n⟩
  change f ≫ (project e d X n).f i = g ≫ (project e d X n).f i
  apply faceCochain.π_ext
  rintro ⟨s, hs, hne⟩ hi
  simpa only [read_eq e d X i s n hs hne, Category.assoc] using h s ⟨_,hs,hne⟩ hi

lemma read_lift (u : ∀ s, Visible e s → (s.card:ℤ) + d = i → (A ⟶ X.obj s)) :
    ∃ f : A ⟶ ((whole e d).obj X).X i,
      ∀ s hs hi, f ≫ read e d X i s = u s hs hi := by
  let leg (n : ℕ) :=
    faceCochain.lift d (block e n) X i fun s => u s.1 ⟨_, s.2⟩
  let c : Cone ((tower e d).obj X ⋙ eval _ _ i) := {
    pt := A
    π := {
      app := fun n => leg n.unop
      naturality := by
        rintro ⟨m⟩ ⟨n⟩ f
        change 𝟙 A ≫ leg n = leg m ≫ ((faceRes d (block_mono e f.unop.le)).app X).f i
        rw [Category.id_comp]
        apply faceCochain.π_ext
        intro s h
        dsimp only [leg]
        rw [Category.assoc, faceCochain.faceRes_π, faceCochain.lift_π _ _ _ _ _ _ h]
        symm
        exact faceCochain.lift_π _ _ _ _ _ (simplexFaceMap (block_mono e f.unop.le) s) h
    }
  }
  let t := isLimitOfPreserves (eval _ _ i) (limit.isLimit ((tower e d).obj X))
  refine ⟨t.lift c, ?_⟩
  rintro s ⟨n, hs, hne⟩ hi
  let f : A ⟶ ((whole e d).obj X).X i := t.lift c
  have w : f ≫ (project e d X n).f i = leg n := t.fac c (op n)
  change f ≫ _ = _
  rw [read_eq _ _ _ _ _ n hs hne, ← Category.assoc, w]
  exact faceCochain.lift_π _ _ _ _ _ _ hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
