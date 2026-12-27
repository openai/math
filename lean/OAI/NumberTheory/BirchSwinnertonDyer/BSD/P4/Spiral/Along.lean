module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Closed

/-!
# The cube complex along a sequence of axes

With the same sign convention (#greater) and a vanishing-face assumption
on the empty face, identify the limit along prefixes with the full product
cube complex. This is just a rearrangement of factors.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open SharedCat _root_.CategoryTheory CategoryTheory Limits Opposite _root_.HomologicalComplex HomologicalComplex

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

@[expose] public def along (e : κ ↪o ι) : Finset κ ⥤ Finset ι :=
  (show Monotone (Finset.map e.toEmbedding) from
    fun _ _ h => Finset.map_subset_map.mpr h).functor

section
variable (e : κ ↪o ι)

lemma cube_sign_map (i : κ) (s : Finset κ) :
    Cube.sign (e i) (s.map e.toEmbedding) = Cube.sign i s := by
  unfold Cube.sign
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  exact Finset.filter_congr fun _ _ => e.lt_iff_lt

lemma cube_inc_map_add (i : κ) (s : Finset κ) (hi : i ∉ s) :
    Cube.inc (s.map e.toEmbedding) ((insert i s).map e.toEmbedding)
      = Cube.inc s (insert i s) := by
  rw [Finset.map_insert, Cube.inc_insert s i hi,
    Cube.inc_insert _ _ (mt (Finset.mem_map' _).mp hi)]
  exact cube_sign_map e i s

public lemma cube_inc_map (s t : Finset κ) :
    Cube.inc (s.map e.toEmbedding) (t.map e.toEmbedding) = Cube.inc s t := by
  by_cases h : Cube.inc s t = 0
  · by_cases h' : Cube.inc (s.map e.toEmbedding) (t.map e.toEmbedding) = 0
    · rw [h, h']
    obtain ⟨i,hi,H⟩ := Cube.inc_ne_zero.mp h'
    have : i ∈ t.map e.toEmbedding := H ▸ Finset.mem_insert_self ..
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp this
    have : insert j s = t := by
      apply Finset.map_injective e.toEmbedding
      rw [Finset.map_insert]; exact H
    subst t
    exact cube_inc_map_add e j s (mt (Finset.mem_map' _).mpr hi)
  · obtain ⟨i,hi,rfl⟩ := Cube.inc_ne_zero.mp h
    exact cube_inc_map_add e i s hi

def cubeEmb : Cell.Embedding (cube κ) (cube ι) where
  e := ⟨⟨Finset.map e.toEmbedding, Finset.map_injective _⟩, Finset.map_subset_map⟩
  deg _ := (congrArg (Nat.cast (R := ℤ)) (Finset.card_map _)).symm
  inc s t := (cube_inc_map e s t).symm

lemma cubeEmb_lower : (cubeEmb e).Lower :=
  (cubeEmb e).lower (by
    rintro s _ h ⟨t,rfl⟩
    obtain ⟨u,-,rfl⟩ := Finset.subset_map_iff.mp h
    exact ⟨_,rfl⟩)

end

def faceEmb (b : Finset ι) : Cell.Embedding (simplex b) (cube ι) where
  e := .subtype _
  deg _ := rfl
  inc _ _ := rfl

variable (e : ℕ ↪o ι) {C : Type*} [Category* C]

section

variable [Preadditive C] [HasFiniteBiproducts C] [HasLimitsOfShape ℕᵒᵖ C]
variable (d : ℤ) (X : Finset ι ⥤ C) (i : ℤ)

public lemma read_empty : read e d X i ∅ = 0 := by
  unfold read
  rw [_root_.dite_eq_right]
  rintro ⟨n, -, a, ha⟩
  exact Finset.notMem_empty _ ha

lemma restrict_delta (n : ℕ) (t : Faces (block e n)) :
    (cube ι).δ X (read e d X i) t.1 =
      (simplex (block e n)).δ (faceIncl _ ⋙ X) (fun s => read e d X i s.1) t :=
  (faceEmb (block e n)).δ X (read e d X i) t (by
    intro s hs h
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact read_empty ..
    · have hst : s ⊆ t.1 := (cube ι).le hs
      exact (h ⟨⟨s,hst.trans t.2.1,hne⟩,rfl⟩).elim)

lemma d_read_block (n : ℕ) (t : Faces (block e n)) :
    ((whole e d).obj X).d i (i+1) ≫ read e d X (i+1) t.1 =
      (cube ι).δ X (read e d X i) t.1 := by
  rw [read_eq _ _ _ _ _ n t.2.1 t.2.2, ← (project e d X n).comm_assoc i,
    faceCochain.d_π, restrict_delta]
  refine ((simplex _).comp_δ (faceIncl _ ⋙ X) (faceCochain.π d _ X i)
    ((project e d X n).f i) t).trans ?_
  simp_rw [show ∀ s : Faces (block e n), read e d X i s.1 =
    (project e d X n).f i ≫ faceCochain.π d _ X i s from fun s =>
      read_eq _ _ _ _ _ n s.2.1 s.2.2]

public lemma d_read (n : ℕ) (t : Finset ι) (ht : t ⊆ block e n) :
    ((whole e d).obj X).d i (i+1) ≫ read e d X (i+1) t =
      (cube ι).δ X (read e d X i) t := by
  rcases t.eq_empty_or_nonempty with rfl|hne
  · rw [read_empty, comp_zero]
    symm
    exact Cell.δ_zero _ _ _ _ fun s h => by
      have : s = ∅ := Finset.subset_empty.mp ((cube ι).le h)
      subst s; exact read_empty ..
  · exact d_read_block _ _ _ _ n ⟨t,ht,hne⟩

end

public abbrev seqPull (X : Finset ι ⥤ C) : Finset ℕ ⥤ C where
  obj t := X.obj (t.map e.toEmbedding)
  map f := X.map ((along e).map f)
  map_id _ := X.map_id _
  map_comp _ _ := X.map_comp _ _

variable [Abelian C] [HasLimitsOfSize.{0,0} C]
variable (d : ℤ) (X : Finset ι ⥤ C)

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

public abbrev seqComplex :=
  (cube ℕ).cochain (seqPull e X)

/-- General change-of-degree version of the comparison. -/
public def enter (i j : ℤ) : ((whole e d).obj X).X i ⟶ (seqComplex e X).X j :=
  (cube ℕ).lift _ j fun t _ => read e d X i (t.map e.toEmbedding)

variable (i j : ℤ)

@[reassoc]
public lemma enter_π (h : j + d = i) (t : Finset ℕ) :
    enter e d X i j ≫ (cube ℕ).π (seqPull e X) j t =
      read e d X i (t.map e.toEmbedding) := by
  by_cases ht : (cube ℕ).deg t = j
  · exact (cube ℕ).lift_π _ _ _ ht
  · rw [(cube ℕ).π_zero _ ht, comp_zero, read_zero]
    rw [Finset.card_map]
    rw [cube_deg] at ht
    omega

@[reassoc]
public lemma enter_d (h : j + d = i) :
    enter e d X i j ≫ (seqComplex e X).d j (j+1) =
      ((whole e d).obj X).d i (i+1) ≫ enter e d X (i+1) (j+1) := by
  apply (cube ℕ).π_ext
  intro t _
  have ht : t.map e.toEmbedding ⊆ block e (t.sup id + 1) :=
    Finset.map_subset_map.mpr fun _ hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [Category.assoc, Cell.d_π, Cell.comp_δ, Category.assoc,
    enter_π _ _ _ _ _ (by omega), d_read _ _ _ _ _ _ ht]
  simp_rw [enter_π _ _ _ _ _ h]
  exact ((cubeEmb e).δ_lower X (cubeEmb_lower e) _ t).symm

@[reassoc]
public lemma enter_naturality (h : j + d = i) {X Y : Finset ι ⥤ C} (f : X ⟶ Y) :
    ((whole e d).map f).f i ≫ enter e d Y i j =
      enter e d X i j ≫ ((cube ℕ).cochainMap (Functor.whiskerLeft (along e) f)).f j := by
  let g : seqPull e X ⟶ seqPull e Y := Functor.whiskerLeft (along e) f
  change _ = enter e d X i j ≫ ((cube ℕ).cochainMap g).f j
  apply (cube ℕ).π_ext
  intro t _
  rw [Category.assoc, enter_π _ _ _ _ _ h, map_read, Category.assoc,
    Cell.cochainMap_π, enter_π_assoc _ _ _ _ _ h]
  rfl

public lemma isIso_enter (h : j + d = i) (hz : IsZero (X.obj ∅)) :
    IsIso (enter e d X i j) := by
  refine isIso_of_yoneda_map_bijective _ fun A => ⟨?_,?_⟩
  · intro f g hfg
    change f ≫ enter e d X i j = g ≫ enter e d X i j at hfg
    refine read_ext e d X i fun s hs hi => ?_
    obtain ⟨-,t,rfl⟩ := (visible_iff e s).mp hs
    rw [← enter_π _ _ _ _ _ h, ← Category.assoc, hfg, Category.assoc]
  · intro f
    let p := (cubeEmb e).pad (A := fun s => (A ⟶ X.obj s)) fun t =>
      f ≫ (cube ℕ).π (seqPull e X) j t
    obtain ⟨g,hg⟩ := read_lift e d X i fun s _ _ => p s
    refine ⟨g, ?_⟩
    change g ≫ enter e d X i j = f
    apply (cube ℕ).π_ext
    intro t ht
    rcases t.eq_empty_or_nonempty with rfl|hne
    · have h' : IsZero ((seqPull e X).obj ∅) := by
        change IsZero (X.obj (Finset.map e.toEmbedding ∅))
        rwa [Finset.map_empty]
      exact h'.eq_of_tgt ..
    rw [Category.assoc, enter_π _ _ _ _ _ h, hg]
    · exact (cubeEmb e).pad_apply (A := fun s => (A ⟶ X.obj s)) _ t
    · exact (visible_iff e _).mpr ⟨hne.map,t,rfl⟩
    · rw [Finset.card_map]
      rw [cube_deg] at ht; omega

@[expose] public section

/-- The comparison (cell grading = cardinality). -/
def ascent : (whole e 0).obj X ⟶ seqComplex e X where
  f n := enter e 0 X n n
  comm' i j hij := by
    obtain rfl : i+1 = j := hij
    exact enter_d _ _ _ _ _ (add_zero i)

/-- The comparison (grading shifted down by one, positively). -/
def ascentDown : (whole e (-1)).obj X ⟶ CochainComplex.down.obj (seqComplex e X) where
  f n := enter e (-1) X n (n+1)
  comm' i j hij := by
    obtain rfl : i+1 = j := hij
    exact enter_d e (-1) X i (i+1) (by omega)

lemma isIso_ascent (hz : IsZero (X.obj ∅)) : IsIso (ascent e X) :=
  haveI : ∀ n, IsIso ((ascent e X).f n) :=
    fun n => isIso_enter e 0 X n n (add_zero n) hz
  Hom.isIso_of_components _

lemma isIso_ascentDown (hz : IsZero (X.obj ∅)) : IsIso (ascentDown e X) :=
  haveI : ∀ n, IsIso ((ascentDown e X).f n) :=
    fun n => isIso_enter e (-1) X n (n+1) (by omega) hz
  Hom.isIso_of_components _

@[reassoc]
lemma ascent_naturality {X Y : Finset ι ⥤ C} (f : X ⟶ Y) :
    (whole e 0).map f ≫ ascent e Y =
      ascent e X ≫ (cube ℕ).cochainMap (Functor.whiskerLeft (along e) f) := by
  ext i; exact enter_naturality e 0 i i (add_zero i) f

@[reassoc]
lemma ascentDown_naturality {X Y : Finset ι ⥤ C} (f : X ⟶ Y) :
    (whole e (-1)).map f ≫ ascentDown e Y =
      ascentDown e X ≫
        CochainComplex.down.map ((cube ℕ).cochainMap (Functor.whiskerLeft (along e) f)) := by
  ext i; exact enter_naturality e (-1) i (i+1) (by omega) f

@[reassoc]
lemma ascent_π (t : Finset ℕ) :
    (ascent e X).f i ≫ (cube ℕ).π (seqPull e X) i t =
      read e 0 X i (t.map e.toEmbedding) :=
  enter_π _ _ _ _ _ (add_zero _) t

@[reassoc]
lemma ascentDown_π (t : Finset ℕ) :
    (ascentDown e X).f i ≫ (cube ℕ).π (seqPull e X) (i+1) t =
      read e (-1) X i (t.map e.toEmbedding) :=
  enter_π _ (-1) _ i (i+1) (by omega) t

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
