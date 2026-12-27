module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBig.FaceBig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Embedding.ClosedMap

/-!
# Infinite simplex: comparison with cubes and order-preserving renaming
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.FaceBig

universe w
variable {I J : Type w} [LinearOrder I] [LinearOrder J]
variable {C : Type*} [Category* C] [Preadditive C] [HasProducts.{w} C]

/-! ## Comparison with cube -/

def punct : Cell.Embedding (cell (I := I) Set.univ) (cube I) where
  e := OrderEmbedding.subtype _
  deg _ := rfl
  inc _ _ := rfl

lemma punct_upper : (punct (I := I)).Upper := by
  apply Cell.Embedding.upper
  rintro a b h ⟨i, rfl⟩
  exact ⟨⟨b, Set.subset_univ _, i.property.2.mono h⟩, rfl⟩

def toCube (X : Finset I ⥤ C) : co Set.univ X ⟶ (cube I).cochain X :=
  punct.incl X punct_upper

@[reassoc]
lemma toCube_naturality {X Y : Finset I ⥤ C} (f : X ⟶ Y) :
    (functor Set.univ).map f ≫ toCube Y = toCube X ≫ (cube I).cochainMap f :=
  punct.incl_naturality punct_upper f

@[reassoc]
lemma toCube_π (X : Finset I ⥤ C) (n) (i) (hi : i.Nonempty) :
    (toCube X).f n ≫ (cube I).π X n i =
      π Set.univ X n ⟨i, Set.subset_univ _, hi⟩ :=
  punct.incl_π X punct_upper n ⟨i, Set.subset_univ _, hi⟩

@[reassoc]
lemma toCube_ν (X : Finset I ⥤ C) (i) :
    (toCube X).f 1 ≫ (cube I).π X 1 {i} = ν Set.univ X i (Set.mem_univ _) :=
  toCube_π X 1 {i} (Finset.singleton_nonempty i)

lemma toCube_isIso (X : Finset I ⥤ C) (h : IsZero (X.obj ∅)) : IsIso (toCube X) := by
  have hn (n) : IsIso ((toCube X).f n) := by
    refine ⟨punct.resTerm X n, punct.inclTerm_resTerm X n, ?_⟩
    apply Cell.π_ext
    intro i _
    rcases i.eq_empty_or_nonempty with rfl|hi
    · exact h.eq_of_tgt _ _
    erw [Category.assoc, toCube_π X n i hi, Category.id_comp]
    exact punct.resTerm_π X n _
  exact HomologicalComplex.Hom.isIso_of_components _

/-! ## Reindexing -/

variable (e : I ↪o J)

lemma sign_map (i : I) (s : Finset I) :
    Cube.sign (e i) (s.map e.toEmbedding) = Cube.sign i s := by
  unfold Cube.sign
  rw [Finset.filter_map, Finset.card_map]
  congr 2
  ext
  simp

lemma inc_map (s t : Finset I) :
    Cube.inc (s.map e.toEmbedding) (t.map e.toEmbedding) = Cube.inc s t := by
  by_cases h : Cube.inc s t = 0
  · rw [h]
    by_contra hn
    obtain ⟨j, hj, he⟩ := Cube.inc_ne_zero.mp hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (by rw [← he]; simp : j ∈ t.map e.toEmbedding)
    rw [← Finset.map_insert, Finset.map_inj] at he
    exact Cube.inc_ne_zero.mpr ⟨i, fun hi => hj (Finset.mem_map.mpr ⟨_, hi, rfl⟩), he⟩ h
  · obtain ⟨i, hi, rfl⟩ := Cube.inc_ne_zero.mp h
    rw [Finset.map_insert, Cube.inc_insert _ _ (by simp [hi]), Cube.inc_insert _ _ hi]
    exact sign_map ..

def rename : Finset I ⥤ Finset J :=
  (show Monotone (Finset.map e.toEmbedding) from fun _ _ => Finset.map_subset_map.mpr).functor

def renameFace (i : Face (Set.univ : Set I)) : Face (Set.range e) :=
  ⟨i.val.map e.toEmbedding, by
    intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact ⟨_, rfl⟩,
    i.property.2.map⟩

lemma renameFace_bijective : Function.Bijective (renameFace e) := by
  constructor
  · intro i j h
    exact Subtype.ext (Finset.map_injective e.toEmbedding (congrArg Subtype.val h))
  · rintro ⟨j, hj, hne⟩
    let i := j.preimage e e.injective.injOn
    have h : i.map e.toEmbedding = j := by
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact Finset.mem_preimage.mp hy
      · intro hx
        obtain ⟨y, rfl⟩ := hj hx
        exact ⟨y, Finset.mem_preimage.mpr hx, rfl⟩
    rw [← h, Finset.map_nonempty] at hne
    exact ⟨⟨i, Set.subset_univ _, hne⟩, Subtype.ext h⟩

def renameCell : Cell.FaceMap (cell (I := I) Set.univ) (cell (Set.range e)) where
  toFun := renameFace e
  mono := fun _ _ => Finset.map_subset_map.mpr
  deg _ := (congrArg Nat.cast (Finset.card_map ..)).symm
  inc _ := (inc_map ..).symm
  bij i := by
    refine ⟨fun _ => Finset.map_subset_map.mpr, (renameFace_bijective _).injective.injOn, ?_⟩
    intro j hj
    obtain ⟨j, rfl⟩ := (renameFace_bijective _).surjective j
    exact ⟨j, Finset.map_subset_map.mp hj, rfl⟩

def reindex (X : Finset J ⥤ C) : co (Set.range e) X ⟶ co Set.univ (rename e ⋙ X) :=
  (renameCell e).res (incl _ ⋙ X)

instance (X : Finset J ⥤ C) : IsIso (reindex e X) :=
  (renameCell e).isIso_res (renameFace_bijective _) (incl _ ⋙ X)

@[reassoc]
lemma reindex_naturality {X Y : Finset J ⥤ C} (f : X ⟶ Y) :
    (functor (Set.range e)).map f ≫ reindex e Y =
      reindex e X ≫ (functor Set.univ).map (Functor.whiskerLeft (rename e) f) :=
  (renameCell e).res_naturality (Functor.whiskerLeft _ f)

@[reassoc]
lemma reindex_π (X : Finset J ⥤ C) (n i) :
    (reindex e X).f n ≫ π Set.univ (rename e ⋙ X) n i =
      π _ X n (renameFace e i) :=
  (renameCell e).res_π (incl _ ⋙ X) n i

def renameVert (i : I) : ({e i} : Finset J) ⟶ (rename e).obj {i} :=
  homOfLE (Finset.map_singleton e.toEmbedding i).ge

@[reassoc]
lemma reindex_ν (X : Finset J ⥤ C) (i : I) :
    (reindex e X).f 1 ≫ ν Set.univ (rename e ⋙ X) i (Set.mem_univ _) =
      ν _ X (e i) (Set.mem_range_self _) ≫ X.map (renameVert e i) := by
  unfold ν
  erw [reindex_π]
  have h (a b : Face (Set.range e)) (he : a = b) :
      π _ X 1 a = π _ X 1 b ≫ X.map (homOfLE (show b.val ≤ a.val by subst b; rfl)) := by
    subst b; simp
  exact h _ _ (Subtype.ext <| Finset.map_singleton ..)

/-! ## Vertex lift into cube -/

variable (X : Finset I ⥤ C)

/-- Build a degree-one cochain in the cube from its components. -/
def vertices {A : C} (g : ∀ i, A ⟶ X.obj {i}) : A ⟶ ((cube I).cochain X).X 1 :=
  vertexLift Set.univ X (fun i _ => g i) ≫ (toCube X).f 1

@[reassoc]
lemma vertices_π {A : C} (g : ∀ i, A ⟶ X.obj {i}) (i) :
    vertices X g ≫ (cube I).π X 1 {i} = g i := by
  rw [vertices, Category.assoc, toCube_ν, vertexLift_ν]

lemma vertices_ext {A : C} {f g : A ⟶ ((cube I).cochain X).X 1}
    (h : ∀ i, f ≫ (cube I).π X 1 {i} = g ≫ (cube I).π X 1 {i}) : f = g := by
  apply Cell.π_ext
  intro a ha
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by simpa using ha : a.card = 1)
  exact h i

lemma vertices_cycle {A : C} (g : ∀ i, A ⟶ X.obj {i})
    (h : ∀ i j, i < j → (g i ≫ X.map fst : _ ⟶ X.obj {i, j}) = g j ≫ X.map snd) :
    vertices X g ≫ ((cube I).cochain X).d 1 2 = 0 := by
  rw [vertices, Category.assoc, (toCube X).comm]
  rw [← Category.assoc, vertexLift_cycle, zero_comp]
  exact fun i j _ _ => h i j

end BSD.SharedCat.FaceBig

end OAI.NumberTheory.BirchSwinnertonDyer
