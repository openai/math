module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Positive simplex on a possibly infinite block

Definitionally compatible with `faceCochain 0`. See:

* `FaceBig.functor` and `FaceBig.res`,
* vertex lifting and cycle test,
* `FaceBig.over` for changing category.

Companion limit API and cube comparison elsewhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.FaceBig

universe w
variable {I : Type w} {s t u : Set I}

abbrev Face (s : Set I) := {i : Finset I // (i : Set I) ⊆ s ∧ i.Nonempty}

def incl (s : Set I) : Face s ⥤ Finset I :=
  (show Monotone (fun i : Face s => i.val) from fun _ _ h => h).functor

variable [LinearOrder I]

def cell (s : Set I) : Cell (Face s) :=
  (cube I).restrict {i | (i : Set I) ⊆ s ∧ i.Nonempty} ⟨fun _ hlo _ hhi _ h =>
    ⟨(Finset.coe_subset.mpr h.2).trans hhi.1, hlo.2.mono h.1⟩⟩

def sub (h : s ⊆ t) : Cell.FaceMap (cell s) (cell t) where
  toFun i := ⟨i.val, i.property.1.trans h, i.property.2⟩
  mono := fun _ _ h => h
  deg _ := rfl
  inc _ := rfl
  bij j := by
    refine ⟨fun _ hi => hi,
      fun _ _ _ _ e => Subtype.ext (congrArg (fun z : Face t => z.1) e), ?_⟩
    intro i hi
    exact ⟨⟨i.val, (Finset.coe_subset.mpr hi).trans j.property.1, i.property.2⟩, hi, rfl⟩

variable {C : Type*} [Category* C] [Preadditive C] [HasProducts.{w} C]

def functor (s : Set I) : (Finset I ⥤ C) ⥤ CochainComplex C ℤ :=
  (Functor.whiskeringLeft ..).obj (incl s) ⋙ (cell s).cochainFunctor

example [HasFiniteBiproducts C] (b : Finset I) : functor (C := C) b = faceCochain 0 b := rfl

variable (s) (X : Finset I ⥤ C)

abbrev co : CochainComplex C ℤ := (functor s).obj X

def res {s} (h : s ⊆ t) : co t X ⟶ co s X :=
  (sub h).res (incl t ⋙ X)

example [HasFiniteBiproducts C] {a b : Finset I} (h : a ⊆ b) :
    res X (Finset.coe_subset.mpr h) = (faceRes 0 h).app X := rfl

@[simp]
lemma res_id : res X (Set.Subset.refl s) = 𝟙 _ :=
  Cell.FaceMap.res_id (d := cell s) (incl s ⋙ X)

@[reassoc]
lemma res_trans {s} (h : t ⊆ u) (k : s ⊆ t) :
    res X h ≫ res X k = res X (k.trans h) :=
  ((sub k).res_trans (sub h) (incl u ⋙ X)).symm

def π (n : ℤ) (i : Face s) : (co s X).X n ⟶ X.obj i.val :=
  (cell s).π (incl s ⋙ X) n i

lemma ext {A : C} {n : ℤ} {f g : A ⟶ (co s X).X n}
    (h : ∀ i : Face s, (i.val.card : ℤ) = n → f ≫ π s X n i = g ≫ π s X n i) : f = g :=
  (cell s).π_ext (incl s ⋙ X) h

lemma π_zero (n : ℤ) (i : Face s) (hi : (i.val.card : ℤ) ≠ n) :
    π s X n i = 0 :=
  (cell s).π_zero (incl s ⋙ X) hi

@[reassoc]
lemma res_π {s} (h : s ⊆ t) (n i) : (res X h).f n ≫ π s X n i =
    π t X n (sub h i) := (sub h).res_π _ _ _

@[reassoc]
lemma map_π {X Y : Finset I ⥤ C} (f : X ⟶ Y) (n i) :
    ((functor s).map f).f n ≫ π s Y n i = π s X n i ≫ f.app i.val :=
  (cell s).cochainMap_π (Functor.whiskerLeft _ f) n i

@[reassoc]
lemma res_naturality {s} {X Y : Finset I ⥤ C} (h : s ⊆ t) (f : X ⟶ Y) :
    (functor t).map f ≫ res Y h = res X h ≫ (functor s).map f :=
  (sub h).res_naturality (Functor.whiskerLeft _ f)

lemma isIso_map {X Y : Finset I ⥤ C} (f : X ⟶ Y)
    (hf : ∀ i : Face s, IsIso (f.app i.val)) :
    IsIso ((functor s).map f) := by
  have : IsIso (Functor.whiskerLeft (incl s) f) :=
    (NatTrans.isIso_iff_isIso_app _).mpr hf
  change IsIso ((cell s).cochainFunctor.map (Functor.whiskerLeft (incl s) f))
  infer_instance

def lift {A : C} (n : ℤ)
    (g : ∀ i : Face s, (i.val.card : ℤ) = n → (A ⟶ X.obj i.val)) :
    A ⟶ (co s X).X n :=
  (cell s).lift (incl s ⋙ X) n g

@[reassoc]
lemma lift_π {A : C} (n : ℤ)
    (g : ∀ i : Face s, (i.val.card : ℤ) = n → (A ⟶ X.obj i.val)) (i) (hi) :
    lift s X n g ≫ π s X n i = g i hi :=
  (cell s).lift_π (incl s ⋙ X) g i hi

lemma below (n : ℤ) (h : n ≤ 0) : IsZero ((co s X).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply ext
  intro i hi
  have := i.property.2.card_pos
  omega

/-! ## Vertices -/

def vert {s} (i : I) (hi : i ∈ s) : Face s :=
  ⟨{i}, by simpa using hi, Finset.singleton_nonempty i⟩

def ν (i : I) (hi : i ∈ s) : (co s X).X 1 ⟶ X.obj {i} :=
  π s X 1 (vert i hi)

@[reassoc]
lemma map_ν {X Y : Finset I ⥤ C} (f : X ⟶ Y) (i : I) (hi : i ∈ s) :
    ((functor s).map f).f 1 ≫ ν s Y i hi = ν s X i hi ≫ f.app {i} :=
  map_π s f _ _

@[reassoc]
lemma res_ν {s} (h : s ⊆ t) (i : I) (hi : i ∈ s) :
    (res X h).f 1 ≫ ν s X i hi = ν t X i (h hi) :=
  res_π X h _ _

lemma ν_ext {A : C} {f g : A ⟶ (co s X).X 1}
    (h : ∀ i hi, f ≫ ν s X i hi = g ≫ ν s X i hi) : f = g := by
  apply ext
  rintro ⟨a, ha, _⟩ (hc : (a.card : ℤ) = 1)
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : a.card = 1)
  exact h i (ha <| Finset.mem_singleton_self _)

def vertexLift {A : C} (g : ∀ i ∈ s, A ⟶ X.obj {i}) :
    A ⟶ (co s X).X 1 :=
  lift s X 1 fun a _ =>
    g (a.val.min' a.property.2) (a.property.1 (Finset.min'_mem ..)) ≫
      X.map (homOfLE (Finset.singleton_subset_iff.mpr <| Finset.min'_mem ..))

@[reassoc]
lemma vertexLift_ν {A : C} (g : ∀ i ∈ s, A ⟶ X.obj {i}) (i hi) :
    vertexLift s X g ≫ ν s X i hi = g i hi := by
  unfold vertexLift ν
  erw [lift_π _ _ _ _ _ (by simp [vert])]
  have r (j : I) (e : j = i) (hj : j ∈ s) (h : ({j} : Finset I) ≤ {i}) :
      g j hj ≫ X.map (homOfLE h) = g i hi := by subst j; simp
  exact r _ (Finset.min'_singleton _) _ _

def pair {s} (i j : I) (hi : i ∈ s) (hj : j ∈ s) : Face s :=
  ⟨{i, j}, by simp [Set.insert_subset_iff, hi, hj], Finset.insert_nonempty ..⟩

def fst {i j : I} : ({i} : Finset I) ⟶ {i, j} := homOfLE (Finset.singleton_subset_iff.mpr (by simp))

def snd {i j : I} : ({j} : Finset I) ⟶ {i, j} := homOfLE <| Finset.subset_insert _ _

lemma d_pair (i j : I) (hi : i ∈ s) (hj : j ∈ s) (h : i < j) :
    ((co s X).d 1 2 ≫ π s X 2 (pair i j hi hj) : _ ⟶ X.obj {i, j}) =
    ν s X i hi ≫ X.map fst - ν s X j hj ≫ X.map snd := by
  let p := pair i j hi hj
  let a := vert i hi
  let b := vert j hj
  have hne : a ≠ b := fun e => h.ne (Finset.singleton_inj.mp (congrArg Subtype.val e))
  have ha : a ≤ p := leOfHom (@fst _ _ i j)
  have hb : b ≤ p := leOfHom (@snd _ _ i j)
  have ia : (cell s).inc a p = 1 := by
    change Cube.inc {i} {i, j} = 1
    rw [Finset.pair_comm, Cube.inc_insert _ _ (by simp [h.ne'])]
    simp [Cube.sign, Finset.filter_singleton, h.not_gt]
  have ib : (cell s).inc b p = -1 := by
    change Cube.inc {j} {i, j} = -1
    rw [Cube.inc_insert _ _ (by simp [h.ne])]
    simp [Cube.sign, Finset.filter_singleton, h]
  refine ((cell s).d_π (incl s ⋙ X) 1 p).trans ?_
  rw [Cell.δ_eq_sum _ _ _ _ {a, b} ?_, Finset.sum_pair hne, Cell.edge_of_le _ _ ha,
    Cell.edge_of_le _ _ hb, ia, ib, one_smul, neg_smul, one_smul,
    Preadditive.comp_neg]
  · exact (sub_eq_add_neg ..).symm
  · intro c hc
    have hn := (cell s).mem_faces.mp hc
    have hcp : c.val ⊆ {i, j} := (cell s).le hn
    have hd : (c.val.card : ℤ) + 1 = ({i, j} : Finset I).card := (cell s).step hn
    rw [Finset.card_pair h.ne] at hd
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : c.val.card = 1)
    rw [hx, Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hcp
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hcp with rfl|rfl
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hx)

lemma vertexLift_cycle {A : C} (g : ∀ i ∈ s, A ⟶ X.obj {i})
    (h : ∀ i j hi hj, i < j →
        (g i hi ≫ X.map fst : _ ⟶ X.obj {i, j}) = g j hj ≫ X.map snd) :
    vertexLift s X g ≫ (co s X).d 1 2 = 0 := by
  apply ext
  intro c hc
  have hp : ∃ i j, i < j ∧ c.val = {i, j} := by
    obtain ⟨i, j, hne, e⟩ := Finset.card_eq_two.mp (by omega : c.val.card = 2)
    rcases hne.lt_or_gt with l|l
    · exact ⟨_, _, l, e⟩
    · exact ⟨_, _, l, e.trans (Finset.pair_comm ..)⟩
  obtain ⟨i, j, l, e⟩ := hp
  have hi := c.property.1 (by rw [e]; simp : i ∈ c.val)
  have hj := c.property.1 (by rw [e]; simp : j ∈ c.val)
  rw [show c = pair i j hi hj from Subtype.ext e, Category.assoc, zero_comp]
  erw [d_pair s X i j hi hj l, Preadditive.comp_sub, vertexLift_ν_assoc,
    vertexLift_ν_assoc, h i j hi hj l, sub_self]

/-! ## Over a change of category -/

variable {s X} {D : Type*} [Category* D] [Preadditive D] [HasProducts.{w} D]
variable {Y : Finset I ⥤ D} (F : C ⥤ D) [F.Additive]

def compare (s : Set I) (X : Finset I ⥤ C) :
    (F.mapHomologicalComplex _).obj (co s X) ⟶ co s (X ⋙ F) :=
  (cell s).cochainComparison F (incl s ⋙ X)

def over (h : t ⊆ s) (f : X ⋙ F ⟶ Y) :
    (F.mapHomologicalComplex _).obj (co s X) ⟶ co t Y :=
  compare F s X ≫ res _ h ≫ (functor t).map f

@[reassoc]
lemma compare_π (s : Set I) (X : Finset I ⥤ C) (n i) :
    (compare F s X).f n ≫ π s (X ⋙ F) n i = F.map (π s X n i) :=
  (cell s).cochainComparison_π F _ n i

@[reassoc]
lemma over_π (h : t ⊆ s) (f : X ⋙ F ⟶ Y) (n i) :
    (over F h f).f n ≫ π t Y n i =
      F.map (π s X n (sub h i)) ≫ f.app i.val := by
  simp only [over, HomologicalComplex.comp_f, Category.assoc, map_π,
    res_π_assoc]
  erw [compare_π_assoc]

@[reassoc]
lemma over_ν (h : t ⊆ s) (f : X ⋙ F ⟶ Y) (i : I) (hi : i ∈ t) :
    (over F h f).f 1 ≫ ν t Y i hi =
      F.map (ν s X i (h hi)) ≫ f.app {i} :=
  over_π F h f 1 (vert i hi)

instance [PreservesLimitsOfSize.{w, w} F] : IsIso (compare F s X) :=
  inferInstanceAs (IsIso ((cell s).cochainIso F (incl s ⋙ X)).hom)

lemma isIso_over [PreservesLimitsOfSize.{w, w} F] (f : X ⋙ F ⟶ Y)
    (hf : ∀ i : Face s, IsIso (f.app i.val)) :
    IsIso (over F (Set.Subset.refl s) f) := by
  have := isIso_map s f hf
  rw [over, res_id]
  infer_instance

lemma over_id {Y : Finset I ⥤ C} (h : t ⊆ s) (f : X ⟶ Y) :
    over (𝟭 C) h (X := X) f = res X h ≫ (functor t).map f := by
  ext n
  apply ext
  intro i _
  erw [over_π, HomologicalComplex.comp_f, Category.assoc, map_π, res_π_assoc]
  rfl

lemma over_comp {E : Type*} [Category* E] [Preadditive E] [HasProducts.{w} E]
    {Z : Finset I ⥤ E} (G : D ⥤ E) [G.Additive] (h : t ⊆ s) (k : u ⊆ t)
    (f : X ⋙ F ⟶ Y) (g : Y ⋙ G ⟶ Z) (a : X ⋙ F ⋙ G ⟶ Z)
    (ha : ∀ i, G.map (f.app i) ≫ g.app i = a.app i) :
    (G.mapHomologicalComplex _).map (over F h f) ≫ over G k g =
      over (F ⋙ G) (k.trans h) a := by
  ext n
  apply ext
  intro i _
  erw [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc,
    over_π, ← G.map_comp_assoc, over_π, G.map_comp_assoc, ha, over_π]
  rfl

lemma over_nat {G : C ⥤ D} [G.Additive] (α : F ⟶ G) (h : t ⊆ s)
    (f : X ⋙ F ⟶ Y) (g : X ⋙ G ⟶ Y)
    (hα : ∀ i, α.app (X.obj i) ≫ g.app i = f.app i) :
    (α.mapHomologicalComplex _).app (co s X) ≫ over G h g =
      over F h f := by
  ext n
  apply ext
  intro i _
  erw [HomologicalComplex.comp_f, Category.assoc, over_π,
    NatTrans.mapHomologicalComplex_app_f, ← α.naturality_assoc, hα, over_π]
  rfl

end BSD.SharedCat.FaceBig

end OAI.NumberTheory.BirchSwinnertonDyer
