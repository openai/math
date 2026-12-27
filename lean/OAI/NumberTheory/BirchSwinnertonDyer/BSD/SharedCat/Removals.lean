module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CubeFr
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.SharedCat

variable {I : Type*} {J : Finset I} {i j : I} {s s' t t' : Subsets J}

/-- Cube edge within a finite set. -/
abbrev AddsFr (i : I) (s t : Subsets J) := Adds i s.1 t.1

namespace AddsFr

lemma le (h : AddsFr i s t) : s ≤ t := h.subset

abbrev hom (h : AddsFr i s t) : s ⟶ t := homOfLE h.le

lemma mem_base (h : AddsFr i s t) : i ∈ J := t.property h.mem

lemma le_src (h : AddsFr i s t) (l : s' ≤ t) (hs : i ∉ s'.1) : s' ≤ s :=
  h.subset_pred l hs

lemma tgt_le (h : AddsFr i s t) (l : s ≤ t') (ht : i ∈ t'.1) : t ≤ t' :=
  fun _ hx => (h.mem_iff.mp hx).elim (fun e => e.symm ▸ ht) (fun e => l e)

lemma tgt_le_tgt (h : AddsFr i s t) (h' : AddsFr i s' t') (l : s ≤ s') : t ≤ t' :=
  h.tgt_le (l.trans h'.le) h'.mem

lemma src_le_src (h : AddsFr i s t) (h' : AddsFr i s' t') (l : t ≤ t') : s ≤ s' :=
  h'.le_src (h.le.trans l) h.notMem

lemma src_unique (h : AddsFr i s t) (h' : AddsFr i s' t) : s = s' :=
  Subtype.ext (Adds.src_unique h h')

lemma tgt_unique (h : AddsFr i s t) (h' : AddsFr i s t') : t = t' :=
  Subtype.ext (Adds.tgt_unique h h')

lemma of_mem (ht : i ∈ t.1) : ∃ s, AddsFr i s t := by
  classical
  exact ⟨⟨_, (Finset.erase_subset _ _).trans t.property⟩, Adds.of_mem ht⟩

lemma of_notMem (hi : i ∈ J) (hs : i ∉ s.1) : ∃ t, AddsFr i s t := by
  classical
  exact ⟨⟨_, Finset.insert_subset hi s.property⟩, Adds.of_notMem hs⟩

variable [LinearOrder I]

lemma inc (h : AddsFr i s t) : (cubeFr J).inc s t = Cube.sign i s.1 := by
  rw [cubeFr_inc, cube_inc, ← h.insert_eq, Cube.inc_insert _ _ h.notMem]

lemma inc_ne (h : AddsFr i s t) : (cubeFr J).inc s t ≠ 0 := by rw [h.inc]; simp

end AddsFr

lemma cubeFr_inc_ne_zero [LinearOrder I] :
    (cubeFr J).inc s t ≠ 0 ↔ ∃ i, AddsFr i s t := by
  constructor
  · rw [cubeFr_inc, cube_inc_ne_zero]
    rintro ⟨i,hs,h⟩
    exact ⟨i, show Adds i s.1 t.1 from h ▸ Adds.of_notMem hs⟩
  · rintro ⟨i,h⟩
    exact h.inc_ne

variable {C D : Type*} [Category* C] [Category* D]

/-- A system of natural removals splitting the insertions in a finite cube. -/
structure Removals (X : Subsets J ⥤ C) where
  r : ∀ {i s t}, AddsFr i s t → (X.obj t ⟶ X.obj s)
  retract : ∀ {i s t} (h : AddsFr i s t), X.map h.hom ≫ r h = 𝟙 _
  naturality : ∀ {i s t s' t'} (h : AddsFr i s t) (h' : AddsFr i s' t') (l : s ≤ s'),
    X.map (homOfLE (h.tgt_le_tgt h' l)) ≫ r h' = r h ≫ X.map (homOfLE l)

namespace Removals

attribute [reassoc] retract naturality

variable {X : Subsets J ⥤ C} (R : Removals X)

/-- Apply a functor to removals. -/
def map (F : C ⥤ D) : Removals (X ⋙ F) where
  r h := F.map (R.r h)
  retract h := by simpa using! congrArg F.map (R.retract h)
  naturality h h' l := by simpa using! congrArg F.map (R.naturality h h' l)

variable [Preadditive C]

open Classical in
def projAux (i : I) (t : Subsets J) : X.obj t ⟶ X.obj t :=
  if h : ∃ s, AddsFr i s t then
    𝟙 _ - R.r h.choose_spec ≫ X.map h.choose_spec.hom
  else 0

lemma projAux_zero (ht : i ∉ t.1) : R.projAux i t = 0 :=
  _root_.dite_eq_right (fun ⟨_,h⟩ => ht h.mem)

lemma projAux_eq (h : AddsFr i s t) :
    R.projAux i t = 𝟙 _ - R.r h ≫ X.map h.hom := by
  have h' : ∃ s, AddsFr i s t := ⟨_,h⟩
  obtain rfl := h.src_unique h'.choose_spec
  exact _root_.dite_eq_left h'

/-- Projection off direction `i` (zero on faces missing the index). -/
def proj (i : I) : X ⟶ X where
  app := R.projAux i
  naturality t t' f := by
    have l := leOfHom f
    by_cases ht : i ∈ t.1
    · obtain ⟨s,h⟩ := AddsFr.of_mem ht
      obtain ⟨s',h'⟩ := AddsFr.of_mem (show i ∈ t'.1 from l ht)
      rw [R.projAux_eq h, R.projAux_eq h', comp_sub, sub_comp, Category.comp_id,
        Category.id_comp, Category.assoc, ← Category.assoc (X.map f)]
      have eq : f = homOfLE (h.tgt_le_tgt h' (h.src_le_src h' l)) := Subsingleton.elim ..
      rw [eq, R.naturality h h' (h.src_le_src h' l), Category.assoc, ← X.map_comp, ← X.map_comp]
      apply congrArg (fun g => _ - (R.r h ≫ X.map g))
      exact Subsingleton.elim ..
    rw [R.projAux_zero ht, zero_comp]
    by_cases ht' : i ∈ t'.1
    · obtain ⟨s',h'⟩ := AddsFr.of_mem ht'
      have eq : f = homOfLE (h'.le_src l ht) ≫ h'.hom := Subsingleton.elim ..
      rw [eq, X.map_comp, Category.assoc, R.projAux_eq h', comp_sub, Category.comp_id,
        ← Category.assoc (X.map h'.hom), R.retract h', Category.id_comp, sub_self, comp_zero]
    · rw [R.projAux_zero ht', comp_zero]

lemma proj_zero (ht : i ∉ t.1) : (R.proj i).app t = 0 := R.projAux_zero ht

lemma proj_eq (h : AddsFr i s t) :
    (R.proj i).app t = 𝟙 _ - R.r h ≫ X.map h.hom :=
  R.projAux_eq h

/-- Ordered product of projections. -/
def residual : List I → (X ⟶ X)
  | [] => 𝟙 _
  | i::l => R.proj i ≫ residual l

@[simp] lemma residual_nil : R.residual [] = 𝟙 _ := rfl

lemma residual_cons (i : I) (l) :
    R.residual (i::l) = R.proj i ≫ R.residual l := rfl

@[simp] lemma residual_singleton (i : I) : R.residual [i] = R.proj i := by
  simp [residual_cons]

lemma residual_append (l k : List I) :
    R.residual (l ++ k) = R.residual l ≫ R.residual k := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [residual_cons, ih]

lemma residual_zero {l : List I} (hi : i ∈ l) (ht : i ∉ t.1) :
    (R.residual l).app t = 0 := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [residual_cons, NatTrans.comp_app]
    rcases List.mem_cons.mp hi with (rfl|h)
    · rw [R.proj_zero ht, zero_comp]
    · rw [ih h, comp_zero]

@[reassoc] lemma map_residual_eq_zero {l : List I} (hi : i ∈ l) (hs : i ∉ s.1) (f : s ⟶ t) :
    X.map f ≫ (R.residual l).app t = 0 := by
  rw [(R.residual l).naturality f, R.residual_zero hi hs, zero_comp]

/-- Split quotient: maps killing the specified insertion images factor. -/
lemma residual_comp {l : List I} (ht : ∀ i ∈ l, i ∈ t.1) {Y : C} (f : X.obj t ⟶ Y)
    (hf : ∀ ⦃i⦄, i ∈ l → ∀ ⦃s⦄ (h : AddsFr i s t), X.map h.hom ≫ f = 0) :
    (R.residual l).app t ≫ f = f := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi : i ∈ i::l := List.mem_cons_self
    obtain ⟨s,h⟩ := AddsFr.of_mem (ht i hi)
    rw [residual_cons, NatTrans.comp_app, Category.assoc, ih, R.proj_eq h, sub_comp,
      Category.id_comp, Category.assoc, hf hi h, comp_zero, sub_zero]
    · exact fun j hj => ht j (List.mem_cons_of_mem _ hj)
    · exact fun _ hj => hf (List.mem_cons_of_mem _ hj)

/-- Absorption, independent of the choices of removals. -/
@[reassoc] lemma residual_comp_residual (R' : Removals X) {l k} (h : l ⊆ k) :
    R.residual l ≫ R'.residual k = R'.residual k := by
  ext t
  rw [NatTrans.comp_app]
  by_cases ht : ∀ i ∈ l, i ∈ t.1
  · exact R.residual_comp ht _ (fun _ hi _ e => R'.map_residual_eq_zero (h hi) e.notMem _)
  push Not at ht
  obtain ⟨i,hi,p⟩ := ht
  rw [R'.residual_zero (h hi) p, comp_zero]

@[reassoc] lemma residual_idem (l) :
    R.residual l ≫ R.residual l = R.residual l := R.residual_comp_residual R (fun _ hi => hi)

@[reassoc] lemma residual_app_idem (l) (t) :
    (R.residual l).app t ≫ (R.residual l).app t = (R.residual l).app t :=
  NatTrans.congr_app (R.residual_idem l) t

/-- Recursive splitting difference. -/
lemma residual_step (h : AddsFr i s t) (l) :
    (R.residual (i :: l)).app t =
      (R.residual l).app t - R.r h ≫ (R.residual l).app s ≫ X.map h.hom := by
  rw [residual_cons, NatTrans.comp_app, R.proj_eq h, sub_comp, Category.id_comp,
    Category.assoc, (R.residual l).naturality]

@[reassoc] lemma residual_absorb_step (i) (l) :
    R.residual (i :: l) ≫ R.residual l = R.residual (i :: l) := by
  rw [residual_cons, Category.assoc, residual_idem]

section
variable [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma proj_map (i : I) :
    (R.map F).proj i = Functor.whiskerRight (R.proj i) F := by
  ext t
  change _ = F.map ((R.proj i).app t)
  by_cases ht : i ∈ t.1
  · obtain ⟨s,h⟩ := AddsFr.of_mem ht
    rw [R.proj_eq h, (R.map F).proj_eq h, F.map_sub, F.map_id, F.map_comp]
    rfl
  · rw [R.proj_zero ht, (R.map F).proj_zero ht, F.map_zero]

lemma residual_map (l) :
    (R.map F).residual l = Functor.whiskerRight (R.residual l) F := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [residual_cons, ih, R.proj_map]

end

end Removals


namespace Removals

variable {X Y Z : Subsets J ⥤ C}

/-- A morphism of diagrams intertwines the removals. -/
structure Rel (R : Removals X) (S : Removals Y) (f : X ⟶ Y) : Prop where
  comm {i : I} {s t : Subsets J} (h : AddsFr i s t) : R.r h ≫ f.app s = f.app t ≫ S.r h

namespace Rel

attribute [reassoc] comm

variable {R : Removals X} {S : Removals Y} {U : Removals Z} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma id (R : Removals X) : Rel R R (𝟙 _) where comm := by simp

lemma comp (hf : Rel R S f) (hg : Rel S U g) : Rel R U (f ≫ g) where
  comm h := by simp only [NatTrans.comp_app, hf.comm_assoc h, hg.comm h, Category.assoc]

lemma map (F : C ⥤ D) (hf : Rel R S f) :
    Rel (R.map F) (S.map F) (Functor.whiskerRight f F) where
  comm h := by simpa using! congrArg F.map (hf.comm h)

variable [Preadditive C]

@[reassoc] lemma proj (hf : Rel R S f) (i : I) : R.proj i ≫ f = f ≫ S.proj i := by
  ext t
  rw [NatTrans.comp_app, NatTrans.comp_app]
  by_cases ht : i ∈ t.1
  · obtain ⟨s,h⟩ := AddsFr.of_mem ht
    rw [R.proj_eq h, S.proj_eq h, sub_comp, comp_sub, Category.id_comp,
      Category.comp_id, Category.assoc, f.naturality, hf.comm_assoc]
  · rw [R.proj_zero ht, S.proj_zero ht, zero_comp, comp_zero]

@[reassoc] lemma residual (hf : Rel R S f) (l) : R.residual l ≫ f = f ≫ S.residual l := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    rw [residual_cons, residual_cons, Category.assoc, ih, hf.proj_assoc]

@[reassoc] lemma residual_app (hf : Rel R S f) (l t) :
    (R.residual l).app t ≫ f.app t = f.app t ≫ (S.residual l).app t :=
  NatTrans.congr_app (hf.residual l) t

end Rel
end Removals
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
