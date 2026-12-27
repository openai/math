module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System

/-!
# Sectors on the formal face

Use `Stars.FaceLimit` for the face completion. Here we induce sectors on
the limit cones; no subdivision needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

variable [Preadditive C] {X Y : Slice p C}

/-- The underlying star system. -/
abbrev Laws.system (l : X.Laws) : Test p ⥤ C where
  obj := X.obj
  map f := X.arr (leOfHom f)
  map_id := l.arr_refl
  map_comp _ _ := l.arr_trans _ _

def Hom.toNat (f : X ⟶ Y) (l : X.Laws) (m : Y.Laws) : l.system ⟶ m.system where
  app := f.app
  naturality _ _ _ := f.arr _

/-- A formal-face completion of a slice. -/
abbrev Completion (l : X.Laws) := FaceLimit l.system

namespace Completion

variable {l : X.Laws} (F : Completion l)
variable {I J : Finset ι} {s : Set (ι → ℝ)} {Z : C}

/-- Evaluate at a test containing the face. -/
def eval (a : Test p) (h : I ⊆ a.face) : F.diagram.obj I ⟶ X.obj a := F.proj a h

@[reassoc (attr := simp)]
lemma map_eval (f : I ⟶ J) (a : Test p) (h : J ⊆ a.face) :
    F.diagram.map f ≫ F.eval a h = F.eval a ((leOfHom f).trans h) :=
  F.map_proj (leOfHom f) a h

@[reassoc]
lemma eval_arr {a b : Test p} (h : I ⊆ a.face) (r : a ≤ b) :
    F.eval a h ≫ X.arr r = F.eval b (h.trans r.1) :=
  F.proj_map (homOfLE r) h

lemma eval_ext {f g : Z ⟶ F.diagram.obj I}
    (h : ∀ (a : Test p) (ha : a.face = I), f ≫ F.eval a ha.ge = g ≫ F.eval a ha.ge) :
    f = g := F.hom_ext h

lemma exists_sector (I : Finset ι) :
    ∃ cut : Set (ι → ℝ) → (F.diagram.obj I ⟶ F.diagram.obj I),
      ∀ ⦃s⦄, IsSector I s → ∀ (a : Test p) (h : I ⊆ a.face),
      cut s ≫ F.eval a h = F.eval a h ≫ X.cut a s := by
  have H (s) : ∃ g : F.diagram.obj I ⟶ F.diagram.obj I,
      IsSector I s → ∀ (a : Test p) (h : I ⊆ a.face),
      g ≫ F.eval a h = F.eval a h ≫ X.cut a s := by
    obtain rfl|hne := I.eq_empty_or_nonempty
    · exact ⟨0, fun _ _ _ => F.empty.eq_of_src ..⟩
    by_cases hs : IsSector I s
    · obtain ⟨g,hg⟩ := F.postExists hne
        (fun a h => F.eval a h ≫ X.cut a s) (by
          intro a b f h
          change _ ≫ X.arr (leOfHom f) = _
          rw [Category.assoc,l.cut_arr (leOfHom f) (hs.mono h),F.eval_arr_assoc])
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h => (hs h).elim⟩
  choose cut hc using H
  exact ⟨cut,hc⟩

/-- The sector action on the formal face. -/
def sector (I : Finset ι) : SectorProj I (F.diagram.obj I) := by
  let c := (F.exists_sector I).choose
  have w : ∀ ⦃s⦄, IsSector I s → ∀ (a : Test p) (h : I ⊆ a.face),
      c s ≫ F.eval a h = F.eval a h ≫ X.cut a s :=
    (F.exists_sector I).choose_spec
  exact {
    cut := c
    empty := F.eval_ext fun a _ => by rw [w .empty,l.cut_empty,comp_zero,zero_comp]
    inter := fun hs ht => F.eval_ext fun a ha => by
      rw [w (hs.inter ht),l.cut_inter (hs.mono ha.ge) (ht.mono ha.ge),Category.assoc,w ht,
        ← Category.assoc (c _) _ (X.cut _ _),w hs,Category.assoc]
    compl := fun hs => F.eval_ext fun a ha => by
      rw [w hs.compl,Preadditive.sub_comp,w .univ,w hs,l.cut_compl (hs.mono ha.ge),
        l.cut_univ,Preadditive.comp_sub]
    univ := F.eval_ext fun a _ => by rw [w .univ,l.cut_univ,Category.comp_id,Category.id_comp]
  }

@[reassoc]
lemma sector_eval (hs : IsSector I s) (a : Test p) (h : I ⊆ a.face) :
    (F.sector I).cut s ≫ F.eval a h = F.eval a h ≫ X.cut a s :=
  (F.exists_sector I).choose_spec hs a h

@[reassoc]
lemma sector_map (hs : IsSector I s) (f : I ⟶ J) :
    (F.sector I).cut s ≫ F.diagram.map f =
      F.diagram.map f ≫ (F.sector J).cut s := by
  refine F.eval_ext fun a _ => ?_
  rw [Category.assoc,F.map_eval,F.sector_eval hs,
    Category.assoc (F.diagram.map f),F.sector_eval (hs.mono (leOfHom f)),F.map_eval_assoc]

@[reassoc]
lemma sector_eval_zero (hs : IsSector I s) (a : Test p) (h : I ⊆ a.face)
    (hd : Disjoint s a.times) :
    (F.sector I).cut s ≫ F.eval a h = 0 := by
  rw [F.sector_eval hs,l.support (hs.mono h) hd,comp_zero]

@[reassoc]
lemma sector_eval_self (hs : IsSector I s) (a : Test p) (h : I ⊆ a.face)
    (hc : a.times ⊆ s) :
    (F.sector I).cut s ≫ F.eval a h = F.eval a h := by
  rw [F.sector_eval hs,l.cut_eq_id (hs.mono h) hc,Category.comp_id]

lemma sector_fixed_iff (hs : IsSector I s) (g : Z ⟶ F.diagram.obj I) :
    g ≫ (F.sector I).cut s = g ↔ ∀ (a : Test p) (h : I ⊆ a.face),
      (g ≫ F.eval a h) ≫ X.cut a s = g ≫ F.eval a h := by
  constructor
  · intro e a h
    rw [Category.assoc, ← F.sector_eval hs, ← Category.assoc,e]
  · intro e
    exact F.eval_ext fun a h => by
      rw [Category.assoc,F.sector_eval hs, ← Category.assoc,e]

variable {m : Y.Laws} (G : Completion m)

/-- Map on formal faces. -/
def morph (f : X ⟶ Y) : F.diagram ⟶ G.diagram := F.map G (f.toNat l m)

@[reassoc (attr := simp)]
lemma morph_eval (f : X ⟶ Y) (a : Test p) (h : I ⊆ a.face) :
    (F.morph G f).app I ≫ G.eval a h = F.eval a h ≫ f.app a :=
  F.map_app_proj G (f.toNat l m) _ a h

@[simp] lemma morph_id : F.morph F (𝟙 X) = 𝟙 _ :=
  F.map_id

lemma morph_comp {V : Slice p C} {n : V.Laws} (H : Completion n)
    (f : X ⟶ Y) (g : Y ⟶ V) :
    F.morph H (f ≫ g) = F.morph G f ≫ G.morph H g :=
  F.map_comp G H (f.toNat _ _) (g.toNat _ _)

@[reassoc]
lemma sector_morph (hs : IsSector I s) (f : X ⟶ Y) :
    (F.sector I).cut s ≫ (F.morph G f).app I =
      (F.morph G f).app I ≫ (G.sector I).cut s := by
  refine G.eval_ext fun a h => ?_
  rw [Category.assoc, F.morph_eval, F.sector_eval_assoc hs,
    Category.assoc ((F.morph G _).app _), G.sector_eval hs, F.morph_eval_assoc, f.cut (hs.mono h.ge)]

end Completion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
