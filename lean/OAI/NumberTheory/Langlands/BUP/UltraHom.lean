module

public import OAI.NumberTheory.Langlands.BUP.UltraPre
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Arrows in the pre-localization bulk category
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)
  {X Y Z : K.pre.Obj}

lemma pre_hom_ext {f g : X ⟶ Y}
    (h : ∀ i, (K.eval i).h.map f = (K.eval i).h.map g) : f = g :=
  DGCat.pi_hom_ext (C := C) (X := X.1) (Y := Y.1) h

lemma pre_hom_exists (f : ∀ i, X.1 i ⟶ Y.1 i) :
    ∃ g : X ⟶ Y, ∀ i, (K.eval i).h.map g = f i :=
  DGCat.pi_hom_exists (C := C) (X := X.1) (Y := Y.1) f

/-- Build a bulk arrow from its components. -/
def hom (f : ∀ i, X.1 i ⟶ Y.1 i) : X ⟶ Y := (K.pre_hom_exists f).choose

@[simp] lemma eval_hom (f : ∀ i, X.1 i ⟶ Y.1 i) (i) :
    (K.eval i).h.map (K.hom (X := X) (Y := Y) f) = f i :=
  (K.pre_hom_exists f).choose_spec i

lemma pre_iso_exists (e : ∀ i, X.1 i ≅ Y.1 i) :
    ∃ t : X ≅ Y, ∀ i, (K.eval i).h.map t.hom = (e i).hom := by
  let f : X ⟶ Y := K.hom fun i => (e i).hom
  let g : Y ⟶ X := K.hom fun i => (e i).inv
  have a : f ≫ g = 𝟙 X := by
    apply K.pre_hom_ext
    intro i
    rw [Functor.map_comp,CategoryTheory.Functor.map_id]
    dsimp [f,g]
    erw [eval_hom,eval_hom,Iso.hom_inv_id]
  have b : g ≫ f = 𝟙 Y := by
    apply K.pre_hom_ext
    intro i
    rw [Functor.map_comp,CategoryTheory.Functor.map_id]
    dsimp [f,g]
    erw [eval_hom,eval_hom,Iso.inv_hom_id]
  exact ⟨⟨f,g,a,b⟩, fun i => K.eval_hom _ _⟩

section
variable [Stable K.pre] [∀ i, Stable (C i)]

lemma tri_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    K.pre.triCat.tri f g ↔ ∀ i, (C i).triCat.tri ((K.eval i).h.map f) ((K.eval i).h.map g) := by
  refine ⟨fun t i => (K.eval i).exact t, fun h => ?_⟩
  obtain ⟨W,k,t⟩ := K.pre.triCat.cone f
  choose e r using fun i => ((K.eval i).exact t).cone_iso (h i)
  obtain ⟨u,v⟩ := K.pre_iso_exists (X := W) (Y := Z) e
  refine t.of_iso (Iso.refl _) (Iso.refl _) u (by simp) ?_
  rw [Iso.refl_hom,Category.id_comp]
  exact K.pre_hom_ext fun i => by rw [Functor.map_comp,v,r]

lemma ext_iff :
    K.pre.triCat.ext X Y Z ↔ ∀ i, (C i).triCat.ext (X.1 i) (Y.1 i) (Z.1 i) := by
  refine ⟨fun t i => t.map (K.eval i).exact, fun h => ?_⟩
  choose f g t using h
  exact ⟨K.hom f, K.hom g, (K.tri_iff ..).mpr fun i => by
    rw [eval_hom,eval_hom]
    exact t i⟩

end

open Filter Limits

/-- Assemble component choices on the ultrafilter. -/
lemma assemble_family {α : I → Type*} [∀ i, Nonempty (α i)] {p : ∀ i, α i → Prop}
    (h : ∀ᶠ i in U.f, ∃ x, p i x) : ∃ a : ∀ i, α i, ∀ᶠ i in U.f, p i (a i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ e => Classical.epsilon_spec e⟩

lemma assemble_hom {p : ∀ i, (X.1 i ⟶ Y.1 i) → Prop}
    (h : ∀ᶠ i in U.f, ∃ x, p i x) : ∃ a : X ⟶ Y, ∀ᶠ i in U.f, p i ((K.eval i).h.map a) := by
  obtain ⟨g,hg⟩ := assemble_family h
  exact ⟨K.hom g,hg.mono fun i e => by simpa⟩

variable {D : TriCat.{0}}

structure EventuallyExact (F : K.pre.Obj ⥤ D) : Prop where
  stable : Stable K.pre
  exact : TriCat.Exact (C := @DGCat.triCat _ stable) F
  kills (A : K.pre.Obj) : (∀ᶠ i in U.f, IsZero (A.1 i)) → IsZero (F.obj A)

namespace EventuallyExact

variable [∀ i, Stable (C i)] {K} {F : K.pre.Obj ⥤ D} (e : K.EventuallyExact F)
include e

lemma map_isIso {f : X ⟶ Y}
    (h : ∀ᶠ i in U.f, IsIso ((K.eval i).h.map f)) : IsIso (F.map f) := by
  let := e.stable
  obtain ⟨A,_,t⟩ := K.pre.triCat.cone f
  exact (e.exact t).iso₁ (e.kills A (h.mono fun i m => ((K.eval i).exact t).iso₁_iff.mp m))

lemma obj_iso (h : ∀ᶠ i in U.f, Nonempty (X.1 i ≅ Y.1 i)) :
    Nonempty (F.obj X ≅ F.obj Y) := by
  obtain ⟨f,hf⟩ := K.assemble_hom (X := X) (Y := Y) (p := fun _ => IsIso)
    (h.mono fun i ⟨u⟩ => ⟨u.hom,inferInstance⟩)
  let := e.map_isIso hf
  exact ⟨asIso (F.map f)⟩

lemma map_eq {f g : X ⟶ Y}
    (h : ∀ᶠ i in U.f, (K.eval i).h.map f = (K.eval i).h.map g) : F.map f = F.map g := by
  classical
  let s : X ⟶ X := K.hom (fun i => if (K.eval i).h.map f = (K.eval i).h.map g then 𝟙 _ else 0)
  have : IsIso (F.map s) := by
    apply e.map_isIso
    filter_upwards [h] with i hi
    rw [eval_hom,ite_eq_left hi]
    exact inferInstanceAs (IsIso (𝟙 (X.1 i)))
  rw [← cancel_epi (F.map s), ← F.map_comp, ← F.map_comp]
  congr 1
  apply K.pre_hom_ext
  intro i
  rw [Functor.map_comp,Functor.map_comp,eval_hom]
  split
  · rename_i e'
    rw [e']
  · change (0 : (K.eval i).h.obj X ⟶ (K.eval i).h.obj X) ≫ _ =
      (0 : (K.eval i).h.obj X ⟶ (K.eval i).h.obj X) ≫ _
    rw [zero_comp,zero_comp]

set_option backward.isDefEq.respectTransparency.types false in
lemma map_tri {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ∀ᶠ i in U.f, (C i).triCat.tri ((K.eval i).h.map f) ((K.eval i).h.map g)) :
    D.tri (F.map f) (F.map g) := by
  let := e.stable
  obtain ⟨W,k,t⟩ := K.pre.triCat.cone f
  have u : ∃ s : W ⟶ Z, ∀ᶠ i in U.f,
      IsIso ((K.eval i).h.map s) ∧ (K.eval i).h.map k ≫ (K.eval i).h.map s = (K.eval i).h.map g := by
    refine K.assemble_hom (X := W) (Y := Z) (p := fun i x =>
      IsIso x ∧ (K.eval i).h.map k ≫ x = (K.eval i).h.map g) ?_
    filter_upwards [h] with i hi
    obtain ⟨s,w⟩ := ((K.eval i).exact t).cone_iso hi
    exact ⟨s.hom,inferInstance,w⟩
  obtain ⟨s,w⟩ := u
  let : IsIso (F.map s) := e.map_isIso (w.mono fun _ y => y.1)
  refine (e.exact t).of_iso (Iso.refl _) (Iso.refl _) (asIso (F.map s)) (by simp) ?_
  rw [Iso.refl_hom,Category.id_comp,asIso_hom,← F.map_comp]
  exact e.map_eq (w.mono fun _ y => by rw [Functor.map_comp,y.2])

lemma obj_ext (h : ∀ᶠ i in U.f, (C i).triCat.ext (X.1 i) (Y.1 i) (Z.1 i)) :
    D.ext (F.obj X) (F.obj Y) (F.obj Z) := by
  obtain ⟨f,hf⟩ := K.assemble_hom (X := X) (Y := Y)
    (p := fun i x => ∃ y : Y.1 i ⟶ Z.1 i, (C i).triCat.tri x y) h
  obtain ⟨g,hg⟩ := K.assemble_hom (X := Y) (Y := Z)
    (p := fun i y => (C i).triCat.tri ((K.eval i).h.map f) y) hf
  exact (e.map_tri hg).ext

end EventuallyExact
end OAI.NumberTheory.Langlands.BUP
