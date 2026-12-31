module

public import OAI.NumberTheory.Langlands.DG.Enh
public import OAI.NumberTheory.Langlands.DG.Weak
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.Comma.CommaStable
import OAI.NumberTheory.Langlands.DG.Comma.CommaDiag
import OAI.NumberTheory.Langlands.DG.IsComma.CommaOrth
import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.DG.Pointwise

/-!
# Replacing a span by a fibration square

Over a quasi-fully-faithful right leg and when the left leg lands therein.
The new corner is the reflection (here isomorphism) subcategory of the
comma category.
-/

public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Comma

-- The projections here transport through multiple reindexings of dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

private lemma iso_iff {D : DGCat} {E : DGCat} (G : Strict D E) (ff : G.QFF)
    {X : E.Obj} (land : G.h.essImage X) {Y} (a : X ⟶ G.obj Y) :
    (∀ Z, Function.Bijective fun f : Y ⟶ Z => a ≫ G.h.map f) ↔ IsIso a := by
  constructor
  · intro h
    obtain ⟨W,⟨i⟩⟩ := land
    obtain ⟨f,e⟩ := (h W).surjective i.inv
    dsimp only at e
    refine ⟨⟨G.h.map f ≫ i.hom, ?_, ?_⟩⟩
    · erw [← Category.assoc, e, Iso.inv_hom_id]
    · obtain ⟨g,w⟩ := (ff.bijective W Y).surjective (i.hom ≫ a)
      have : f ≫ g = 𝟙 Y := by
        apply (h Y).injective
        beta_reduce
        erw [Functor.map_comp, ← Category.assoc, e, w, G.h.map_id,
          Iso.inv_hom_id_assoc, Category.comp_id]
      erw [Category.assoc, ← w, ← Functor.map_comp, this, G.h.map_id]
      rfl
  · intro _ Z
    refine ⟨fun _ _ e => (ff.bijective Y Z).injective ((cancel_epi a).mp e), fun f => ?_⟩
    obtain ⟨g,w⟩ := (ff.bijective Y Z).surjective (inv a ≫ f)
    exact ⟨g, by beta_reduce; erw [w, IsIso.hom_inv_id_assoc]⟩

private lemma full_fib {T C : DGCat} [Stable T] {P} (st : T.triCat.Stable P)
    {F : Strict T C} (h : F.Fib) : (F.comp (T.ι P)).Fib where
  surj X Y := h.surj X.val Y.val
  lift {X} _ a ha := by
    obtain ⟨Y,b,hb,e⟩ := h.lift (X := X.val) a ha
    refine ⟨⟨Y,st.via_iso (asIso (T.π b)) X.property⟩,b,?_,e⟩
    obtain ⟨⟨_,w⟩⟩ := hb; exact ⟨⟨_,w⟩⟩

variable {C D : DGCat.{0}} {E : DGCat} (F : Strict C E) (G : Strict D E)

private lemma compare {R : DGCat.{0}} (ι : Strict R (comma F G))
    (h : ∀ X, IsIso (arr F G (ι.obj X))) :
    Nonempty ((F.comp ((p F G).comp ι)).enh ≅ (G.comp ((q F G).comp ι)).enh) := by
  simp only [Strict.enh, Strict.comp_post, Strict.comp_obj]
  have e := isIso_of_atV (arrPost F G _ ((ι.post R.bar).obj R.eta)) (fun i => by
    erw [atV_arrPost]; exact h i)
  exact ⟨asIso (arrPost F G _ ((ι.post R.bar).obj R.eta))⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Strict.square [Stable C] [Stable D] (ff : G.QFF)
    (land : ∀ X, G.h.essImage (F.obj X)) :
    ∃ (R : DGCat.{0}) (_ : Stable R) (p : Strict R C) (q : Strict R D),
      p.TrivFib ∧ q.Fib ∧ Nonempty ((F.comp p).enh ≅ (G.comp q).enh) := by
  have h := isComma F G
  have st := h.stable_good
  let R := (comma F G).full h.good
  let i : Strict R _ := (comma F G).ι h.good
  let L := (p F G).comp i
  have w X : h.good X ↔ IsIso (arr F G X) := iso_iff G ff (land _) _
  have : Stable R := (comma F G).stable_full st
  refine ⟨R, this, L, (q F G).comp i, ?_, full_fib st (q_fib ..),
    compare F G i (fun X => (w X.val).mp X.property)⟩
  have bij (X Y : R.Obj) : Function.Bijective (@L.h.map X Y) := by
    exact h.bijective X.property Y.val
  have : L.h.Full := ⟨(bij ..).surjective⟩
  have : L.h.Faithful := ⟨fun e => (bij ..).injective e⟩
  refine ⟨full_fib st (p_fib ..), L.qff_of_full_faithful, ⟨fun x => ?_⟩⟩
  obtain ⟨y,⟨e⟩⟩ := land x
  exact ⟨⟨Comma.obj F G e.inv,(w _).mpr (by erw [arr_obj]; infer_instance)⟩, ⟨.refl _⟩⟩

end OAI.NumberTheory.Langlands.DG
