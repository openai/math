module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.System

/-!
# Extending by zero
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category
namespace BSD.P4
open P3.Stars

variable {ι G : Type} [Group G] {p q : Aster ι G → Prop}

/-- Inclusion of a lower set of stars. -/
structure Headland (p q : Aster ι G → Prop) : Prop where
  le : p ≤ q
  low {a b : Subtype q} : a ≤ b → p b.val → p a.val

namespace Headland
variable (k : Headland p q)

abbrev incl (a : Subtype p) : Subtype q := ⟨a.val,k.le _ a.property⟩
abbrev incls : Subtype p ⥤ Subtype q :=
  (show Monotone k.incl from fun _ _ h => h).functor

variable {C : Type*} [Category* C]

abbrev cut (X : Subtype q ⥤ C) := k.incls ⋙ X

def Dry (_ : Headland p q) (X : Subtype q ⥤ C) : Prop :=
  ∀ a, ¬p a.val → IsZero (X.obj a)

variable [HasZeroMorphisms C]
open Classical

lemma Dry.post {D : Type*} [Category* D] [HasZeroMorphisms D]
    {k : Headland p q} {X : Subtype q ⥤ C} (h : k.Dry X)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] : k.Dry (X ⋙ F) :=
  fun a ha => F.map_isZero (h a ha)

open ZeroObject in
lemma exists_cut [HasZeroObject C] (X : Subtype p ⥤ C) :
    ∃ Y : Subtype q ⥤ C, k.Dry Y ∧ k.cut Y = X := by
  let W (a : Subtype q) : C := if h : p a then X.obj ⟨_,h⟩ else 0
  have on (a : Subtype q) (h : p a) : W a = X.obj ⟨_,h⟩ := _root_.dite_eq_left h
  have off (a : Subtype q) (h : ¬p a) : IsZero (W a) := by
    simpa only [W,_root_.dite_eq_right h] using isZero_zero C
  let Y : Subtype q ⥤ C := {
    obj := W
    map {a b} f :=
      if h : p b then
        eqToHom (on a (k.low f.le h)) ≫ X.map (homOfLE f.le) ≫ eqToHom (on b h).symm
      else 0
    map_id a := by
      by_cases h : p a
      · rw [_root_.dite_eq_left h]
        change _ ≫ X.map (𝟙 _) ≫ _ = _
        rw [X.map_id, id_comp, eqToHom_trans, eqToHom_refl]
      · exact (off a h).eq_of_tgt ..
    map_comp {a b c} f g := by
      by_cases h : p c
      · rw [_root_.dite_eq_left h,_root_.dite_eq_left h,_root_.dite_eq_left (k.low g.le h)]
        simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp, ← Functor.map_comp_assoc]
        rfl
      · exact (off c h).eq_of_tgt ..
  }
  refine ⟨Y,off,CategoryTheory.Functor.ext (fun a => on (k.incl a) a.property) (fun a b f => ?_)⟩
  change (if h : p (k.incl b).val then _ else _) = _
  rw [_root_.dite_eq_left b.property]
  congr 3

variable {X Y : Subtype q ⥤ C}

lemma extend {k : Headland p q} (h : k.Dry Y) (f : k.cut X ⟶ k.cut Y) :
    ∃ g : X ⟶ Y, ∀ a, g.app (k.incl a) = f.app a := by
  let g : X ⟶ Y := {
    app a := if ha : p a then f.app ⟨a,ha⟩ else 0
    naturality a b s := by
      by_cases hb : p b
      · rw [_root_.dite_eq_left hb,_root_.dite_eq_left (k.low s.le hb)]
        rw [Subsingleton.elim s (homOfLE s.le)]
        exact f.naturality (X := ⟨a,k.low s.le hb⟩) (Y := ⟨b,hb⟩) (homOfLE s.le)
      · exact (h b hb).eq_of_tgt ..
  }
  exact ⟨g,fun a => _root_.dite_eq_left a.property⟩


variable {k} (h : k.Dry X) (F : FaceLimit (k.cut X))

@[instance_reducible] def pad : FaceLimit X where
  diagram := F.diagram
  proj a i := if ha : p a then F.proj ⟨_,ha⟩ i else 0
  map_proj e a i := by
    by_cases ha : p a
    · rw [_root_.dite_eq_left ha,_root_.dite_eq_left ha]
      exact F.map_proj ..
    · exact (h a ha).eq_of_tgt ..
  proj_map {s a b} r i := by
    by_cases hb : p b
    · rw [_root_.dite_eq_left hb,_root_.dite_eq_left (k.low r.le hb), Subsingleton.elim r (homOfLE r.le)]
      exact F.proj_map (A := ⟨a,k.low r.le hb⟩) (B := ⟨b,hb⟩) (homOfLE r.le) i
    · exact (h b hb).eq_of_tgt ..

  hom_ext j := F.hom_ext fun a e => by
    specialize j (k.incl a) e
    rw [_root_.dite_eq_left a.property] at j
    exact j
  liftExists x hx := by
    obtain ⟨l,e⟩ := F.liftExists (fun a => x (k.incl a)) (fun f => hx (k.incls.map f))
    refine ⟨l,fun a i => ?_⟩
    by_cases ha : p a
    · rw [_root_.dite_eq_left ha]
      exact e ⟨_,ha⟩ i
    · exact (h a ha).eq_of_tgt ..
  postExists hs _ x hx := by
    obtain ⟨l,e⟩ := F.postExists hs (fun a => x (k.incl a)) (fun f => hx (k.incls.map f))
    refine ⟨l,fun a i => ?_⟩
    by_cases ha : p a
    · rw [_root_.dite_eq_left ha]
      exact e ⟨_,ha⟩ i
    · exact (h a ha).eq_of_tgt ..

@[reassoc] lemma pad_proj {s} (a) (i : s ⊆ a.val.face) :
    (pad h F).proj (k.incl a) i = F.proj a i := _root_.dite_eq_left a.property

end Headland
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
