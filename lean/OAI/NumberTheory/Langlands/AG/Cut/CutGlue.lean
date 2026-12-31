module

public import OAI.NumberTheory.Langlands.AG.Cut.Cut
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-! # Gluing over a binary union -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Cut

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {U V : Set X.Pt}

private lemma cover (hU : IsOpen U) (hV : IsOpen V)
    {A} (x : Cut (U ∪ V) A) :
    ZLocal A fun φ =>
      (X.onSet U).mem (X.map φ x.val) ∨ (X.onSet V).mem (X.map φ x.val) := by
  intro p
  rcases x.property p with h | h
  · exact ((pt_isOpen_iff_near _).mp hU _ _ h).mono fun _ => Or.inl
  · exact ((pt_isOpen_iff_near _).mp hV _ _ h).mono fun _ => Or.inr

lemma union_ext [ZariskiSep Y] (hU : IsOpen U) (hV : IsOpen V) {f g : Cut (U ∪ V) ⟶ Y}
    (h : inc Set.subset_union_left ≫ f = inc Set.subset_union_left ≫ g)
    (h' : inc Set.subset_union_right ≫ f = inc Set.subset_union_right ≫ g) : f = g := by
  refine hom_ext fun _ x => LocEq.eq ((cover hU hV x).mono ?_)
  intro B φ hh
  rw [← f.naturality, ← g.naturality]
  rcases hh with hh | hh
  · exact congrArg (·.app ⟨_, hh⟩) h
  · exact congrArg (·.app ⟨_, hh⟩) h'

lemma exists_union [Zariski Y] (hU : IsOpen U) (hV : IsOpen V)
    (f : Cut U ⟶ Y) (g : Cut V ⟶ Y)
    (e : inc Set.inter_subset_left ≫ f = inc Set.inter_subset_right ≫ g) :
    ∃ k : Cut (U ∪ V) ⟶ Y,
      inc Set.subset_union_left ≫ k = f ∧ inc Set.subset_union_right ≫ k = g := by
  refine (Zariski.exists_hom
    (fun (x : Cut (U ∪ V) _) y =>
      (∃ h, f.app ⟨x.val, h⟩ = y) ∨ ∃ h, g.app ⟨x.val, h⟩ = y)
    ?_ ?_ ?_).elim fun k hk =>
     ⟨k, hom_ext fun _ x => hk _ _ (.inl ⟨x.property, rfl⟩),
      hom_ext fun _ x => hk _ _ (.inr ⟨x.property, rfl⟩)⟩
  · rintro _ _ φ x _ (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact .inl ⟨_, f.naturality φ ⟨_, h⟩⟩
    · exact .inr ⟨_, g.naturality φ ⟨_, h⟩⟩
  · rintro _ x _ _ (⟨a, rfl⟩ | ⟨b, rfl⟩) (⟨c, rfl⟩ | ⟨d, rfl⟩)
    · rfl
    · exact congrArg (·.app ⟨x.val, fun p => ⟨a p, d p⟩⟩) e
    · exact congrArg (·.app ⟨x.val, fun p => ⟨c p, b p⟩⟩) e.symm
    · rfl
  · intro A x
    apply (cover hU hV x).mono
    rintro _ _ (h | h)
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨h, rfl⟩⟩

lemma exists_empty [Zariski Y] : Nonempty (Cut (∅ : Set X.Pt) ⟶ Y) := by
  refine (Zariski.exists_hom (X := Cut (∅ : Set X.Pt)) (Y := Y)
    (fun _ _ => False) (fun _ _ _ h => h) (fun h => h.elim)
    (fun x p => False.elim (x.property p))).elim fun f _ => ⟨f⟩

lemma empty_ext [ZariskiSep Y] (f g : Cut (∅ : Set X.Pt) ⟶ Y) : f = g :=
  hom_ext fun _ x => LocEq.eq (fun p => False.elim (x.property p))

end OAI.NumberTheory.Langlands.AG.Cut
