module

public import OAI.NumberTheory.Langlands.AG.DSpace
public import OAI.NumberTheory.Langlands.SpacePullback

/-! # Pullbacks and products of dependent spaces -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.DSpace
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k}

lemma pull_square (D : DSpace X) (f : Y ⟶ X) :
    IsPullback (D.pullMap f) (D.pull f).π D.π f := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · rintro A ⟨y, u⟩ ⟨z, v⟩ h (rfl : y = z)
    cases h
    rfl
  · rintro A ⟨x, u⟩ y (rfl : x = f.app y)
    exact ⟨⟨y, u⟩, rfl, rfl⟩

variable {ι κ : Type} (F : ι → DSpace X)

/-- Reindex dependent product, e.g. forget some components. -/
def reindex (e : κ → ι) : (pi F).space ⟶ (pi (F ∘ e)).space where
  app u := ⟨u.1, fun j => u.2 (e j)⟩
  naturality _ _ := rfl

lemma pi_empty [IsEmpty ι] : IsIso (pi F).π := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · rintro ⟨x, u⟩ ⟨y, v⟩ (rfl : x = y)
    have e : u = v := funext fun i => isEmptyElim i
    cases e; rfl
  · exact fun x => ⟨⟨x, fun i => isEmptyElim i⟩, rfl⟩

lemma pi_peel (i : ι) :
    IsPullback (proj F i) (reindex F (Subtype.val : {j // j ≠ i} → ι))
      (F i).π (pi (F ∘ Subtype.val)).π := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · rintro A ⟨x, u⟩ ⟨y, v⟩ h k
    obtain rfl : x = y := congrArg Sigma.fst h
    congr 1
    funext j
    by_cases e : j = i
    · subst j; exact eq_of_heq (Sigma.mk.inj h).2
    · exact congrFun (eq_of_heq (Sigma.mk.inj k).2) ⟨j, e⟩
  · classical
    rintro A ⟨x, u⟩ ⟨y, v⟩ (rfl : x = y)
    let w (j : ι) : (F j).obj x :=
      if h : j = i then h.symm ▸ u else v ⟨j, h⟩
    refine ⟨⟨x, w⟩, ?_, ?_⟩
    · exact congrArg (Sigma.mk x) (show w i = u by simp [w])
    · refine congrArg (Sigma.mk x) (funext fun j => ?_)
      exact dite_eq_right j.2

end OAI.NumberTheory.Langlands.AG.DSpace
