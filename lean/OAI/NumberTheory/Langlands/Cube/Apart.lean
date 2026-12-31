module

public import OAI.NumberTheory.Langlands.Cube.Ribbon
import OAI.NumberTheory.Langlands.TriCat.TriAPI
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open _root_.CategoryTheory Limits

variable {D : TriCat} {X : Vtx 2 ⥤ D}

private theorem dz {s t} (h : Edge s t → ∀ f : s ⟶ t, X.map f = 0) : delta X s t = 0 := by
  by_cases e : Edge s t
  · rw [delta_le X e.le,h e,smul_zero]
  · exact delta_zero X e

/-- If in a resolved square the edges incident on a middle
vertex vanish, so does this vertex. -/
theorem Resolved.apart_of_adjacent (h : Resolved X)
    (s : Vtx 2) (hs : level s = 1)
    (l : ∀ {t}, Edge t s → ∀ f : t ⟶ s, X.map f = 0)
    (r : ∀ {t}, Edge s t → ∀ f : s ⟶ t, X.map f = 0) :
    IsZero (X.obj s) := by
  obtain ⟨L,i,o,d,io,_,oi,ent,R,z⟩ := h
  have := D.iso₂' (R.tri 0) R.zero
  have := D.iso₁' (R.tri 2) (z _ (by decide))
  let s' : Layer 2 1 := ⟨s,hs⟩
  have lf : R.f 1 ≫ o 1 s' = 0 := by
    rw [← cancel_epi (R.g 0),comp_zero,← Category.assoc,R.comp]
    rw [← Category.id_comp (d 0 ≫ _),← oi,Preadditive.sum_comp]
    exact Finset.sum_eq_zero (fun t _ => by rw [Category.assoc,ent,dz l,comp_zero])

  have rg : i 1 s' ≫ R.g 1 = 0 := by
    rw [← cancel_mono (R.f 2),zero_comp,Category.assoc,R.comp]
    rw [← Category.comp_id (i 1 _ ≫ _),← oi,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro t _
    rw [← Category.assoc,Category.assoc (i 1 _),ent,dz r,zero_comp]
  obtain ⟨_,e⟩ := (R.tri 1).lift rg
  change IsZero (X.obj s'.val)
  rw [IsZero.iff_id_eq_zero,← io,← e,Category.assoc,lf,comp_zero]

theorem Resolved.apart (h : Resolved X)
    (z : ∀ {s t}, Edge s t → ∀ f : s ⟶ t, X.map f = 0)
    (s : Vtx 2) (hs : level s = 1) : IsZero (X.obj s) :=
  h.apart_of_adjacent s hs z z

end OAI.NumberTheory.Langlands.Cube
