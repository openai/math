import OAI.Geometry.Skein.Projection.RegularTile
import OAI.Geometry.Skein.Projection.Subdivision

/-!
Elementary tangle generators have multiplicity-free boundary colors and simple endomorphisms. Both
properties persist after composition with an invertible tangle.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Function Set Complexes Complexes.ChainComplex Complexes.Matching
open scoped Classical Matrix BasedTangle BasedTangle.BasedComplex
variable {A B : OrientedBoundary}
namespace Word

structure ThinSimple {I J : BasedTangle.BasedBoundary} (S : BasedTangle.BasedComplex I J) : Prop where
  thin : BasedTangle.BasedEquiv.Thin S
  simpleEndomorphisms : UniqueUpToScalar S.complex S.complex 0 0

namespace Simplicity
variable {I J K : BasedTangle.BasedBoundary} {S S' : BasedTangle.BasedComplex I J} {T : BasedTangle.BasedComplex J K} {U V : Word A B}

lemma of_equivalent (p : ThinSimple S) (h : BasedTangle.Equivalent S' S) : ThinSimple S' := by
 obtain ⟨r⟩ := h
 refine ⟨?_, ?_⟩
 · intro x y t
   apply r.equiv.injective
   apply p.thin
   exact ⟨(r.compatible_image x).1.symm.trans (t.1.trans (r.compatible_image y).1),
    (r.compatible_image x).2.symm.trans (t.2.trans (r.compatible_image y).2)⟩
 exact UniqueUpToScalar.pre r.symm.homotopyEquiv
   (by simpa using UniqueUpToScalar.post (M := S.complex) r.homotopyEquiv (h := 0) (q := 0) (by simpa using p.simpleEndomorphisms))

lemma append_invertible (h : ThinSimple S) (k : BasedTangle.InvertibleTangle T) : ThinSimple (S⋆T) := by
 obtain ⟨v, r, d, ⟨p⟩, z⟩ := k
 have X :=
   (BasedTangle.associator S T r).trans (BasedTangle.BasedEquiv.refl S |>.horizontalComp p) |>.trans
     (BasedTangle.rightUnitor S)
 refine ⟨BraidConjugation.post h.thin v, ?_⟩
 apply Tangle.reflectsSimple (U := r.complex)
   (V := T.complex)
   (M := (S⋆T).complex) (N := (S⋆T).complex) (Classical.choice z).homotopyEquiv
 show UniqueUpToScalar ((S⋆T)⋆r).complex ((S⋆T)⋆r).complex 0 0
 exact (of_equivalent h ⟨X⟩).simpleEndomorphisms

lemma of_invertible (k : BasedTangle.InvertibleTangle S) : ThinSimple S :=
  ⟨BraidConjugation.thin k.bijectiveEnds, IsBraid.simple_endo k⟩

open Position
variable {n : ℕ}

private lemma simple_resolution {m n : ℕ} {x : Resolution m n} (i : MultiplicityFree (counts x)) :
    UniqueUpToScalar (unshifted x) (unshifted x) 0 0 := by
 obtain ⟨π, ⟨w⟩⟩ := exists_throughMatching i
 exact UniqueUpToScalar.singleTerm (SingleTerm.shiftedTerm _ _ _) (SingleTerm.shiftedTerm _ _ _) rfl
   (CircleCoordinates.diagonalCoordinates w w (by simp))

variable {C : OrientedBoundary}

lemma step (s : Step A B) : ThinSimple s.basedComplex := by
 refine ⟨s.orientationData.thin, ?_⟩
 cases s
 · refine simple_resolution ?_
   rw [counts_cup]; exact multiplicityFree_cup _
 · refine simple_resolution ?_
   rw [counts_cap]; exact multiplicityFree_cap _
 · apply IsBraid.simple_endo
   rename_i n i e x y d
   subst y
   exact (BraidConjugation.InversePair.cross x i e).invertible_forward

lemma singleton (s : Step A B) : ThinSimple (Word.cons s (.nil _)).basedComplex :=
 append_invertible (step s) IsBraid.home.invertible

end Simplicity
end Word

end

end OAI.Geometry.Skein.Lee.Diagram
