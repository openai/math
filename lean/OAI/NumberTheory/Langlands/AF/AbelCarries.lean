module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Transport up to object isomorphisms

The predicate `F.Carries i j f f'` means: under the indicated isomorphisms of
source and target objects with the images under `F`, the arrow `f'` is the
image of `f`. Useful for comparing diagrams along a functor without fixing
the target objects to be definitionally the image objects.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} (F : AF C D) {X Y Z : C} {X' Y' Z' : D}

/-- The functor carries one arrow to another, via given isomorphisms. -/
def Carries (i : IsoA (F X) X') (j : IsoA (F Y) Y') (f : Mor X Y) (f' : Mor X' Y') : Prop :=
  F.map f ≫ₐ j.hom = i.hom ≫ₐ f'

lemma carries_aid (i : IsoA (F X) X') : F.Carries i i (aid X) (aid X') := by simp [Carries]

lemma carries_zero (i : IsoA (F X) X') (j : IsoA (F Y) Y') : F.Carries i j 0 0 := by
  simp [Carries]

lemma carries_map (f : Mor X Y) : F.Carries (.refl _) (.refl _) f (F.map f) := by
  simp [Carries]

lemma carries (i : IsoA (F X) X') (j : IsoA (F Y) Y') (f : Mor X Y) :
    F.Carries i j f (i.inv ≫ₐ F.map f ≫ₐ j.hom) := by simp [Carries]

namespace Carries

variable {F} {i : IsoA (F X) X'} {j : IsoA (F Y) Y'} {k : IsoA (F Z) Z'}
  {f g : Mor X Y} {f' g' : Mor X' Y'}

lemma comm (h : F.Carries i j f f') : F.map f ≫ₐ j.hom = i.hom ≫ₐ f' := h

lemma eq (h : F.Carries i j f f') : f' = i.inv ≫ₐ F.map f ≫ₐ j.hom := by
  rw [h.comm, IsoA.inv_hom_seq]

lemma inv_comm (h : F.Carries i j f f') : f' ≫ₐ j.inv = i.inv ≫ₐ F.map f := by simp [h.eq]

lemma add (hf : F.Carries i j f f') (hg : F.Carries i j g g') :
    F.Carries i j (f + g) (f' + g') := by
  simp only [Carries, map_add, Mor.add_seq, Mor.seq_add, hf.comm, hg.comm]

lemma neg (hf : F.Carries i j f f') : F.Carries i j (-f) (-f') := by
  simp [Carries, hf.comm]

lemma seq (hf : F.Carries i j f f') {g : Mor Y Z} {g' : Mor Y' Z'} (hg : F.Carries j k g g') :
    F.Carries i k (f ≫ₐ g) (f' ≫ₐ g') := by
  rw [Carries, map_seq, Mor.seq_assoc, hg.comm, ← Mor.seq_assoc, hf.comm, Mor.seq_assoc]

lemma inv {e : IsoA X Y} {e' : IsoA X' Y'} (h : F.Carries i j e.hom e'.hom) :
    F.Carries j i e.inv e'.inv := by
  rw [Carries, ← e'.hom_isIso.cancel_right, Mor.seq_assoc, ← h.comm,
    ← Mor.seq_assoc, ← map_seq]
  simp

lemma of_eq (hf : F.Carries i j f f') (hg : F.Carries i j g g') (h : f = g) : f' = g' := by
  rw [hf.eq, hg.eq, h]

lemma eq_iff (hf : F.Carries i j f f') (hg : F.Carries i j g g') (h : F.Faithful) :
    f' = g' ↔ f = g := by
  refine ⟨fun h' => ?_, hf.of_eq hg⟩
  rw [hf.eq, hg.eq, i.inv_isIso.cancel_left, j.hom_isIso.cancel_right] at h'
  exact h h'

lemma eq_zero_iff (hf : F.Carries i j f f') (h : F.Faithful) : f' = 0 ↔ f = 0 :=
  hf.eq_iff (F.carries_zero ..) h

end Carries
end OAI.NumberTheory.Langlands.AF
