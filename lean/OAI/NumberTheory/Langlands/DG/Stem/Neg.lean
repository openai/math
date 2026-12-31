module

public import OAI.NumberTheory.Langlands.DG.Stem.Phase
public import OAI.NumberTheory.Langlands.DG.Control

/-!
# Negative-degree orthogonality year by year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Stem

open CategoryTheory DGCat Filter


variable {I : Type} {l : Filter I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]

lemma shift_year (X : (Stem l C).Obj) (n : ℤ) :
    ∀ᶠ i in l, Nonempty (((Stem l C).triCat.shift X n) i ≅ (C i).triCat.shift (X i) n) := by
  induction n using TriCat.shift_ind with
  | h =>
    simp only [TriCat.shift_zero]
    exact .of_forall fun i => ⟨Iso.refl _⟩
  | step n =>
    refine eventually_congr ?_
    filter_upwards [susp_year ((Stem l C).triCat.susp_shift X n)] with i t
    have s := (C i).triCat.susp_shift (X i) n
    exact ⟨fun ⟨e⟩ => t.iso (s.of_iso e.symm (Iso.refl _)),
      fun ⟨e⟩ => t.iso' (s.of_iso (Iso.refl _) e.symm)⟩

lemma noNeg {X Y : (Stem l C).Obj} (h : ∀ᶠ i in l, (C i).NoNeg (X i) (Y i)) :
    (Stem l C).NoNeg X Y := by
  rw [noNeg_shift]
  intro n hn
  constructor
  intro f g
  apply ext
  filter_upwards [h,shift_year Y n] with i t e
  have w := ((C i).noNeg_shift).mp t n hn
  exact (cancel_mono e.some.hom).mp (w.elim _ _)

end OAI.NumberTheory.Langlands.DG.Stem
