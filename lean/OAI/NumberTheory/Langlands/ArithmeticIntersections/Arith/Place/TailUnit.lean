module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.IsTail
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Tail of the unit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) {X Y : R.C}

def tailUnit (d : ℝ) (X : R.C) : Mor X (X ⊗ₒ v.tail d (tUnit R.C)) :=
  (tRUnit X).inv ≫ₐ X ◁ₐ v.cutTail d _

theorem isTail_unit (d : ℝ) (X : R.C) : v.IsTail d (v.tailUnit d X) :=
  ((v.isTail_cut d _).tensor_left X).pre (tRUnit X).inv_isIso

theorem tailUnit_nat (d : ℝ) (f : Mor X Y) :
    f ≫ₐ v.tailUnit d Y = v.tailUnit d X ≫ₐ f ▷ₐ _ := by
  apply (tRUnit X).hom_epic.cancel.mp
  rw [tailUnit, tailUnit, ← raₐ% (tRUnit_nat f), IsoA.hom_inv_seq,
    Mor.seq_assoc (tRUnit X).inv, IsoA.hom_inv_seq, wl_seq_wr, wr_seq_wl]

theorem tailUnit_braid (d : ℝ) (X : R.C) :
    v.tailUnit d X ≫ₐ (tBraid X _).hom = (tLUnit X).inv ≫ₐ v.cutTail d _ ▷ₐ X := by
  rw [tailUnit, Mor.seq_assoc, tBraid_nat, ← Mor.seq_assoc]
  have h : (tRUnit X).inv ≫ₐ (tBraid X (tUnit R.C)).hom = (tLUnit X).inv := by
    apply (tLUnit X).hom_monic.cancel.mp
    rw [Mor.seq_assoc, tBraid_tLUnit, IsoA.inv_hom, IsoA.inv_hom]
  rw [h]

theorem tailUnit_triangle (d : ℝ) (X Y : R.C) :
    v.tailUnit d X ▷ₐ Y ≫ₐ (tAssoc X _ Y).hom =
      X ◁ₐ (v.tailUnit d Y ≫ₐ (tBraid Y _).hom) := by
  have h : (tRUnit X).inv ▷ₐ Y ≫ₐ (tAssoc X _ Y).hom = X ◁ₐ (tLUnit Y).inv := by
    have hi : (X ◁ₐ (tLUnit Y).hom).IsIso := (tLeft X).map_isIso (tLUnit Y).hom_isIso
    apply hi.cancel_right.mp
    rw [Mor.seq_assoc, tTriangle, ← wr_seq, ← wl_seq]
    simp
  rw [v.tailUnit_braid, tailUnit, wr_seq, Mor.seq_assoc, tAssoc_nat₂,
    ← Mor.seq_assoc, h, ← wl_seq]

theorem tailUnit_drop {d e : ℝ} (h : d ≤ e) (X : R.C) :
    v.tailUnit e X ≫ₐ X ◁ₐ v.tailDrop h _ = v.tailUnit d X := by
  rw [tailUnit, tailUnit, Mor.seq_assoc, ← wl_seq, v.cut_tailDrop]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
