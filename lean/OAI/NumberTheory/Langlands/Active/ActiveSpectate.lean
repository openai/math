module

public import OAI.NumberTheory.Langlands.Active.TensorActive
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Active arrows with a fixed spectator

`Active.spectate B`: regard arrows `(B ⊗ X) → (B ⊗ Y)` as active arrows equipped
with spectator B.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Active

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] (B : C) {X X' : C}

/-- Right whiskering an arrow with spectator. -/
@[instance_reducible] def spectateWr (f : Mor (B ⊗ₒ X) (B ⊗ₒ X')) (Y : C) :
    Mor (B ⊗ₒ X ⊗ₒ Y) (B ⊗ₒ X' ⊗ₒ Y) :=
  (tAssoc B X Y).inv ≫ₐ f ▷ₐ Y ≫ₐ (tAssoc B X' Y).hom

theorem assoc_spectateWr (f : Mor (B ⊗ₒ X) (B ⊗ₒ X')) (Y : C) :
    (tAssoc B X Y).hom ≫ₐ spectateWr B f Y =
      f ▷ₐ Y ≫ₐ (tAssoc B X' Y).hom := by
  rw [spectateWr, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

theorem spectateWr_assoc (f : Mor (B ⊗ₒ X) (B ⊗ₒ X')) (Y Z : C) :
    spectateWr B (spectateWr B f Y) Z ≫ₐ B ◁ₐ (tAssoc X' Y Z).hom =
      B ◁ₐ (tAssoc X Y Z).hom ≫ₐ spectateWr B f (Y ⊗ₒ Z) := by
  apply (tAssoc B (X ⊗ₒ Y) Z).hom_isIso.cancel_left.mp
  rw [raₐ% assoc_spectateWr]
  have hi : ((tAssoc B X Y).hom ▷ₐ Z).IsIso :=
    (tRight Z).map_isIso (tAssoc B X Y).hom_isIso
  apply hi.cancel_left.mp
  rw [← raₐ% Langlands.wr_seq, assoc_spectateWr, Langlands.wr_seq, Mor.seq_assoc, tPentagon,
    raₐ% tPentagon, assoc_spectateWr, raₐ% tAssoc_nat₁]

/-- Premonoidal calculus with fixed spectator `B`. -/
@[instance_reducible] def spectate : Active (tLeft B) where
  wr := spectateWr B
  wr_seq {X _ _} f g Y := by
    apply (tAssoc B X Y).hom_isIso.cancel_left.mp
    rw [assoc_spectateWr, Langlands.wr_seq, Mor.seq_assoc, raₐ% assoc_spectateWr,
      assoc_spectateWr]
  wr_add f g Y := by unfold spectateWr; rw [add_tMap, Mor.add_seq, Mor.seq_add]
  wr_passive f Y := by
    change spectateWr B (B ◁ₐ f) Y = B ◁ₐ (f ▷ₐ Y)
    rw [spectateWr, tAssoc_nat₂, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  wr_natural {X X' Y Y'} f g := by
    change spectateWr B f Y ≫ₐ B ◁ₐ X' ◁ₐ g = B ◁ₐ X ◁ₐ g ≫ₐ spectateWr B f Y'
    apply (tAssoc B X Y).hom_isIso.cancel_left.mp
    rw [raₐ% assoc_spectateWr, ← tAssoc_nat₃, ← raₐ% tAssoc_nat₃, assoc_spectateWr,
      raₐ% wr_seq_wl, raₐ% wl_seq_wr]
  wr_unit {X X'} f := by
    change spectateWr B f (tUnit C) ≫ₐ B ◁ₐ (tRUnit X').hom = B ◁ₐ (tRUnit X).hom ≫ₐ f
    apply (tAssoc B X (tUnit C)).hom_isIso.cancel_left.mp
    rw [raₐ% assoc_spectateWr, tAssoc_tRUnit, tRUnit_nat, raₐ% tAssoc_tRUnit]
  wr_assoc := spectateWr_assoc B

theorem assoc_spectate_wr (f : Mor (B ⊗ₒ X) (B ⊗ₒ X')) (Y : C) :
    (tAssoc B X Y).hom ≫ₐ (spectate B).wr f Y =
      f ▷ₐ Y ≫ₐ (tAssoc B X' Y).hom :=
  assoc_spectateWr B f Y

end OAI.NumberTheory.Langlands.Active
