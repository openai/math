module

public import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Whiskering with opened arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open scoped Ac

variable {N D : Ac} [Tensor N] {F : AF N D} (A : Active F)
  {X Y E : N} (e : IsoA (F (tUnit N)) (F E))

-- As in Low.Link.Release
private theorem opened_wl (a : Mor (F X) (F Y)) (Z : N) :
    A.openR e (A.wl Z a) ≫ₐ F.map (tAssoc Z Y E).hom =
      F.map (tAssoc Z X E).hom ≫ₐ A.wl Z (A.openR e a) := by
  rw [Active.openR_eq, Active.openR_eq, Mor.seq_assoc, Mor.seq_assoc, Active.wl_assoc,
    raₐ% Active.w_assoc, raₐ% Active.wl_assoc, ← Active.wl_seq, ← Active.wl_seq]

def seat (E Z X : N) : IsoA ((X ⊗ₒ Z) ⊗ₒ E) ((X ⊗ₒ E) ⊗ₒ Z) :=
  (((tRight E).iso (tBraid X Z)).trans (tAssoc Z X E)).trans (tBraid Z (X ⊗ₒ E))

private theorem seat_hom (E Z X : N) : (seat E Z X).hom =
    ((tBraid X Z).hom ▷ₐ E ≫ₐ (tAssoc Z X E).hom) ≫ₐ (tBraid Z (X ⊗ₒ E)).hom := rfl

theorem opened_wr (a : Mor (F X) (F Y)) (Z : N) :
    A.openR e (A.wr a Z) ≫ₐ F.map (seat E Z Y).hom =
      F.map (seat E Z X).hom ≫ₐ A.wr (A.openR e a) Z := by
  simp only [seat_hom, AF.map_seq, ← A.openR_passive e, Mor.seq_assoc]
  rw [← Mor.seq_assoc, ← Active.openR_seq, Active.wr_braid, Active.openR_seq,
    Mor.seq_assoc, raₐ% opened_wl, Active.wl_braid]

theorem opened_wr_passive (a : Mor (F X) (F Y)) {f}
    (hf : A.openR e a = F.map f) (Z : N) :
    A.openR e (A.wr a Z) =
      F.map ((seat E Z X).hom ≫ₐ f ▷ₐ Z ≫ₐ (seat E Z Y).inv) := by
  rw [F.map_seq, F.map_seq, ← A.wr_passive, ← hf, ← Mor.seq_assoc,
    ← opened_wr, Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
