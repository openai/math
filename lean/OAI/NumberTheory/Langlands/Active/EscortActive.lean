module

public import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.CategoryTheory.Langlands.TensorUnitCoherence

import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Scalar active impulses

A possibly noncentral scalar on a thread. Sliding across passive
wiring and placement under tensor. For the scalar Shoots.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Active

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
variable (s : Mor (F (tUnit N)) (F (tUnit N)))

def impulse (X : N) : Mor (F X) (F X) :=
  F.map (tRUnit X).inv ≫ₐ A.wl X s ≫ₐ F.map (tRUnit X).hom

theorem impulse_in (X : N) :
    F.map (tRUnit X).hom ≫ₐ A.impulse s X =
      A.wl X s ≫ₐ F.map (tRUnit X).hom := by
  rw [impulse, ← Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_seq]

theorem impulse_natural {X Y : N} (f : Mor X Y) :
    A.impulse s X ≫ₐ F.map f =
      F.map f ≫ₐ A.impulse s Y := by
  apply (F.map_isIso (tRUnit X).hom_isIso).cancel_left.mp
  rw [raₐ% impulse_in, ← F.map_seq, ← raₐ% F.map_seq,
      ← tRUnit_nat f, F.map_seq, Mor.seq_assoc,
      raₐ% wl_natural, impulse_in]

theorem impulse_wl (X Y : N) :
    A.wl X (A.impulse s Y) = A.impulse s (X ⊗ₒ Y) := by
  apply (F.map_isIso (tRUnit (X ⊗ₒ Y)).hom_isIso).cancel_left.mp
  rw [impulse_in, ← tAssoc_tRUnit, F.map_seq, Mor.seq_assoc,
      raₐ% wl_assoc, ← wl_passive, ← wl_seq, impulse_in, wl_seq]

theorem impulse_wr (X Y : N) :
    A.wr (A.impulse s X) Y = A.impulse s (X ⊗ₒ Y) := by
  apply (F.map_isIso (tBraid X Y).hom_isIso).cancel_right.mp
  rw [wr_braid, impulse_wl, impulse_natural]

end OAI.NumberTheory.Langlands.Active
