module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Jog
public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyGain
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Opening a jog

Insert a degree, changing years. The stamp does not move; packets
are rebracketed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter LatticeModifications PIT Supply
open scoped Ac

namespace Jog

variable {I : Type} (M : Machine I) (i : I)

local notation "B" => M.bench i
local notation "R" => M.R i
local notation "N" => M.N i

variable {a b c a' b' : Grade} {X Y : M.N i}

variable (s : Pkt (M.N i) Grade)

open PktPerm

/-- Jaw: through the stamp, unpack and associate back. -/
abbrev jaw (c a a') (X) :=
  ((lever M i c a a' X).wl s).seq ((assoc ..).inv R (B).A)

abbrev tongue (p) (c a a') (X) :=
  ((jaw M i s c a a' X).wr p).seq ((assoc ..).hom R (B).A)

theorem jaw_good (z : (B).Zone) (c a a' X) :
    z.Has (jaw M i s c a a' X) (jaw M i s c a a' X) :=
  Bench.Zone.Has.seq
    (Bench.Zone.Has.wl (fun _ _ => Latch.tame_clip ..) _) (z.perm_inv _)

theorem tongue_good (z : (B).Zone) (p c a a' X) :
    z.Has (tongue M i s p c a a' X) (tongue M i s p c a a' X) :=
  ((jaw_good M i s z _ _ _ _).wr p).seq (z.perm_hom _)

private theorem reverse_assoc {q q'} (f : Mat R (B).A q q') (r) :
    ((assoc s q r).inv R (B).A).seq ((f.wl s).wr r) =
      ((f.wr r).wl s).seq ((assoc s q' r).inv R (B).A) := by
  have e := congrArg
    (fun x => ((assoc s q r).inv R (B).A).seq (x.seq ((assoc s q' r).inv R (B).A)))
    (assoc_mid s f r).symm
  rw [Mat.seq_assoc, hom_inv, Mat.seq_id, Mat.seq_assoc,
    ← Mat.seq_assoc _ (PktPerm.hom _ _ _), inv_hom, Mat.id_seq] at e
  exact e

variable {f : Ent (M.R i) (M.bench i).A ⟨a, X⟩ ⟨b, Y⟩}
    {g : Ent (M.R i) (M.bench i).A ⟨a', X⟩ ⟨b', Y⟩}

theorem jaw_dot (e : a' = a+c) (e' : b' = b+c) (k : g.Like f) :
    (jaw M i s c a a' X).seq (((dot M i f).wl s).wr _) =
      ((dot M i g).wl s).seq (jaw M i s c b b' Y) := by
  unfold jaw
  rw [Mat.seq_assoc, reverse_assoc, ← Mat.seq_assoc, ← Mat.wl_seq, lever_dot M i e e' k,
    Mat.wl_seq, Mat.seq_assoc]

open Rollout

abbrev undo (p) (c a a') (X) :
    (B).Arr (w M i s ⟨a', X⟩ p) (w M i s ⟨a, X⟩ ((pad M i c).mul p)) :=
  M.fire i (tongue M i s p c a a' X)

theorem undo_edge (p) (e : a' = a+c) (e' : b' = b+c) (k : g.Like f) :
    undo M i s p c a a' X ≫ₐ edge M i s f _ =
      edge M i s g p ≫ₐ undo M i s p c b b' Y := by
  suffices (tongue M i s p c a a' X).seq (((dot M i f).wl s).wr _) =
      (((dot M i g).wl s).wr p).seq (tongue M i s p c b b' Y) by
    unfold undo edge
    rw [← Machine.fire_seq, ← Machine.fire_seq]
    exact congrArg (M.fire i) this
  unfold tongue
  rw [Mat.seq_assoc, assoc_left, ← Mat.seq_assoc, ← Mat.wr_seq, jaw_dot M i s e e' k,
    Mat.wr_seq, Mat.seq_assoc]

theorem undo_ray {p q} (f : Mat R (B).A p q) (c a a' X) :
    undo M i s p c a a' X ≫ₐ ray M i s _ (f.wl _) =
      ray M i s _ f ≫ₐ undo M i s q c a a' X := by
  have k : (jaw M i s c a a' X).Commute f := by
    intro j j' l l'
    obtain ⟨v, e⟩ := jaw_good M i s (Bench.Zone.passive _) c a a' X j j'
    rw [← e]
    exact Active.Commute.passive_left ..
  unfold undo ray
  rw [← Machine.fire_seq, ← Machine.fire_seq]
  unfold tongue
  rw [Mat.seq_assoc, assoc_right, ← Mat.seq_assoc, k.interchange, Mat.seq_assoc]

abbrev link (p) (c a a') :=
  undo M i s p c a a' (tUnit _)

variable [Rollout.Tools]

theorem via (p) (e : a' = a+c) (X) :
    (key M i s p ⟨a', X⟩).hom ≫ₐ undo M i s p c a a' X =
      (B).A.wl X (link M i s p c a a') ≫ₐ (key M i s _ ⟨a, X⟩).hom := by
  refine match_aux M i s p _ _ _ _ (undo M i s p c a a') (r := ⊥)
    (by simpa using (B).S.bank_top)
    ((tongue_good M i s (Bench.Zone.placed _ ⊥) _ _ _ _ _).fire)
    ?_ X
  intro Y f _
  exact (undo_edge M i s p e e ((Car.like_ofEq _ _ _ _).trans (Car.like_ofEq _ _ _ _).symm)).symm

theorem link_turn (p) (e : a' = a+c) (e' : b' = b+c) (k : g.Like f) :
    stroke M i s p g ≫ₐ (B).A.wl Y (link M i s p c b b') =
      (B).A.wl X (link M i s p c a a') ≫ₐ stroke M i s _ f := by
  apply (key M i s _ ⟨b, Y⟩).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, ← via M i s p e', ← Mor.seq_assoc, stroke_gain, Mor.seq_assoc,
    ← undo_edge M i s p e e' k, ← Mor.seq_assoc, via M i s p e, Mor.seq_assoc,
    ← stroke_gain, Mor.seq_assoc]

end Jog
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
