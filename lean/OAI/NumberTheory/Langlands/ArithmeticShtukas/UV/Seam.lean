module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Reserved
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Strand
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.MultNatural

/-!
# One-row box movement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT
open scoped Ac

variable {I : Type} (M : Machine I) (i : I) {a : Lamp (M.bench i)}
variable {p q t : Pkt (M.N i) Grade}

lemma rowBox_map (X : Side M i a p) (Y : Side M i a q) :
    rowBox M i a p q X Y =
      (a.eye.map ((M.bench i).F.map (M.mult i p q))).push (patchBox a X Y) := by
  rw [a.eye.map_passive]
  rfl

variable (g : a.Bright) (f : Mat (M.R i) (M.bench i).A p t)
variable {b : Mat (M.R i) (M.bench i).A t p} {r : (M.bench i).S.Region}
variable (hf : f.seq b = .id _ _ _) (hb : b.seq f = .id _ _ _)

include hf hb

private def light :
    IsoA ((M.bench i).F (M.wire i p)) ((M.bench i).F (M.wire i t)) where
  hom := M.fire i f
  inv := M.fire i b
  hom_inv := by rw [← M.fire_seq, hf, M.fire_id]
  inv_hom := by rw [← M.fire_seq, hb, M.fire_id]

variable (hs : (M.bench i).s.Supports r (M.fire i f))
variable (X : Side M i a p) (Y : Side M i a q)

include g hs


lemma box_wr (h : Reserved a Y r) :
    (a.eye.map (M.fire i (f.wr q))).push (rowBox M i a p q X Y) =
      rowBox M i a t q ((a.eye.map (M.fire i f)).push X) Y := by
  rw [rowBox_map, rowBox_map, ← Mor.seq_push, ← a.eye.map_seq, ← M.mult_wr,
    a.eye.map_seq, Mor.seq_push]
  exact congrArg _ (patch_wr g X Y (light M i f hf hb) hs h)

lemma box_wl (h : Reserved a Y r) :
    (a.eye.map (M.fire i (f.wl q))).push (rowBox M i a q p Y X) =
      rowBox M i a q t Y ((a.eye.map (M.fire i f)).push X) := by
  rw [rowBox_map, rowBox_map, ← Mor.seq_push, ← a.eye.map_seq, ← M.mult_wl,
    a.eye.map_seq, Mor.seq_push]
  exact congrArg _ (patch_wl g Y X (light M i f hf hb) hs h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
