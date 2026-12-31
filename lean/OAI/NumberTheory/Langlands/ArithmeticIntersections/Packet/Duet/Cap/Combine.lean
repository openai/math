module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Roll
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerPair
import OAI.NumberTheory.Langlands.ArrayCost

/-!
# Caps compose. Elementary metric results interpreting the certificates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set
open scoped ENNReal

namespace Duet
variable {K : WordKit} {u v : Word} {h : K.Height}

namespace Cap

variable (C : Cap h u) (D : Cap h v)

theorem bot_pad : D.pad (⊥ : Row K u) = ⊥ := by
  rw [pad, RawPP.Hom.app_bot, bot_inf_eq]

theorem pad_size (x : Row K u) : size (D.pad x) = size x * D.scale :=
  Corner.pair_len ..

theorem pad_join (x y : Row K u) : D.pad (x ⊔ y) = D.pad x ⊔ D.pad y :=
  Corner.sup_pair ..

theorem pad_meet (x y : Row K u) : D.pad (x ⊓ y) = D.pad x ⊓ D.pad y := by
  have k := Corner.pair_meet x y D.cell D.cell
  rw [inf_idem] at k
  exact k

theorem pad_distance (x y : Row K u) :
    dist (D.pad x) (D.pad y) = dist x y * D.scale := by
  rw [dist_eq_rdist, dist_eq_rdist x, rdist_eq, rdist_eq x, ← pad_join,
    ← pad_meet, sub_mul]
  exact congrArg₂ (· - ·) (D.pad_size _) (D.pad_size _)

theorem pad_cost (x : Row K u) :
    h _ (D.pad x) ≤ ENNReal.ofReal D.scale * h u x := by
  have eq : (K.sys (u.pair v)).cols Mat.one (D.pad x) =
      (K.sys (u.pair v)).rect (K.cyl (u.inl v) x) (K.cyl (u.inr v) D.cell) := by
    rw [pad, PP.cols_inf]; rfl
  have k := h.rect_le x D.cell
  rw [← eq, RawPP.Height.cols, Fintype.card_unique, one_smul, D.flat,
    mul_zero, zero_add] at k
  exact k

theorem pad_flat {x : Row K u} (hx : h u x = 0) : h _ (D.pad x) = 0 :=
  le_antisymm ((D.pad_cost x).trans_eq (by rw [hx, mul_zero])) bot_le

theorem pair_split :
    ∃ z, h _ z = 0 ∧ Disjoint (D.pad C.cell) z ∧ D.pad C.cell ⊔ z = ⊤ := by
  obtain ⟨b, fb, db, eb⟩ := C.split
  obtain ⟨c, fc, dc, ec⟩ := D.split
  let B := D.pad b
  let E := K.cyl (u.inr v) D.cell
  let F := K.cyl (u.inr v) c
  have dis : Disjoint E F := by
    unfold E F
    rw [disjoint_iff, ← RawPP.Hom.app_inf, dc.eq_bot, RawPP.Hom.app_bot]
  have e : D.pad C.cell ⊔ B = E := by
    rw [← D.pad_join, eb, pad, RawPP.Hom.app_top, top_inf_eq]
  refine ⟨B ⊔ F, ?_, ?_, ?_⟩
  · have fF : h _ F = 0 := le_antisymm ((h.cyl_le ..).trans_eq fc) bot_le
    have fB : h _ B = 0 := D.pad_flat fb
    exact le_antisymm ((le_self_add.trans ((h _).submod B F)).trans_eq
      (by rw [fB, fF, add_zero])) bot_le
  · have le : D.pad C.cell ≤ E := inf_le_right
    have clip : (B ⊔ F) ⊓ E = B := by
      have bb : B ≤ E := inf_le_right
      rw [sup_inf_assoc_of_le _ bb, dis.symm.eq_bot, sup_bot_eq]
    rw [disjoint_iff, ← inf_eq_left.mpr le, inf_right_comm, inf_assoc,
      clip, ← pad_meet, db.eq_bot, bot_pad]
  · rw [← sup_assoc, e]
    unfold E F
    rw [← RawPP.Hom.app_sup, ec, RawPP.Hom.app_top]

def pair : Cap h (u.pair v) where
  cell := D.pad C.cell
  pos := by rw [D.pad_size]; exact mul_pos C.pos D.pos
  flat := D.pad_flat C.flat
  split := C.pair_split D

end Cap
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
