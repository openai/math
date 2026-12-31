module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.Corner
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Primitive

/-!
# Rank inequality for a corner
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z B B' B'' : C}

namespace Stack

open CategoryTheory.Langlands

open Leg

variable [Abel C] [Measured C]

omit [Tensor C] in
private theorem sandwich (a : Mor X X) (b : Mor Y Y) (c : Mor X Y)
    (u : Mor B X) (v : Mor Y Z) (hu : u ≫ₐ a = 0) (hv : b ≫ₐ v = 0) :
    (len C).rk (u ≫ₐ c ≫ₐ v) ≤
      (len C).rk (a.ker.incl ≫ₐ c ≫ₐ b.range.proj) := by
  rw [← a.ker.lift_incl _ (Mor.range_le_ker_iff.mpr hu),
    ← b.range.proj_desc _ (Mor.range_le_ker_iff.mpr hv),
    Mor.seq_assoc, ← Mor.seq_assoc c, ← Mor.seq_assoc a.ker.incl]
  exact ((len C).rk_seq_le_right ..).trans ((len C).rk_seq_le_left ..)

variable (p : Mor B B) (c : Leg B X Y)

omit [Abel C] [Measured C] in
private theorem corner_fst :
    (bip X Y ◁ₐ p + rise c) ≫ₐ bip.fst ▷ₐ B =
      bip.fst ▷ₐ B ≫ₐ X ◁ₐ p := by
  rw [Mor.add_seq, wl_seq_wr, wr_seq_wl, rise, Mor.seq_assoc, Mor.seq_assoc, ← wr_seq]
  simp

omit [Abel C] [Measured C] in
private theorem corner_snd :
    (bip X Y ◁ₐ p + rise c) ≫ₐ bip.snd ▷ₐ B =
      bip.fst ▷ₐ B ≫ₐ c + bip.snd ▷ₐ B ≫ₐ Y ◁ₐ p := by
  rw [Mor.add_seq, wl_seq_wr, wr_seq_wl, rise, Mor.seq_assoc, Mor.seq_assoc, ← wr_seq]
  simp [add_comm]

omit [Measured C] in
private theorem coordinates (x : El (X ⊗ₒ B)) (y : El (Y ⊗ₒ B)) :
    let e := (tRight B).bipIso X Y
    (e.inv ≫ₐ (bip X Y ◁ₐ p + rise c) ≫ₐ e.hom) (bip.pair x y) =
      bip.pair ((X ◁ₐ p) x) (c x + (Y ◁ₐ p) y) := by
  intro e
  rw [← bip.pair_eta ((e.inv ≫ₐ _) _)]
  congr 1
  · rw [← Mor.seq_apply, Mor.seq_assoc, Mor.seq_assoc, AF.bipIso_hom_fst]
    change (e.inv ≫ₐ _ ≫ₐ bip.fst ▷ₐ B) _ = _
    rw [corner_fst, ← Mor.seq_assoc, show e.inv ≫ₐ bip.fst ▷ₐ B = _ from
      (tRight B).bipIso_inv_fst .., Mor.seq_apply, bip.fst_pair]
  · rw [← Mor.seq_apply, Mor.seq_assoc, Mor.seq_assoc, AF.bipIso_hom_snd]
    change (e.inv ≫ₐ _ ≫ₐ bip.snd ▷ₐ B) _ = _
    rw [corner_snd, Mor.seq_add, ← Mor.seq_assoc, ← Mor.seq_assoc,
      show e.inv ≫ₐ bip.fst ▷ₐ B = _ from (tRight B).bipIso_inv_fst ..,
      show e.inv ≫ₐ bip.snd ▷ₐ B = _ from (tRight B).bipIso_inv_snd ..,
      Mor.add_apply, Mor.seq_apply, Mor.seq_apply, bip.fst_pair, bip.snd_pair]

theorem corner_rank [TensorMeasured C]
    (u : Mor B' (X ⊗ₒ B)) (v : Mor (Y ⊗ₒ B) B'')
    (hu : u ≫ₐ X ◁ₐ p = 0) (hv : Y ◁ₐ p ≫ₐ v = 0) :
    (len C (bip X Y)) * (len C).rk p + (len C).rk (u ≫ₐ c ≫ₐ v) ≤
      (len C).rk (bip X Y ◁ₐ p + rise c) := by
  have h := triangular (len C) _ _ _ _ (coordinates p c)
  rw [(len C).rk_epic_seq (IsoA.inv_epic _), (len C).rk_seq_monic _ (IsoA.hom_monic _),
    rk_tensor_map, rk_tensor_map, (len C).rk_aid, (len C).rk_aid, ← add_mul] at h
  rw [h, (len C).bip]
  exact add_le_add le_rfl (sandwich _ _ c _ _ hu hv)

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
