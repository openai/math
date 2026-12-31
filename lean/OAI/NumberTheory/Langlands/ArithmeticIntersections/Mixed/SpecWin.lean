module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.AFProd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# Specialization commutes with amplification and direct sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem haveSpecWin : HaveSpecWin where
  laws {_} v {a b} s _ _ := {
    amp Z X c := by
      rw [← Sb.top_tensor]
      exact s.sp_top_tensor ..
    bip X Y c d := by
      obtain ⟨hc, hd⟩ := Sb.prod_le.mp (show c.prod d ≤ c.prod d from le_rfl)
      have h := (v.reduce a b).push_bipIso (s.sp a b X c) (s.sp a b Y d)
        (s.sp a b (X.bip Y) (c.prod d))
        (by apply s.push_sp_le a b X (X.bip Y); rw [Bundle.map_inl, Mor.push_le_iff]; exact hc)
        (by apply s.push_sp_le a b Y (X.bip Y); rw [Bundle.map_inr, Mor.push_le_iff]; exact hd)
        (by apply s.push_sp_le a b (X.bip Y) X; rw [Bundle.map_fst, Sb.push_fst_prod])
        (by apply s.push_sp_le a b (X.bip Y) Y; rw [Bundle.map_snd, Sb.push_snd_prod])
      unfold bipWin
      rw [← h, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
