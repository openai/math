module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Supply
import OAI.NumberTheory.BSD.RADCOM.C11.World.RawGroup
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Tests on joint frame data
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Energy FrameBridge

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace StageA

variable (A : StageA C) (β : Beta)

lemma hTest_nonneg (z) : 0 ≤ A.hTest β z := β.sq_nonneg _

lemma hTrace_nonneg : 0 ≤ A.hTrace β :=
  add_nonneg (Finset.sum_nonneg fun _ _ => A.hTest_nonneg β _)
    (Finset.sum_nonneg fun _ _ => A.hTest_nonneg β _)

lemma hTest_ease (z) : β.ease (A.hTest β z) = (A.T z).cov := by
  rw [hTest, Beta.ease_sq, hVector, LinearMap.comp_apply, QMat.split_vec_coord]

lemma hTest_realify (z) (g : HMat A.Coord) :
    (A.hTest β z).dot (β.realify g) = g.quad (A.T z) := by
  rw [hTest, Beta.sq_dot, hVector, LinearMap.comp_apply, Beta.realify_quad_coord]

lemma hTrace_ease : β.ease (A.hTrace β) = traceTest A.T := by
  simp only [hTrace, map_add, map_sum, hTest_ease, traceTest]

lemma primary_eq : A.raw.primary β = A.h.map β.realify := rfl

lemma primary_fin (x) : (A.raw.primary β).FinReg x ↔ A.h.FinReg x :=
  Deg.finReg_map (d := A.h) β.realify

lemma primary_test_deg (z X) :
    (A.hTest β z).dot ((A.raw.primary β).deg X) = (A.h.deg X).quad (A.T z) :=
  A.hTest_realify β z _

variable [C.Rectangle] {A β} {K γ ε : ℝ} (h : A.Valid β K γ ε)
include h

lemma Valid.good : (A.raw.primary β).EIGood (β.qe A.raw.e) :=
  h.raw.ei_letter_single

lemma Valid.adm {x} (hx : A.h.FinReg x) : A.h.Adm x := by
  refine hx.adm_of_bot (β.realify_injective ?_)
  rw [map_zero]
  exact h.good.deg_bot

lemma Valid.tr_eq {x} (hx : A.h.FinReg x) :
    (A.hTrace β).dot ((A.raw.primary β).fd x) = A.tr x := by
  rw [primary_eq, (h.adm hx).fd_map, Beta.dot_realify, hTrace_ease, tr, real_inner_comm]

end StageA

namespace CAL.Mixed
variable {A : StageA C} (m : Mixed A) (β : Beta)

lemma test_false (z) : (m.frame β).test false z = Two.inl A.Coord (A.hTest β z) :=
  Two.sq_false β _

lemma test_true (z) : (m.frame β).test true z = Two.inr β A.R (m.p.test z) :=
  Two.sq_true β _

lemma K_eq : (m.frame β).K =
    Two.inl A.Coord (A.hTrace β) + Two.inr β A.R m.p.tr := by
  simp [Data.K, Data.Kr, test_false, test_true, StageA.hTrace, Scheme.tr, map_sum]
  rfl

lemma left_deg (X : A.W.Lat) (z : Twin A.r) :
    ((m.frame β).test false z).dot ((m.joint β).deg X) =
      (A.hTest β z).dot ((A.raw.primary β).deg X) := by
  rw [test_false]
  exact Two.inl_dot _ _

lemma right_deg (X : A.W.Lat) (z : Twin A.r) :
    ((m.frame β).test true z).dot ((m.joint β).deg X) =
      (m.p.test z).dot (m.d.deg X) - OAI.NumberTheory.HeckeWeil.AR.len X * (m.p.test z).dot (m.d.deg ⊤) := by
  rw [test_true, joint, Raw.joint_deg]
  exact (Two.inr_dot _ _).trans (by simp [d])

lemma frame_e : (m.frame β).e =
    Two.euler (β.qe A.raw.e) (A.paper.letter.centeredEuler m.p.atlas)
      (A.raw.jointMix β A.paper.letter m.p.atlas) := rfl

lemma e_ll (z u : Twin A.r) :
    (m.frame β).e ((m.frame β).test false z) ((m.frame β).test false u) =
      A.raw.e (A.T z).cov (A.T u).cov := by
  rw [test_false, test_false, frame_e]
  exact (Two.euler_ll ..).trans (by rw [Beta.qe_apply, A.hTest_ease, A.hTest_ease])

lemma e_lr (z u : Twin A.r) :
    (m.frame β).e ((m.frame β).test false z) ((m.frame β).test true u) =
      A.raw.jointMix β A.paper.letter m.p.atlas (A.hTest β z) (m.p.test u) := by
  rw [test_false, test_true, frame_e]
  exact Two.euler_lr ..

lemma e_rl (z u : Twin A.r) :
    (m.frame β).e ((m.frame β).test true z) ((m.frame β).test false u) =
      A.raw.jointMix β A.paper.letter m.p.atlas (A.hTest β u) (m.p.test z) := by
  rw [test_false, test_true, frame_e]
  exact Two.euler_rl ..

lemma e_rr (z u : Twin A.r) :
    (m.frame β).e ((m.frame β).test true z) ((m.frame β).test true u) =
      A.paper.letter.centeredEuler m.p.atlas (m.p.test z) (m.p.test u) := by
  rw [test_true, test_true, frame_e]
  exact Two.euler_rr ..

lemma fin (Y : A.W.Flag) :
    (m.joint β).FinReg Y ↔ A.h.FinReg Y ∧ m.d.FinReg Y :=
  (A.raw.joint_finReg β ..).trans (and_congr_left' (A.primary_fin ..))

lemma tr_eq [C.Rectangle] {K γ ε} (h : A.Valid β K γ ε)
    (good : m.JointGood β) (top : m.p.tr.dot (m.d.deg ⊤) = 0)
    {y : A.W.Flag} (hy : (m.joint β).FinReg y) :
    (m.frame β).K.dot ((m.joint β).fd y) =
      A.tr y + (m.d.test m.p.tr).fd y := by
  have ha := hy.adm_of_bot good.good.deg_bot
  have hd : m.d.Adm y := ((A.raw.joint_adm ..).mp ha).2
  rw [hd.fd_test, ← h.tr_eq ((m.fin β y).mp hy).1, K_eq, joint, Raw.joint_fd _ _ _ _ ha]
  change Form.dot (v := Two.dims β A.R A.Coord) _ _ = _
  simp [Two.inl_dot, Two.inr_dot, top]

end CAL.Mixed
end OAI.NumberTheory.BSD.RADCOM.C11
