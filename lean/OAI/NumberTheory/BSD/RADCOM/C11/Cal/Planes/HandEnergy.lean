module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Hand
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Twist
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Window

/-!
# Variance comparisons
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Hand

open FrameBridge Energy

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] {β : Beta}

def grades (H : Hand C β) (k : Bool) : FChain H.F.L := H.c k

def price (H : Hand C β) (k i x) :=
  (H.F.gradedTest (H.grades k) i (H.z i x)).energy

namespace Valid

variable [C.Rectangle] {G : Guard C} {H : Hand C β} (h : H.Valid G)
include h

lemma base (i z) : (H.F.d.test (H.F.test i z)).EBase :=
  h.joint.good.toEBase.test (Form.sq_nonneg _ _)

lemma price_safe (i x) :
    H.price false i x = (H.F.d.test (H.F.test i (H.z i x))).energy := by
  rw [price, Data.gradedTest, Deg.grade_test]
  exact h.safe.energy ..

lemma price_le (i x) : H.price false i x ≤ H.price true i x := by
  rw [h.price_safe, price, Data.gradedTest, Deg.grade_test]
  exact (h.base ..).energy_le_grade ⟨h.active.reg.lo,h.active.reg.hi⟩

lemma vh (k x) : (H.p k).vh x = 2 * H.price k false x - H.b.g k false x x := by
  rw [Ticket.vh,Deg.withinV,Ticket.h_gram,primary]
  suffices H.price k false x =
      (((H.a.raw.primary β).test (H.a.hTest β (H.z false x))).grade (H.c k)).energy by
    rw [this]; rfl
  rw [price, Data.gradedTest, H.m.test_false, ← Deg.grade_test]
  exact h.joint.energy_left (h.reg k) _ (H.a.hTest_nonneg _ _)

variable [SectionBasic] [C.Ab]

lemma vd (k x) : (H.p k).vd x = 2 * H.price k true x - H.b.g k true x x := by
  rw [Ticket.vd, Deg.withinV, Ticket.d_gram]
  suffices H.price k true x =
      ((H.m.d.test (H.m.p.test (H.z true x))).grade (H.c k)).energy by rw [this]; rfl
  rw [price, Data.gradedTest, H.m.test_true, ← Deg.grade_test]
  exact h.joint.energy_right_zero (h.reg k) _ (H.m.p.test_nonneg _) (h.top _)

lemma price_nonpos (x) : H.price false true x ≤ 0 := by
  rw [h.price_safe]
  refine ((h.base ..).energy_le_of_support 0 ?_ ?_).trans (by simp)
  · intro U hU
    rw [OAI.NumberTheory.HeckeWeil.AR.pair_zero_left,h.right false]
    exact H.desk.g.deg_nonpos_of_zero ((H.p false).test_nonneg x)
      ((h.valid false).flat x) hU.2
  · rw [OAI.NumberTheory.HeckeWeil.AR.len_zero,h.right false]
    exact h.top x

lemma price_active (i x) : 2 * H.price true i x =
    ((H.b.v i x + H.b.g true i x x : ℝ) : EReal) := by
  have t : H.F.Graded (H.grades true) := h.active
  have ok : (H.F.gradedTest (H.grades true) i (H.z i x)).EFin :=
    t.good.toEGrowth.test (Form.sq_nonneg _ _)
  rw [price, ← ok.coe_s, h.gram]
  change _ = ((H.F.centeredEnergy (H.grades true) i (H.z i x) +
    H.F.gram (H.grades true) i i _ _ : ℝ) : EReal)
  rw [Data.centeredEnergy, sub_add_cancel, EReal.coe_mul]
  rfl

public lemma pair : H.b.Valid β G where
  desk := h.desk
  valid := h.valid
  X _ _ := rfl
  Y _ _ := rfl
  atlas _ _ := rfl
  quiet x a := (h.g ..).trans (h.safe.quiet _ _ (H.lane x) _)
  h_active x := (h.vh ..).trans (by rw [h.price_active, ← EReal.coe_sub, add_sub_cancel_right])
  d_active x := (h.vd ..).trans (by rw [h.price_active, ← EReal.coe_sub, add_sub_cancel_right])
  h_safe x := by
    refine (h.vh false x).trans_le ?_
    rw [EReal.coe_sub, ← h.price_active]
    exact EReal.sub_le_sub (mul_le_mul_of_nonneg_left (h.price_le ..) (by norm_num)) le_rfl
  d_safe x := by
    refine (h.vd false x).trans_le ?_
    rw [h.gram, h.safe.gram, H.cgram, EReal.coe_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h.price_nonpos _)

end Valid
end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Hand
