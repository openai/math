module

public import OAI.NumberTheory.BSD.C02.Mark.Basic
public import OAI.NumberTheory.BSD.C02.Mark.Voucher
import OAI.NumberTheory.BSD.C02.Mark.Edge
import OAI.NumberTheory.HeckeWeil.T.Scored
import OAI.NumberTheory.HeckeWeil.T.Width.Hub

/-!
# Assembly of marked price results
-/

public section

namespace OAI.NumberTheory.BSD.C02

theorem extend_fill [Ink.WitnessAPI] : Ink.ExtendAPI :=
  Saturation.extendAPI

theorem transfer_fill [Ink.WitnessAPI] : Registry.TransferAPI :=
  Registry.transferAPI

/-- In particular, in either application of the extension theorem,
all price increases are by ordinary reals, uniformly bounded per
rack. More generally any increase on one tile between original and
final prices, for instance the increase from the old price to the
permutation constraint. -/
theorem Ink.Sound.finite_excess
    {I : Type*} {K : Type} [Field K] {C : Canvas I K} {D : Catalog Arena2}
    {q : Ink C D} (h : q.Sound) (fin : q.FiniteFee) (R : Rack D) :
    ∃ B : ℝ, ∀ (T : Tile I K R) (x y : WithBot (Cost C.U)),
      (C.orig D).val T ≤ x → x ≤ y → y ≤ q.val T →
        ∃ r ∈ Set.Icc 0 B, y = x + ↑(Cost.real C.U r) := by
  obtain ⟨f,hf⟩ := fin R
  have nonneg : 0 ≤ f + R.drag := by
    have lo := h.fee_lower R
    rwa [hf, Cost.real_le_real, neg_le_iff_add_nonneg] at lo
  refine ⟨f + R.drag,fun T x y lo hxy hi => ?_⟩
  have hb := hi.trans ((h.le_wire T).trans
    (add_le_add le_rfl (add_le_add lo le_rfl)))
  rw [h.val_wire, hf, add_left_comm _ x, ← WithBot.coe_add, ← map_add] at hb
  cases x with
  | bot =>
    rw [WithBot.bot_add] at hb
    exact ⟨0, ⟨le_rfl,nonneg⟩, by rw [WithBot.bot_add, le_bot_iff.mp hb]⟩
  | coe c =>
    obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe _).trans_le hxy).ne'
    have l : Cost.real C.U 0 ≤ d - c := by rwa [map_zero, sub_nonneg, ← WithBot.coe_le_coe]
    rw [← WithBot.coe_add, WithBot.coe_le_coe, add_comm, ← sub_le_iff_le_add] at hb
    have e := Cost.eq_real_of_bdd l hb
    exact ⟨_, ⟨Cost.real_le_real.mp (l.trans_eq e),
      Cost.real_le_real.mp (e.symm.trans_le hb)⟩, by rw [← e, ← WithBot.coe_add, add_sub_cancel]⟩

end OAI.NumberTheory.BSD.C02
