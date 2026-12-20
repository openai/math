module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rig
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost

/-!
# Price transfer

At a slot width affording maximal-rank evaluation, adding a plus kernel
cannot increase quotient cost. This reduces win prices to cone prices.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI]
  [SlotTheory]

namespace Active
variable (h : k.Active L D)
include h

theorem rig_nonneg (hw : L.w = L.B.mass) (u) {X} (r : W.Reg ((k.rig L D).obj u) X) :
    0 ≤ W.qdeg ((k.rig L D).obj u) X := by
  have hr := Coh.RRegular.right (W.isRF ((k.benchRF L D).obj u)) (h.compat.spin_neutral W)
  exact hr.qdeg_S_nonneg (hr.maxEval.eval_epi (B := L.B) hw.ge) r

variable {m : ℝ}

theorem plus_fee (hw : L.w = L.B.mass) {X} (x : W.Fee (k.host L D) X m)
    {p} (hp : p ∈ probes D) :
    W.Fee (k.host L D) (X ⊔ k.plus L D p) m := by
  let u := L.anchor D - p.d
  let A := (k.rig L D).obj u
  let C := (k.turn L D p).col (k.rig L D) u
  have step : u + (k.turn L D p).d = L.anchor D := sub_add_cancel _ _
  have on : C :ₒ A ⟶ k.host L D := by
    rw [← h.rig_obj, ← step]
    exact (h.turn_valid hp).col_on (h.sub_mem hp)
  have im : (W.η.arr C).im = k.plus L D p := by
    unfold C
    rw [← (h.turn_valid hp).gen_col (h.sub_mem hp),
      (h.turn_valid hp).gen.im_col h.gen_ex (h.sub_mem hp), Turn.gen_d, step]
    rfl
  have i := W.integral (h.rig_bun (h.sub_mem hp)) h.bundle on rfl
  rw [← im]
  have rim := i.reg_map (h.rig_bun (h.sub_mem hp)).reg_full
  rw [Arr.map_full i.on.src] at rim
  exact ⟨x.reg.sup rim, (le_add_of_nonneg_left
    (h.rig_nonneg hw u (i.reg_comap x.reg))).trans ((i.qdeg_comap x.reg).trans x.le)⟩

theorem fire_fee (hw : L.w = L.B.mass) (a : Ask) (ha : a.t ∈ D)
    (x : W.Fee (k.host L D) (k.cone L D a) m) (i s) :
    W.Fee (k.host L D) (k.fire L D a i s) m := by
  by_cases hl : a.Live L.B D
  · rw [k.fire_live _ _ hl]
    exact h.plus_fee hw (h.plus_fee hw x (Draw.yProbe_mem ha i s)) (Draw.zProbe_mem ha i)
  rw [k.fire_dead _ _ hl]
  have hn : 0 ≤ W.qdeg (k.host L D) (k.cone L D a) := by
    rw [← h.rig_obj] at x ⊢
    exact h.rig_nonneg hw _ x.reg
  exact ⟨h.bundle.reg_full, (W.qdeg_full _).le.trans (hn.trans x.le)⟩

theorem cone_fee (a : Ask)
    (x : W.Fee ((L.desk D).obj L.B L.w)
      ((L.net D).event L.B (batchPair D) a.cone)
      (m * W.r ((L.desk D).obj L.B L.w))) :
    W.Fee (k.host L D) (k.cone L D a) (m * W.r (k.host L D)) := by
  have n := k.passive_neutral h.compat
  rw [k.host_passive, cone]
  refine ⟨x.reg.mul n.bundle.reg_full, ?_⟩
  rw [Coh.qdeg, W.d_mul x.reg.bundle, x.reg.deg_mul_full n.bundle, n.eq,
    mul_zero, mul_zero, zero_add, zero_add, ← sub_mul, W.r_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right x.le (W.r_nonneg _)

theorem price_transfer [FusionLaw]
    (hw : L.w = L.B.mass) (t : Draw) (ht : t ∈ D)
    (M C : ℝ)
    (estimate : t.w.Sized L.B M →
      ∃ e ∈ Set.Icc (M * L.B.nuLo * L.B.h) (2 * M * L.B.nuLo * L.B.h),
        W.Fee ((L.desk D).obj L.B L.w)
          ((L.net D).event L.B (batchPair D) (Ask.cone ⟨t,e,2 * L.B.nuLo⟩))
          (C * L.B.nuLo * L.B.h * W.r ((L.desk D).obj L.B L.w))) :
    k.engine.Price L D M (C * L.B.ell) t := by
  intro sized
  obtain ⟨e,he,hc⟩ := estimate sized
  refine ⟨e,he,fun i s => ?_⟩
  let a : Ask := ⟨t,e,2 * L.B.nuLo⟩
  have f := h.fire_fee hw a ht (h.cone_fee a hc) i s
  rw [← (FusionLaw.get k).hit h ht i s] at f
  have rk : W.r (k.host L D) = k.engine.mult L D * L.B.mass := by
    rw [host, Engine.host, W.r_mul, L.slot_rank, Engine.mult]
    exact mul_right_comm _ _ _
  refine ⟨f.reg, f.le.trans ?_⟩
  rw [rk, Box.mass]
  exact le_of_eq (by ring)

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
