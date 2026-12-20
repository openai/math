module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Primitive
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Joint
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Equality
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic

/-! Drum primitives from restriction family theory. -/

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

namespace Drum

variable {W : Coh} [W.Here] [BackAPI]

omit [W.Here] in
private theorem direct_of_span {ι : Type} [Fintype ι] {A : W.C.Ob} {B : ι → W.C.Ob}
    (f : ι → W.C.Arr) (hf : ∀ i, f i :ₒ A ⟶ B i)
    (inj : ∀ U : W.G.Cut, U ≤ (W.η.ob A).full → (∀ i, U ≤ (W.η.arr (f i)).ker) → U = ⊥)
    (sum : ∑ i, W.r (B i) ≤ W.r A) :
    Direct (W.H A) (fun i => (W.Harr (f i).back).im) := by
  apply Direct.of_sup
  · simp_rw [W.Harr_back, W.H_eq]
    apply (Ob.orth_inj (by
      refine Finset.sup_le fun i _ => ?_
      have := hf i; wt) le_rfl).mp
    rw [Ob.orth_full]
    refine inj _ (by wt) fun i => ?_
    rw [← (W.η.arr_on (hf i)).orth_im]
    apply (W.η.ob A).orth_anti
    exact Finset.le_sup (f := fun i => (W.η.arr (f i)).back.im) (Finset.mem_univ i)
  rw [W.rk_H]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) sum
  rw [Arr.len_im, ← W.rk_H, ← (W.Harr_on (hf i).back).src]
  exact Arr.len_le_src _

private theorem ker_sharp {v : W.Place} {A B f lo hi}
    (s : v.Sharp A B f lo hi) {d} (hd : hi ≤ d) :
    W.bmass (v.bredArr d f.back).ker = W.d B - W.d A := by
  have p := s.nonneg.trans (s.le.trans hd)
  rw [← s.loss,
    ← v.defect_eq_loss_of_power p s.on.tgt s.target (s.upper_le hd),
    v.defect_of_eta_epi p s.on.tgt s.target s.generic.epi,
    v.bredArr_back, bmass_orth (A := v.red d B) (by have := s.on; wt),
    (v.redArr_on d s.on).orth_ker]

private theorem primitives [BackLocal] [SlotTheory] : Primitives W where
  mono_ev {_} h {_ _} hw := by
    rw [ev, bev, W.Harr_back]
    exact (h.rf.maxEval.eval_epi hw).back
  epi_ev {_} h {_ _} hw := by
    rw [ev, bev, W.Harr_back]
    exact (h.rf.maxEval.eval_mono hw).back
  mono_up {_} h {_ _} hab w := by
    rw [up, bup, W.Harr_back]
    exact (h.rf.epi_eta_res hab w).back
  direct_ev {D} h {_ _ B} hd {w} hw := by
    refine direct_of_span (B := fun i => D.S (B i) w)
      (fun i => D.Y.eval (B i) w) (fun _ => h.rf.valid.eval ..) ?_ ?_
    · intro U a b
      exact le_bot_iff.mp (((h.rf.valid.ker_arr_joint_iff W.η B w U).mpr ⟨a,b⟩).trans_eq
        (h.rf.maxEval.joint_mono hd hw.ge).ker)
    · simp only [h.rank_S, h.rank_T', ← Finset.mul_sum, hw]
      exact mul_le_mul_of_nonneg_left (le_max_left ..) h.pos.le
  direct_up {D} h {_ _ B A} ha w := by
    refine direct_of_span (B := fun i => D.S (A i) w)
      (fun i => D.Y.res B (A i) w) (fun _ => h.rf.valid.res ..) ?_ ?_
    · intro U a b
      exact le_bot_iff.mp (((h.rf.valid.ker_arr_jointRes_iff W.η B A w U).mpr ⟨a,b⟩).trans_eq
        (h.rf.iso_jointRes ha w).mono.ker)
    · simp [h.rank_S, ← Finset.mul_sum, ha.sum_mass]
  del_low {_} h {_} hp {_ _} hu {_} hd {_} low := by
    rw [bdel, Place.bredArr_back, (h.rf.sharp _ hp hu).redArr_zero hd low, Ob.back_zero_arr]
    rfl
  del_high {_} h {_} hp {_ _} hu {_ _} high := ker_sharp (h.rf.sharp _ hp hu) high
  mono_cross {_} h {_} hp {_} hd {_ _} hab w := (h.rf.epi_cross hp hd hab w).back
  cross_of_le {_} h {_} hp {_} hd {_ _} hab w := by
    rw [cross, h.rf.cross_of_le hp hd hab, bup, Place.bredArr_back]
  cross_comp {_} h {_} hp {_} hd {_ _ _} hb ha w := by
    rw [cross, cross, ← Arr.back_comp, h.rf.cross_comp hp hd ha hb, cross]
  ev_cross {_} h {_} hp {_} hd {_ _} hab w := by
    rw [bev, cross, Place.bredArr_back, ← Arr.back_comp,
      (h.rf.isCross hp hd hab).eval, bev, Place.bredArr_back]
  del_cross {_} h {_} hp {_} hd {_ _} hab q w u := by
    rw [bdel, cross, Place.bredArr_back, ← Arr.back_comp,
      (h.rf.isCross hp hd hab).rad, Arr.back_comp, cross, bdel, Place.bredArr_back]
  extend {_} h {_} x :=
    ⟨h.rf.right x.neutral, by rw [ρ_extend]; exact mul_pos h.pos x.pos, h.p_mem, h.q_mem, h.ne⟩
  cross_extend {D} h {X} x {p} hp {d} hd {A B} hab w := by
    let v := W.place p
    have e : (D.extend X).cross p d A B w = D.cross p d A B w * X.back.id := by
      simpa only [Arr.back_mul, Ob.back_id] using!
        congrArg Arr.back (h.rf.cross_right x.neutral hp hd hab w)
    rw [← v.bredArr_local hd ((D.extend X).cross_on ..), e, v.bredArr_mul hd,
      v.bredArr_local hd (D.cross_on ..), v.bredArr_id]

end Drum

public theorem drumAPI [BackAPI] [BackLocal] [SlotTheory] : DrumAPI where
  primitives _ := Drum.primitives

end OAI.NumberTheory.BSD.RADCOM.C14
