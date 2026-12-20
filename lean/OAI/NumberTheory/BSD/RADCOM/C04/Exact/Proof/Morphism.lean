module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Stage
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank

/-!
# Balanced kernel and saturated image
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet} {F G : W.C.RF}

namespace IsHom
variable {m : SlotV → W.C.Arr}
  (h : F.IsHom G m)

include h

lemma len_tape_add (f : F.BaseRF P) (g : G.BaseRF P)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    len (W.η.arr (m (.tape (u+v)))) =
      len (W.η.arr (m (.tape u))) + len (W.η.arr (m (.tape v))) := by
  obtain ⟨p,hp,q,hq,ne⟩ := P.exists_pair
  rw [← ((h.tapeSq f.valid g.valid p q u v).map W.η).len
    (f.tapeTest_iso hp hq ne hu hv).2 (g.tapeTest_iso hp hq ne hu hv).1,
    W.η.arr_plusT, len_plus]

lemma len_tape (f : F.BaseRF P) (g : G.BaseRF P) (u : ℝ) :
    len (W.η.arr (m (.tape u))) = len (W.η.arr (m (.tape 1))) * max u 0 := by
  rcases le_total u 0 with hu|hu
  · rw [max_eq_right hu, mul_zero]
    refine le_antisymm ((len_le_src _).trans ?_) (len_nonneg _)
    rw [W.η.src_arr, (h.on _).src]
    exact le_of_eq ((f.rank_T u).trans (by rw [max_eq_right hu, mul_zero]))
  · set a := max 1 u
    have p : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    have t (x : ℝ) (hx : 0 ≤ x) (le : x ≤ a) :=
      linear_of_add_on p (fun v => len (W.η.arr (m (.tape v))))
        (fun _ _ => len_nonneg _) (fun _ _ v w _ => h.len_tape_add f g v w)
        (x := x) ⟨hx,le⟩
    rw [max_eq_left hu, t u hu (le_max_right ..), t 1 (by norm_num) (le_max_left ..)]
    ring

variable [SlotTheory] (f : F.WeakRF P) (g : G.WeakRF P)
include f g

lemma len_vertex (i : SlotV) :
    len (W.η.arr (m i)) = len (W.η.arr (m (.tape 1))) * i.scale := by
  cases i with
  | tape u => exact h.len_tape f.toBaseRF g.toBaseRF u
  | slot B w =>
    obtain ⟨p,hp⟩ := P.exists_mem
    have eq (x y) (le : x ≤ y) :=
      ((h.radSq f.valid g.valid B p x y).map W.η).len
        (f.sharp _ hp le).generic.2 (g.sharp _ hp le).generic.1
    rw [eq _ _ (le_max_left w B.mass), ← eq _ _ (le_max_right w B.mass),
      ← ((h.evalSq f.valid g.valid B B.mass).map W.η).len
        (f.stage.massIso B).2 (g.stage.massIso B).1,
      h.len_tape f.toBaseRF g.toBaseRF, max_eq_left B.mass_nonneg]
    rfl

lemma kernel_balanced : W.Balanced F (fun i => (m i).ker) where
  toIsCut := h.isCut_ker f.valid
  saturated i := (g.bundle i).saturated_ker (h.on i)
  neutral w := by
    have a := h.tape.on w
    change W.Neutral ((F.tape.obj w).sub (m _).ker)
    rw [← a.src]
    exact Wide.kernel _ (a.src ▸ f.tape.neutral w) (a.tgt ▸ g.tape.neutral w)
  rank := by
    refine ⟨F.ρ - len (W.η.arr (m (.tape 1))), fun i => ?_⟩
    rw [W.r_sub ((h.isCut_ker f.valid).le i), W.η.cut_kerT, sub_mul,
      ← f.rank, ← h.len_vertex f g, eq_sub_iff_add_eq, add_comm,
      len_add_ker, W.η.src_arr, (h.on i).src]
    rfl

lemma satIm_balanced :
    W.Balanced G (fun i => W.sat (G.obj i) (W.η.cut (m i).im)) := by
  have c := h.isCut_im
  have r i := (g.bundle i).reg (c.le i)
  refine { toIsCut := ⟨fun i => (r i).sat_le, fun e => ?_⟩
           saturated := fun i => (r i).saturated
           neutral := fun w => ?_
           rank := ⟨len (W.η.arr (m (.tape 1))), fun i => ?_⟩ }
  · apply (r _).map_sat_le (r _) (g.valid e)
    rw [← W.η.cut_mapT]
    · exact W.η.cut_mono (c.stable e)
    · rw [(g.valid e).src]; exact c.le _
  · have a := h.tape.on w
    have nq : W.Neutral ((G.T w).quot (m (.tape w)).im) := by
      change W.Neutral ((G.tape.obj w).quot _)
      rw [← a.tgt]
      exact Wide.cokernel _ (a.src ▸ f.tape.neutral w) (a.tgt ▸ g.tape.neutral w)
    have s : W.Saturated (G.obj (.tape w)) (m (.tape w)).im :=
      ⟨c.le _, nq.bundle⟩
    rw [s.sat_eq rfl]
    exact ((g.tape.neutral w).sub_iff s.le).mpr
      (((g.tape.neutral w).quot_iff s.le).mp nq)
  · rw [W.r_sub (r i).sat_le, (r i).eta_sat, W.η.cut_imT]
    exact h.len_vertex f g i

end IsHom
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
