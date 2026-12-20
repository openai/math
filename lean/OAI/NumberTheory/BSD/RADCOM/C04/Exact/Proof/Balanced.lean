module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Degree
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Frame
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawCut
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Balanced cuts
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr Filter Topology

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

section

variable [W.KD P] [SlotTheory] [SlotAffine]

lemma Frame.full {L R : W.C.RF} {u v} (t : Frame P F L R u v) (f : F.IsRF P) :
    L.IsRF P ∧ R.IsRF P := by
  obtain ⟨l,r⟩ := t.weak f.toWeakRF
  by_cases z : F.ρ = 0
  · have := t.rho_add
    rw [z, eq_comm, add_eq_zero_iff_of_nonneg L.ρ_nonneg R.ρ_nonneg] at this
    rw [l.ρ_eq_zero_iff.mp this.1, r.ρ_eq_zero_iff.mp this.2, ← f.ρ_eq_zero_iff.mp z]
    exact ⟨f,f⟩
  have nn (B : Box) (w : ℝ) (h : B.mass ≤ w) :
      0 ≤ L.defect B w ∧ L.defect B w ≤ F.defect B w ∧
      0 ≤ R.defect B w ∧ R.defect B w ≤ F.defect B w := by
    have sum : L.defect B w + R.defect B w = F.defect B w := by
      apply mul_right_cancel₀ z
      linear_combination
        l.defect_rel f.toWeakRF B w + r.defect_rel f.toWeakRF B w -
          F.ρ * t.d_add B w + (W.d (F.S B w) - F.defect B w) * t.rho_add
    rw [← sum]
    have nl := l.defect_nonneg (l.maxEval.eval_epi h)
    have nr := r.defect_nonneg (r.maxEval.eval_epi h)
    exact ⟨nl, le_add_of_nonneg_right nr, nr, le_add_of_nonneg_left nl⟩
  have ev B := (eventually_ge_atTop _).mono (nn B)
  exact ⟨⟨l, fun B => tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (f.full B)
      ((ev B).mono fun _ h => h.1) ((ev B).mono fun _ h => h.2.1)⟩,
    ⟨r, fun B => tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (f.full B)
      ((ev B).mono fun _ h => h.2.2.1) ((ev B).mono fun _ h => h.2.2.2)⟩⟩

end

omit [W.Here] in
lemma Formed.of_rank (z : ℝ) (l : F.RFLaws P)
    (b : ∀ i, W.Bundle (F.obj i))
    (n : ∀ w, W.Neutral (F.T w))
    (r : ∀ i, W.r (F.obj i) = z * i.scale) : F.Formed P := by
  have e : F.ρ = z := (r (.tape 1)).trans (by simp)
  exact ⟨l,b,n,e.symm ▸ r⟩

public lemma IsRF.split [W.KD P] [SlotTheory] [SlotAffine]
    (f : F.IsRF P) {U} (h : W.Balanced F U) :
    (F.sub U).IsRF P ∧ (F.quot U).IsRF P := by
  refine Frame.full (u := F.incl U) (v := F.proj U) ?_ f
  obtain ⟨z,eq⟩ := h.rank
  refine
    { left := .of_rank z (f.sub h.toIsCut)
        (fun i => (f.bundle i).sub _) h.neutral eq
      right := .of_rank (F.ρ - z) (f.quot h.toIsCut)
        (fun i => (h.saturated i).bundle)
        (fun w => ?_) (fun i => ?_)
      first := h.isHom_incl f.valid
      second := h.isHom_proj f.valid
      exact := fun _ => Ob.shortExact .. }
  · have t := f.tape.neutral w
    exact (t.quot_iff (h.le _)).mpr ((t.sub_iff (h.le _)).mp (h.neutral w))
  · rw [obj_quot, W.r_quot (h.le i), ← W.r_sub (h.le i), eq, f.rank, sub_mul]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
