module

public import OAI.NumberTheory.BSD.C10.Stage.Total

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XSystem
open ShaFiniteness.Stage.Transport External

variable {e : Engine} {Ω : Sample} (S : XSystem e Ω)

/-- Simultaneous stage refinement and amplification. -/
structure Widen {i : S.Sel} {I : Idx} {t : XStage I (Ω.pow I)}
    (f : (S.space i I).Emb t) (F : e.External) where
  j : S.Sel
  le : i ≤ j
  emb : t.Emb (S.space j I)
  emb_under : f.trans emb = S.stepPow le I
  ampSlot : (S.ampPow i I ⊗ₓ F).Slot (S.ampPow j I)
  ampSlot_under : ampSlot.comp (.left _ _) = S.slotPow le I

namespace Widen

variable {S} {i : S.Sel} {I : Idx} {t : XStage I (Ω.pow I)}
variable {f : (S.space i I).Emb t} {F : e.External}
variable (w : S.Widen f F)

include w in
theorem pos : 0 < F.lim.vol := by
  refine F.lim.vol_nonneg.lt_of_ne ?_
  intro h
  have hvol := w.ampSlot.backed_aux.lim_vol
  rw [ampPow_vol, tens_lim, ShaFiniteness.Stage.TensorVol.vol_tens, ← h, mul_zero, zero_mul] at hvol
  exact one_ne_zero hvol

variable (E : e.External)

/-- On word coefficients: absorb a trailing amplifier. -/
def slot : (S.total i I E ⊗ₓ F).Slot (S.total w.j I E) :=
  let X := S.ampPow i I
  (w.ampSlot.tens (.id E)).comp (.iso ((X.assoc E F).trans
    (((Iso.refl X).tens (E.braid F)).trans (X.assoc F E).symm)))

theorem slot_under :
    (w.slot E).comp (.left _ _) = S.liftSlot w.le I E := by
  apply Slot.ext_lr <;> simp [slot, liftSlot, total, w.ampSlot_under]

theorem slot_right :
    (w.slot E).comp (.right _ _) = (Slot.left _ _).comp
      (w.ampSlot.comp (.right _ _)) := by
  simp [slot, total]

theorem vol :
    (S.total w.j I E).lim.vol =
      (S.total i I E ⊗ₓ F).lim.vol * F.lim.vol⁻¹ := by
  rw [total_vol, tens_lim, ShaFiniteness.Stage.TensorVol.vol_tens, total_vol,
    mul_assoc, mul_inv_cancel₀ w.pos.ne', mul_one]

theorem slot_natural {E G : e.External} (p : E.Slot G) :
    (w.slot G).comp (((Slot.id _).tens p).tens (.id _)) =
      ((Slot.id _).tens p).comp (w.slot E) := by
  apply Slot.ext_lr
  · rw [Slot.comp_assoc, Slot.tens_comp_left, ← Slot.comp_assoc, slot_under,
      Slot.comp_assoc, slot_under]
    simp [liftSlot, ← Slot.tens_comp]
  · simp [slot_right]

end Widen

/-- Amplification by any positive-volume member of the supply. Add also
a compensating weight of inverse volume. -/
theorem amplify_pos [e.Coherent] (i : S.Sel) (F : e.External)
    (hF : S.supply.Has F) (hv : 0 < F.lim.vol) :
    ∃ (j : S.Sel) (h : i ≤ j) (p : (S.amp i ⊗ₓ F).Slot (S.amp j)),
      p.comp (.left _ _) = S.slot h := by
  let G := e.weight F.lim.vol⁻¹
  obtain ⟨j,h,p,hp⟩ := S.amplify i (F ⊗ₓ G) (hF.tens (S.supply.weight _)) (by
    unfold G
    rw [tens_lim, ShaFiniteness.Stage.TensorVol.vol_tens,
      e.weight_lim_vol_of_nonneg (inv_nonneg.mpr hv.le), mul_inv_cancel₀ hv.ne'])
  exact ⟨j,h,p.comp ((Slot.id _).tens (.left F G)), by simpa using hp⟩

/-- On words. Tensor an amplification slot, using the extra factor
only once. -/
theorem amplify_pow [e.Coherent] (i : S.Sel) (I : Idx) [Nonempty I]
    (F : e.External) (hF : S.supply.Has F) (hv : 0 < F.lim.vol) :
    ∃ (j : S.Sel) (h : i ≤ j)
      (p : (S.ampPow i I ⊗ₓ F).Slot (S.ampPow j I)),
      p.comp (.left _ _) = S.slotPow h I := by
  obtain ⟨j,h,p,hp⟩ := S.amplify_pos i F hF hv
  let X := fun _ : I => S.amp i
  let Y := fun _ : I => F
  obtain ⟨a⟩ := ‹Nonempty I›
  have ht : (Slot.iso (tensorTens X Y).symm).comp (.left _ _) =
      Slot.tensor (fun n => .left (X n) (Y n)) := by
    ext n : 1
    simp only [extproj, ShaFiniteness.Stage.Slot.iso_tensorTens_symm_comp_left]
  refine ⟨j, h, ((Slot.tensor fun _ => p).comp (.iso (tensorTens X Y).symm)).comp
    ((Slot.id _).tens (Slot.single Y a)), ?_⟩
  rw [Slot.comp_assoc, Slot.tens_comp_left, Slot.comp_id, Slot.comp_assoc, ht,
    ← Slot.tensor_comp]
  simp only [X, Y, hp]

theorem widen [e.Coherent] {i : S.Sel} {I : Idx} [Nonempty I]
    {t : XStage I (Ω.pow I)} (f : (S.space i I).Emb t)
    (loc : t.A → I)
    (ht : t.Split (.pow I Ω) loc) (hf : ∀ a, loc (f.anc a) = Prod.fst a)
    (F : e.External) (hF : S.supply.Has F) (hv : 0 < F.lim.vol) :
    Nonempty (S.Widen f F) := by
  obtain ⟨j,h,g,hg⟩ := S.saturate_pow i I f loc ht hf
  obtain ⟨k,d,p,hp⟩ := S.amplify_pow i I F hF hv
  obtain ⟨l,hj,hk⟩ := exists_ge_ge j k
  exact ⟨{
    j := l
    le := h.trans hj
    emb := g.trans (S.stepPow hj I)
    emb_under := by rw [← XStage.Emb.trans_assoc, hg]; exact S.stepPow_trans h hj I
    ampSlot := (S.slotPow hk I).comp p
    ampSlot_under := by rw [Slot.comp_assoc, hp, S.slotPow_comp]
  }⟩

end OAI.NumberTheory.BSD.C10.XSystem
