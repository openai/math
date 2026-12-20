module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defect
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic

/-!
# When a single reduction accounts for the entire loss

For a generic epimorphism, this happens iff the image contains
the power at that duration, as for an isogeny sharp to that depth.
We show directly how the equality passes to rational cuts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

-- API for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {f : W.C.Arr}
  {X Y : W.G.Cut} {h k : ℝ}

namespace Place
variable (v : W.Place)

private theorem shrink_iff (h : ℝ) {I Z : W.C.Cut} (u : Z ≤ B.full) (l : I ≤ Z)
    (e : W.η.cut I = W.η.cut Z) :
    W.charge ((v.reduce h B).map Z) - W.charge ((v.reduce h B).map I)
        = W.charge Z - W.charge I ↔
      Z ⊓ v.power h B ≤ I := by
  rwₒ [W.charge.map_eq_gap, W.charge.map_eq_gap, Charge.gap, Charge.gap,
    ker_reduce, sub_sub_sub_comm, sub_eq_self, _root_.sub_eq_zero]
  have le : I ⊓ v.power h B ≤ Z ⊓ v.power h B := inf_le_inf l le_rfl
  constructor
  · intro q
    rw [← W.eq_of_charge_le le (inf_le_left.trans u) ?_ q.le]
    · exact inf_le_left
    · rwₒ [W.η.cut_infT (l.trans u), W.η.cut_infT u, e]
  · intro h
    exact congrArg _ (le_antisymm (le_inf h inf_le_right) le)

theorem defect_eq_loss_iff (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B) :
    v.defect h f = W.loss f ↔ W.sat B (W.η.arr f).im ⊓ v.power h B ≤ f.im := by
  have r := b.reg_im t
  rw [v.defect_eq_im p t b, W.loss_eq_sub ⟨rfl, t⟩ b,
    v.im_redArr h t, r.spec_eq_reduce v p, deg, shrink_iff _ _ r.sat_le]
  · rwₒ [r.le_sat_iff, W.η.cut_imT]
  · rw [W.η.cut_imT, r.eta_sat]

theorem defect_eq_loss_iff_of_epi (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (e : (W.η.arr f).Epi) :
    v.defect h f = W.loss f ↔ v.power h B ≤ f.im := by
  rwₒ [v.defect_eq_loss_iff p t b, e.im, W.η.tgt_arr, t, sat_full, inf_of_le_right]

theorem defect_eq_loss_of_power (p : 0 ≤ h) (t : f.tgt = B) (b : W.Bundle B)
    (le : v.power h B ≤ f.im) : v.defect h f = W.loss f :=
  (v.defect_eq_loss_iff p t b).mpr (inf_le_right.trans le)

theorem cutDefect_eq_loss_iff (p : 0 ≤ h) (hf : f :ₒ A ⟶ B) (a : W.Reg A X) (b : W.Reg B Y) :
    v.cutDefect h f X Y = W.cutLoss f X Y ↔
      W.sat B ((W.η.arr f).map X ⊔ Y) ⊓ v.power h B ≤
        f.map (W.sat A X) ⊔ W.sat B Y := by
  have r := (a.map b.bundle hf).sup b
  rw [v.cutDefect_eq_sup p hf (a.dom v) (b.dom v), W.cutLoss_eq_sub hf a b,
    r.spec_eq_reduce v p, a.spec_eq_reduce v p, b.spec_eq_reduce v p,
    v.map_redArr_reduce h hf, ← map_sup, deg, shrink_iff _ _ r.sat_le]
  · rwₒ [r.le_sat_iff, W.η.cut_sup, a.eta_map_sat hf.src, b.eta_sat]
  · rw [W.η.cut_sup, a.eta_map_sat hf.src, b.eta_sat, r.eta_sat]

/-- If one reduction exhausts the loss, it also exhausts loss on each subinterval. -/
theorem cutDefect_eq_loss (p : 0 ≤ h) (hf : f :ₒ A ⟶ B)
    (a : W.Reg A X) (b : W.Reg B Y)
    (lo : (W.η.arr f).ker ≤ X) (hi : Y ≤ (W.η.arr f).map X)
    (e : v.defect h f = W.loss f) :
    v.cutDefect h f X Y = W.cutLoss f X Y := by
  rw [v.defect_eq_loss_iff p hf.tgt b.bundle] at e
  rw [v.cutDefect_eq_loss_iff p hf a b, sup_of_le_left hi]
  have r := a.map b.bundle hf
  have le : W.sat B ((W.η.arr f).map X) ⊓ v.power h B ≤ f.im := by
    apply le_trans _ e
    refine inf_le_inf ?_ le_rfl
    rwₒ [(b.bundle.reg_im hf.tgt).le_sat_iff, r.eta_sat]
    exact map_le_im ..
  refine le_trans ?_ le_sup_left
  have c := r.sat_comap hf
  rwₒ [comap_map_of_le lo] at c
  rw [c, map_comap]
  exact le_inf le inf_le_left

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
