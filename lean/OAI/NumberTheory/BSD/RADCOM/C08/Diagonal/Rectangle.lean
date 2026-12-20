module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.RectTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Below
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel

namespace OAI.NumberTheory.BSD.RADCOM.C08
open Sheet Ob Arr Profile OAI.NumberTheory.HeckeWeil.AR

section
variable {W : Coh} [W.Core] {G : QGroup}
variable [CoreTheory] {R : Rotor W G} [R.Law]
variable {T S : Kernel W G}

/-- Cumulative gain for intersections with diagonal at compactly lower profile. -/
private theorem gain_diag {P Q : Profile G} (hP : P.Lsc) (h : Q ≪ₚ P) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {T S : Kernel W G}, T.Normal R → S.Input R →
        ∀ {E : Profile G}, E.Lsc → E.ThinAt 1 δ →
          R.Gain T S.obj E (S.ker P) (T.diag S Q) 0 := by
  obtain ⟨δ, hδ, hs⟩ := h.freq_slack hP
  refine ⟨δ, hδ, fun {T S} hT hS {E} hE he => ?_⟩
  have hrect {F H : Profile G} (r : Q.Rect F H) :
      R.Gain T S.obj E (S.ker P) (T.rect S F H) 0 := by
    suffices R.Agree S.obj E F (S.ker P) (S.ker H) 0 by
      simpa only [zero_mul, Kernel.rect] using this.gain hT hE
    apply hS.agree_zero
    intro θ x y hx he' hy
    let a := x * θ
    let b := y * θ
    have ea : F.rt θ a = F x := by simp [a, rt_apply]
    have eb : H.rt θ b = H y := by simp [b, rt_apply]
    have k := r.rt θ (ea.trans_gt hx) (eb.trans_gt hy)
    rw [ea, eb] at k
    have kp : 0 < Q (b * a⁻¹) :=
      pos_of_mul_pos_right ((add_pos (mul_pos a.R_pos hx) (mul_pos b.R_pos hy)).trans_le k)
        b.R_pos.le
    have kd : dist (b * a⁻¹) b ≤ δ := by
      simpa using (dist_mul_left b a⁻¹ 1).trans_le
        (by rw [← inv_one, dist_inv_inv]; exact he.dist_le he')
    have gap := mul_le_mul_of_nonneg_left (hs kp kd).1 a.R_pos.le
    have eq : a.R * (b * a⁻¹).R = b.R := by
      rw [Z.R_mul b, Z.R_inv, mul_left_comm, mul_inv_cancel₀ a.R_ne_zero, mul_one]
    rw [mul_add, ← mul_assoc, eq, ← mul_assoc, eq] at gap
    calc
      _ = (a.R * F x + b.R * H y) + a.R * E a := by dsimp [a,b]; ring
      _ ≤ b.R * Q (b * a⁻¹) + a.R * δ :=
        add_le_add k (mul_le_mul_of_nonneg_left (he.le _) a.R_pos.le)
      _ ≤ _ := gap
  refine pred_iInf (Rotor.gain_closed ..) (fun b : Q.Box => hrect b.rect) ?_
  intro b X hX
  simpa only [add_zero] using hX.inf (hrect b.rect)

section
variable (hT : T.Input R) (hS : S.Input R)
include hT hS

private theorem core_rect (F H) :
    R.action.Core (T.obj*S.obj) (T.rect S F H) :=
  (hT.core F).cyl (hS.core H)

private theorem tr_rect (F H z) :
    R.action.tr (T.obj*S.obj) (T.rect S F H) z =
      T.rect S (F.rt z) (H.rt z) := by
  rw [Kernel.rect, (hT.core F).tr_cyl (hS.core H), hT.tr_ker, hS.tr_ker]
  rfl

private theorem core_diag (P) :
    R.action.Core (T.obj*S.obj) (T.diag S P) :=
  CoreAction.core_iInf (fun _ : P.Box => core_rect hT hS ..)

private theorem clear_diag (P) :
    W.Clear (T.obj*S.obj) (T.diag S P) := by
  have hc := core_diag hT hS P
  apply hc.clear
  intro z
  refine (eq_of_len_eq ?_ (hc.len_tr z).symm).symm
  rw [Kernel.diag, CoreAction.tr_iInf (fun _ : P.Box => core_rect hT hS ..)]
  apply le_ciInf
  intro b
  rw [tr_rect hT hS]
  exact T.diag_le_rect S (b.rect.rt z)

private theorem diag_increment {P F H} (h : Rect P F H) (M N) :
    T.diag S P ⊓ (T.ker M * S.ker N) ≤ T.rect S (M+F) (N+H) := by
  apply le_of_gap
  apply ((hT.collapse M F).cyl (hS.collapse N H)).gap_le
  · exact ((core_diag hT hS P).inf ((hT.core M).mul (hS.core N))).visible
  · refine Filter.Eventually.of_forall fun n => (gap_of_le ?_).le
    have hk := T.diag_le_rect S (h.rt (Z.tau (-n)))
    rw [inf_comm]
    refine (inf_le_inf le_rfl hk).trans ?_
    rw [Kernel.rect, Coh.cyl, Cut.mul_inf_cross
      (hT.ker_le _) (hT.ker_le _) (hS.ker_le _) (hS.ker_le _)]
    exact sup_le_sup (mul_le_mul_right (hS.ker_le _) _) (mul_le_mul_left (hT.ker_le _) _)

end

/-- Capacity unchanged when clipping at a zero-loss clear gain constraint. -/
private theorem gain_cap {A F X U} (h : R.Gain T A F X U 0)
    (hc : W.Clear (T.obj*A) U) :
    let Y := W.cyl T.obj A (T.ker F) X
    W.cap (T.obj*A) (Y ⊓ U) F.comass = W.cap (T.obj*A) Y F.comass := by
  intro Y
  have g := hc.neutral.bundle.good
  unfold Coh.cap Deg.cap
  apply le_antisymm
  · rw [(g.restrict_le _).H_le_iff]
    rintro Z ⟨hr, hle⟩
    exact (g.restrict_le Y).score_le_H _ ⟨hr, hle.trans inf_le_left⟩
  · rw [(g.restrict_le Y).H_le_iff]
    rintro Z ⟨(hr : W.Reg (T.obj*A) _), hle⟩
    refine le_trans ?_ ((g.restrict_le (Y ⊓ U)).score_le_H _
      ⟨hr.inf hc.reg, inf_le_inf hle le_rfl⟩)
    rw [Deg.score, Deg.score, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
    have k := h.clip hr hle hc
    rw [add_zero] at k
    exact k

private theorem rectangleSpec [R.action.CapScaling] : R.RectangleSpec where
  clear_diag hT hS P := clear_diag hT hS P
  increment hT hS _ _ _ h M N := diag_increment hT hS h M N
  cutter {P Q} hP _ h := by
    obtain ⟨δ, hδ, hd⟩ := gain_diag (R := R) hP h
    refine ⟨δ, hδ, fun {T S} hT hS {E} hE he z => ?_⟩
    dsimp only
    have hu := core_rect hT.toInput hS E P
    have hc := clear_diag hT.toInput hS Q
    rw [← tr_rect hT.toInput hS E P z]
    have k := (hu.inf (hc.core R.action)).cap_tr z E.comass
    rw [hu.tr_inf (hc.core R.action), hc.tr] at k
    rw [Coh.capAt, Coh.capAt, k, hu.cap_tr, Kernel.rect,
      gain_cap (hd hT hS hE he) hc]

end

public theorem rectangleTheory [CoreTheory] [SectionTheory] : RectangleTheory where
  spec _ := rectangleSpec

end OAI.NumberTheory.BSD.RADCOM.C08
