module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Clasp

/-! # Strip width from uniqueness -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
abbrev margin (D : Desk) (x : Q) (ρ : ℝ) := Shape.unary D.B (D.trim x ρ)

variable {x : Q} {ρ s t : ℝ} {d : D.U} {a : Intpt} {I : Band}

@[simp] theorem trim_zero (D : Desk) (x) : D.trim x 0 = D.top x := by simp [trim]

private theorem size_margin (hs : s ≤ D.span x d) :
    D.size (d-s • D.trim x ρ) =
      D.A.rest D.w {.inr x} d * (D.span x d - s) := by
  have h : On {.inr x} (D.trim x ρ) :=
    ((on_mark (Finset.mem_singleton_self _) _).smul _).add
      ((on_mark (Finset.mem_singleton_self _) _).smul _)
  have e : D.A.wide D.w (.inr x) (d-s • D.trim x ρ) = D.span x d - s := by
    change D.span x _ = _
    simp [span_sub,trim]
    ring
  unfold size
  rw [D.A.vol_eq_rest D.w {.inr x},Finset.prod_singleton,e,
    max_eq_left (sub_nonneg.mpr hs),sub_eq_add_neg d,
    D.A.rest_add D.w (h.smul s).neg]

/-- An allowed notch throughout the first-order axis. A lower-end
notch needs a nonzero opposing center. -/
structure Notch (a : Intpt) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  bound : ρ ≤ 1
  edge : ρ = 0 ∨ a ≠ 0

namespace Notch

variable (n : Notch a ρ)

include n

theorem trim : 0 ≤ D.trim x ρ := D.trim_nonneg _ n.nonneg n.bound

theorem margin_ok : PlaysWell (D.margin x ρ) := D.unary_ok n.trim

private theorem no_room {b} (hi : I.Pos) (hp : D.Plate x b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : D.wid x d ≤ s+t) :
    D.B.ribbon I b (d - s • D.trim x ρ) ⊓
      panel (D.jet x a) I b d t ≤ ⊥ := by
  rintro v ⟨hv,hg⟩
  rcases n.edge with he|ha
  · rw [he,trim_zero] at hv
    have hg' := panel_div_meet hi hp.lo ht hg hv (by simp [stamp_x])
    have h : D.wid x (d - s • D.top x) ≤ t := by
      simp
      linarith
    rw [panel_div_gone hi hp ht h] at hg'
    exact hg'
  · rw [Desk.trim,smul_add,smul_smul,smul_smul,← sub_sub] at hv
    rw [jet,panel_div hi hp.lo ht] at hg
    change v = 0
    refine gone_origin hi hp ha ht (mul_nonneg hs n.nonneg) ?_ hv ?_
    · simp
      linarith
    · simpa [stamp_x] using hg.2

private theorem cone_margin (hs : 0 ≤ s) :
    (D.margin x ρ).cone I d s = D.B.ray I (d - s • D.trim x ρ) := by
  rw [margin,Shape.unary_cone D.closed n.trim,posPart_eq_self.mpr hs]

private theorem unique (hd : Dry d) (hi : I.Pos)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : D.span x d = s+t) :
    (D.margin x ρ).cone I d s ⊓ (D.jet x a).cone I d t = ⊥ := by
  obtain ⟨b,hp⟩ := D.exists_plate x
  rw [n.cone_margin hs]
  have tr := trail_div (p := stamp x a) (hd x).le ht hp.lo
  refine bot_unique (((D.trail_ray b _).meet tr).le D.trail_bot hi ?_)
  intro J hj
  rw [shot_sub,smul_smul]
  exact n.no_room hj hp (mul_nonneg J.lo_nonneg hs) (mul_nonneg J.lo_nonneg ht)
    (by rw [hp.shot_wid hw,mul_add,smul_eq_mul])

private theorem cost (hi : I.Pos) (hs : 0 ≤ s) (hw : s ≤ D.span x d) :
    D.E.dime ((D.margin x ρ).cone I d s) =
      (D.A.rest D.w {.inr x} d * (D.span x d - s)) * I.mass 0 := by
  rw [n.cone_margin hs,D.exc.dime_ray hi]
  exact congrArg (· * I.mass 0) (size_margin hw)

omit n in
private theorem bill {A B C : AddSubgroup D.R}
    (ha : D.E.Tidy A) (hb : D.E.Tidy B) (hc : D.E.Tidy C)
    (hle : C ≤ A) (he : C ⊓ B = ⊥) (k : ℝ) (h : D.E.dime A ≤ k + D.E.dime C) :
    D.E.h (↑(A ⊓ B) : Set D.R) {0} ≤ ENNReal.ofReal k := by
  change D.E.size (A ⊓ B) ≤ _
  rw [(ha.inf hb).size_ofReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hv := hc.valuation (ha.inf hb)
  rw [← inf_assoc,inf_eq_left.mpr hle,he,D.E.dime_bot] at hv
  linarith [ha.dime_le (show C ⊔ (A ⊓ B) ≤ A from sup_le hle inf_le_left)]

/-- The homogeneous packing strip costs at most the fraction δ
of the volume. -/
theorem clasp {c} (hle : c ≤ d) (hd : Dry d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : D.span x d = s+t)
    (hb : D.Beam c ((D.margin x ρ).triangle (D.jet x a)) d (s+t)) :
    Clasp c d (D.margin x ρ) (D.jet x a) s t where
  le := hle
  left := n.margin_ok
  right := D.jet_ok x a
  hs := hs
  ht := ht
  beam := hb
  width I hi δ hδ hk := by
    have hp := mul_nonneg hδ ht
    have hp' : δ*t ≤ t := mul_le_of_le_one_left ht hk
    have e := n.unique (x := x) hd hi (add_nonneg hs hp) (sub_nonneg.mpr hp')
      (by rw [hw]; ring)
    have f : PlaysWell (D.margin x ρ) := n.margin_ok
    have g := D.jet_ok x a
    refine bill (f.tidy_cone hi ..) (g.tidy_cone hi ..) (f.tidy_cone hi ..)
      (f.reg.cone_mono le_rfl le_rfl (le_add_of_nonneg_right hp)) e _ ?_
    have e0 := size_margin (ρ := ρ) (show 0 ≤ D.span x d by linarith)
    rw [zero_smul,sub_zero,sub_zero] at e0
    rw [n.cost hi hs (by linarith), n.cost hi (add_nonneg hs hp) (by linarith),e0,hw]
    rw [← sub_nonneg]
    refine le_trans (mul_nonneg (mul_nonneg (mul_nonneg hδ hs) (D.A.rest_nonneg D.w {.inr x} d))
      (Band.mass_nonneg hi 0)) (le_of_eq ?_)
    ring

end Notch

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
