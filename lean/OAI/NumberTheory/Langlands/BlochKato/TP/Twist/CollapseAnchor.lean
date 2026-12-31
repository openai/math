module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame.Collapse
import Mathlib.Tactic.Linarith

/-!
# Collapse respects anchors by defect saturation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

lemma vol_loss_le [Finite μ] (p : Base μ) (e : A) :
    vol (p.full (A := A)) - vol (p.attach e) ≤ -A.width e * bandVol p.2 := by
  simp only [vol, wWidth, Base.full, Base.attach, A.width_top, add_zero, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (bandVol_nonneg _)
  have := A.width_nonpos e
  grind

lemma large_loss (p : Base μ) (e : A) :
    ∃ q ≥ p, vol (q.full (A := A)) - vol (q.attach e) = -A.width e * bandVol q.2 := by
  let q := p ⊔ fee (-A.width e) 0
  refine ⟨q, le_sup_left, ?_⟩
  have h : -A.width e ≤ Pin.width q.1 := by
    simpa [fee] using Pin.width_mono (show fee (-A.width e) 0 ≤ q from le_sup_right).1
  simp only [vol, wWidth, Base.full, Base.attach, A.width_top, add_zero, ← sub_mul]
  congr 1
  have := A.width_nonpos e
  grind

lemma extent_run {s : ℝ} (hs : 0 ≤ s) : extent (s, 0) = s := by simp [extent, hs]

namespace Frame
variable [Finite μ] (D : Setting)

lemma defect_collapse_slot (e t p y v) {s : ℝ} (hs : 0 ≤ s) :
    F.rect.defect e (F.slot t (p + collapseRate.pay y v) (s, 0)) ≤
      s * (-A.width e * bandVol p.2) := by
  rw [F.slot_defect, extent_run hs]
  apply mul_le_mul_of_nonneg_left _ hs
  refine (vol_loss_le ..).trans ?_
  have : (p + collapseRate.pay y v).2 = p.2 := by
    simp [Rate.pay, fee, collapseRate_width]
    rfl
  rw [this]

lemma keeps_collapse : Keeps (F.collapse D) := by
  intro e x hx
  obtain ⟨c, hc⟩ := g.exists_incl x
  obtain ⟨s, hs, p₀, k⟩ := F.right_piece D.d c
  obtain ⟨p, hp, m⟩ := large_loss p₀ e
  let S := F.slot 0 (p + D.tax s) (D.d, 0)
  let T := F.slot (atom (root 1) D.d) (p + D.big collapseRate s) (s - D.d, 0)
  have h : F.slot 0 p (s, 0) ≤ S ⊔ T := F.cover_slot D hs p
  have hd : 0 ≤ (D.d : ℝ) := Rat.cast_nonneg.mpr D.hn
  have hdft : F.rect.defect e S + F.rect.defect e T ≤ F.rect.defect e (S ⊔ T) := by
    apply le_trans _ (F.rect.defect_mono e h)
    rw [F.slot_defect 0 p, extent_run (hd.trans hs), m]
    exact (add_le_add (F.defect_collapse_slot e _ p _ _ hd)
      (F.defect_collapse_slot e _ p _ _ (sub_nonneg.mpr hs))).trans
      (by rw [← add_mul, add_sub_cancel])
  have r : F.right 0 x ∈ F.rect.cut e (S ⊔ T) :=
    ⟨h (F.slot_mono _ hp le_rfl (k ((F.right 0).image_mem hc))), F.keeps_right 0 e hx⟩
  rw [F.rect.cut_sup hdft] at r
  refine ((F.picks_collapse D).mem (S := F.rect.cut e S) ?_ ?_ r).2
  · exact fun _ hy => F.slot_region _ _ (in_baseband _) hy.1
  · exact fun _ hy => F.slot_region _ _ (in_back neg_zero.ge) hy.1

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
