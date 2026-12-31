module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.PrismDepth

/-!
# Aperture as a rank-graded map; depth bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope.Valid

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  [RoomAPI] {R : Scope L W} (h : R.Valid) (w : PosReal)

/-- Grading by aperture color. -/
def tint : RankMono L (R.Win w) where
  toFun := R.color w
  monotone := h.fm.color_mono w
  map_top := by
    apply eq_of_le_of_rk_ge le_top
    rw [h.fm.rk_color, h.rk_top]
    exact (((BTWin.system (0 : R.Room)).rk_top w).trans h.fm.mass).le
  map_bot := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [h.fm.rk_color, rk_bot, rk_bot]
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply _ := by rw [one_mul, h.fm.rk_color]

@[simp] theorem tint_apply (x) : h.tint w x = R.color w x := rfl
@[simp] theorem tint_scale : (h.tint w).scale = 1 := rfl

include h

theorem ge_view (x : Score2 L) : ∀ t, (R.view w x).ge t = R.color w (x.ge t) :=
  Classical.epsilon_spec (p := fun y : Score2 (R.Win w) => ∀ t, y.ge t = R.color w (x.ge t))
    ⟨(h.tint w).mapScore2 x, fun _ => rfl⟩

theorem view_eq (x) : R.view w x = (h.tint w).mapScore2 x := by
  ext t : 2; exact h.ge_view w x t

theorem viewFacts_of (j : ∀ x (p : R.Win w),
    R.J x p.val.val = w.val * pairing (R.view w x) (Score2.ind p)) : R.ViewFacts w where
  ge := h.ge_view w
  mean x := by
    rw [h.view_eq]
    simpa only [tint_scale, one_mul] using! (h.tint w).mean_mapScore x
  law x := by
    rw [h.view_eq]
    exact ((h.tint w).law_mapScore x).trans (one_smul NNReal _)
  add := by simp [h.view_eq]
  scale := by simp [h.view_eq]
  zero := by simp [h.view_eq]
  norm x := by
    rw [h.view_eq, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ← pairing_self, ← pairing_self,
      Score2.pairing_eq, Score2.pairing_eq]
    simpa only [tint_scale, one_mul] using! (h.tint w).pair_self x
  lip x y := by
    rw [h.view_eq, h.view_eq]
    simpa using (h.tint w).dist_le x y
  J_view := j

theorem viewDepth : R.ViewDepth where
  sun_le w _ _ {x y} hx hx' hy hy' := by
    rw [← h.send_prism, ← h.send_prism, dist_eq_d₂]
    exact (h.prism.sends_bounded ⟨_,_,hx,hx'⟩).dist_le_window
      (h.prism.sends_bounded ⟨_,_,hy,hy'⟩) (h.ge_view w x) (h.ge_view w y)
      ⟨hx,hx'⟩ ⟨hy,hy'⟩

end Scope.Valid

end OAI.NumberTheory.Langlands.BlochKato.Section
