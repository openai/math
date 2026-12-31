module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.EdgeBinary

/-!
# Collapse covering
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

def collapseRate : Rate μ := Rate.pair (root 1) 1

lemma collapseRate_width : (collapseRate (μ := μ)).wide = 0 := by
  classical
  apply le_antisymm _ collapseRate.wn
  intro i
  exact max_le ((root_width 1 (some i)).trans (by simp [Z, width_X])) (by simp [width_one])

variable (D : Setting)

def Setting.tax (s : ℝ) : Base μ := D.cheap collapseRate s

namespace Frame
variable [Finite μ]

/-- Cost-cheap collapse through the base band modulo the root ideal at one.
Initially pay width ε by tiling; tends away with the tile size. -/
lemma collapse_cover {s : ℝ} (hs : D.d ≤ s) (z : Stamp μ) :
    F.atMark (lane z (s, 0)) ≤
      F.atMark (lane (z + post (D.tax s)) (D.d, 0)) ⊔
      F.atMark (lane (z + post (D.big collapseRate s)) (s - D.d, 0) + dye (root 1) D.d) := by
  have hd : 0 ≤ (D.d : ℝ) := Rat.cast_nonneg.mpr D.hn
  let L x := lane (z + post (D.tax s)) (x, 0)
  let T := F.atMark (lane (z + post (D.big collapseRate s)) (s - D.d, 0) + dye (root 1) D.d)
  apply F.sup_slack hd
  intro ε he
  change _ ≤ F.atMark (L (D.d + ε)) ⊔ T
  apply F.tile (d := D.d) he
  · apply le_sup_of_le_left
    change F.atMark (lane z (D.d, 0)) ≤ _
    apply F.atMono
    simpa using pad_mono z (show 0 ≤ D.tax s from D.cheap_nonneg _ (hd.trans hs))
      (show ((D.d : ℝ), 0) ≤ ((D.d : ℝ) + ε, 0) from ⟨by simpa using he.le, le_rfl⟩)
  intro a b ha hab hb hw
  change F.atMark (lane z (b, -(a : ℝ))) ≤ _
  have e : root (μ := μ) 1 + 1 = Z := by rw [root_one, sub_add_cancel]
  have k := F.binary D (Rate.pair_left (root_linear (.inr rfl)) _)
    (Rate.pair_right one_linear _) (e.symm ▸ z_linear.good.2)
    ha (hab.trans hb) z (b - a, 0)
  rw [e, dye_Z (D.hn.trans ha), lane_bump, map_zero, add_zero, Prod.mk_add_mk,
    sub_add_cancel, zero_add, dye_one (sub_nonneg.mpr ha), add_zero] at k
  refine k.trans (sup_le_sup (F.atMono (lane_mono _ ?_))
    (F.atMono (add_le_add (lane_mono _ ?_) le_rfl)))
  · exact ⟨by dsimp; linarith, by simp⟩
  · exact ⟨by dsimp; linarith, by simp⟩

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
