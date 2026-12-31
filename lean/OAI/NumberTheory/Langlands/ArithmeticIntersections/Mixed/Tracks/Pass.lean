module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Tracks
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Full-score prism evaluation from rectangle comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Set

theorem Tracks.sends_scale {X : Type} [Lattice X] {g : Digit.Geometry X} [g.Laws]
    {u : X} {S H : ℝ} {bar : ℝ → ℝ → X} (h : Tracks g u S H bar)
    (hS : 0 < S) (hH : 0 < H)
    {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
    {o : Y} (Q : Prism L o) {F : Score L} (hF : F.InRange 0 S)
    (sig : X → Y)
    (inf : ∀ {x y}, g.valid x → g.valid y → sig (x ⊓ y) = sig x ⊔ sig y)
    (rev : ∀ {x y}, g.valid x → g.valid y → g.gap x y = 0 → sig y ≤ sig x)
    (hu : g.valid u)
    (bars : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 ((S+1)*H),
      g.valid (bar s t) ∧ sig (bar s t) = Q.strip 0 t (F.gt s)) :
    Q.Sends (F.scale H) (sig u) := by
  apply h.sends hS.le hH.le Q (by simpa only [mul_zero, mul_comm H S] using hF.scale hH.le)
    sig g.valid (fun hx hy => ⟨g.valid_inf hx hy, (inf hx hy).le⟩) rev hu
  · obtain ⟨hx, he⟩ := bars S ⟨hS.le, le_rfl⟩ 0 ⟨le_rfl, by positivity⟩
    refine le_trans ?_ (rev hu hx (h.lower ⟨hS, le_rfl⟩ ⟨le_rfl, by positivity⟩))
    rw [he]
    simpa only [shift_zero] using Q.le_strip 0 0 (F.gt S)
  · intro s hs t ht
    rw [Score.gt_scale _ hH, mul_div_cancel_right₀ _ hH.ne']
    exact bars s hs t ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
