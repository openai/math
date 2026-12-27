module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shadows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof.ThinFinal


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- One-cell approximation, in raw units. The seam covers an anchor
of almost the raw mass, against a sufficiently thin tick at a sufficiently
high level. -/
theorem Profile.Smooth.thin {p : Profile} (hp : p.Smooth) (hn : 0 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (R : ℝ) (δ : ℝ), 0 < δ ∧ 0 < R ∧
      ∀ y : Tick, F ≤ y.cell.F → y.Thin δ →
      ∃ A : Pole, 0 ≤ A ∧ p.Covers A y.pole ∧ A.width = (p.mu - ε)⁺ ∧
        ∀ u, A (.inr u) ≠ 0 → |u.t - y.cell.mid| ≤ R := by
  exact ThinProof.smooth_thin hp hn hε

/-- Runs of thin ticks may be placed as far forward as desired. -/
theorem TickRun.exists_thin_after (F : Level) {δ : ℝ} (hδ : 0 < δ)
    (T : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ r : TickRun, r.pole.width = m ∧ r.pole.After T ∧
      ∀ i, (r.tick i).cell.F = F ∧ (r.tick i).Thin δ := by
  exact ThinProof.thin_after F hδ T hm

variable {I J K : Type} [Finite J] [Finite K]

theorem exists_shadowRuns_controlled {u : I → ℝ} {p : I → K → Seam}
    {ε T : I → ℝ} {M : I → J → ℝ}
    (hn : ∀ i k, 0 ≤ p i k) (hp : ∀ k, Controlled u (fun i => p i k))
    (he : ∀ i, 0 < ε i) (hε : ExpLin u (fun i => (ε i)⁻¹))
    (hT : ExpLin u T) (hM : ∀ j, ExpLin u (fun i => M i j)) :
    ∃ s : ∀ i, ShadowRuns (p i) (ε i) (T i) (M i),
      ShadowRuns.WithControl u s := by
  exact ThinProof.shadow_all hn hp he hε hT hM

theorem Profile.Triangle.thin {p q r : Profile} (h : p.Triangle q r)
    (hp : p.Compact) (hq : q.Compact)
    (hr : Continuous (r : TimeAxis → ℝ)) :
    ∃ s : Seam, 0 ≤ s ∧ s.Compact ∧
      ∀ ε : ℝ, 0 < ε → ∃ (F : Level) (δ : ℝ), 0 < δ ∧
      ∀ x : Tick, F ≤ x.cell.F → x.Thin δ →
      ∃ J K : Pole, 0 ≤ J ∧ 0 ≤ K ∧ p.Side x.pole J ∧ q.Side x.pole K ∧
        (r + ε • s.toProfile).Covers J K := by
  exact ThinProof.triangle_thin h hp hq hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
