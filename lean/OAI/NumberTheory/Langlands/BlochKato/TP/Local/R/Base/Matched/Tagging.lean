module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Action

/-!
# Hypothesis on tag support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


def Matched : Prop :=
  ∀ (a : Angle) {e : Seam K} {l h b}, e.Sash l h b →
    ∀ {F σ}, e.MonoHue F σ →
    ∀ r s, (∀ v, label p F r s v ≠ σ) →
    ∀ {n k d}, (B.F n).Guard k (a.cut e) →
    ∀ (sx : (B.F n).Seen (B.tick a.x) k d) (sy : (B.F n).Seen (B.tick a.y) k d),
      (B.g.lit n a.x).act sx (badge p F r).ind *
        (B.g.lit n a.y).act sy (badge p F s).ind = 0

variable {B}

lemma Matched.tag (hB : B.Matched) {l h b} (he : e.Sash l h b)
    {F σ} (hue : e.MonoHue F σ)
    {r s} (no : ∀ v, label p F r s v ≠ σ) (n d) (ht : 0 ≤ t) :
    B.act a he.fray n d ht (Duet.tag p F r s) = 0 := by
  rw [Duet.tag, Duet.box, map_mul, act_L, act_R]
  exact hB a he hue r s no
    ((B.F n).guard_mem (by simp [cuts]) (seam_nonneg he.nonneg)) _ _

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
