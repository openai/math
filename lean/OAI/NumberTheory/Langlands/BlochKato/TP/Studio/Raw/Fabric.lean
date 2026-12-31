module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Paint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hyper

/-!
# The fabric of a batch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw

open scoped ENNReal
open Filter Scale
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

variable (U : Raw P b T)

abbrev base (n : ℕ) : Fabric (E n).R (Paint K) :=
  P.paint b (U.X n)

variable (I : ℕ → Type)

/-- The fabric of a batch. This is the direct Lens construction on the raw
hyper family, not itself transferred from base fabrics. -/
abbrev F : Fabric T.target.R (HD I K) :=
  (P.hbar I b).paint U.w (hyperScore I K)

lemma dye : (P.hbar I b).Dye U.w (U.F I) (hyperScore I K)
    (Lens.T T.target.R (U.ambient I)).id :=
  Bar.dye_paint _ (P.hyperScore_loud I b)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw
