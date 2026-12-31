module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fold
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Basic

/-!
# Dust from the raw batch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw

open Scale

@[instance_reducible] def crew (U : Raw P b T) (I : ℕ → Type) :
    (U.F I).Collective HZ where
  act := U.spindle I
  parent := U.fold I U.full
  elig p := ∃ g : Grid.Gauge U.system, g.RectRule ∧ U.fold I g = p

theorem elig_fold {g : Grid.Gauge U.system} (hg : g.RectRule) :
    (U.crew I).elig (U.fold I g) :=
  ⟨g, hg, rfl⟩

@[instance_reducible] def dust (U : Raw P b T) (I : ℕ → Type) (g : HR → Grid.Gauge U.system) :
    Scale.Dust (U.F I) where
  toCollective := U.crew I
  b r := U.fold I (g r)

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
