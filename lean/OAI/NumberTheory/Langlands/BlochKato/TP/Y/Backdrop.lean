module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.HeroAPI.Hero
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Podium
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch

/-!
# Hypotheses for the remaining bridge estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

omit [Quartic] [Package] in
theorem yard_of_ready (h : Launch.Ready R χ w W) :
    Yard W R.catalog (R.mix χ) :=
  ⟨h.slot,weight_null,fun _ => h.sound.wt_nonneg _⟩

structure Scene : Prop extends Launch.Ready R χ w W where
  assembly : Assembly R χ w W
  mark : Light.MarkAPI R

theorem Scene.yard {R W} (s : Scene (K := K) (χ := χ) (w := w) R W) :
    Yard W R.catalog (R.mix χ) :=
  yard_of_ready R W s.toReady

variable [ActorLaws]

def Span : Prop :=
  ∃ c : ℕ → ℕ, (∀ n, 0 < c n) ∧
    ∀ {M z : ℕ} [NeZero M] (car : Carol W M z) (ι : Type) [Fintype ι],
      (podium R W z M).Bridges ι (c (Fintype.card ι)) car.Z

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
