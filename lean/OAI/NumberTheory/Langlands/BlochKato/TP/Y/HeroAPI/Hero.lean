module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Mark

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Assembly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid

/-!
# Finite Y payload principle

TP Y. For the same Ready world, first supply the catalyst input (blank
passive bids). Then modulo the ward/assembly package, supply Y moves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Cap
variable [Division] [TorsionData] [Code.Phases] [Quartic] [Package]

def HeroAPI : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {d : Type} [Fintype d],
  ∀ (R : Rates K) [R.Valid] (χ : Chime K d) (w : Widths)
    (W : World (Chart.little K) w χ.weight),
  Light.MarkAPI R → Launch.Ready R χ w W →
    (∃ C, ∀ M : ℕ, ∀ [NeZero M], CatalystInput (Chart.little K) w W.B W.E M C) ∧
    (Assembly R χ w W → Fuse (W.B.cadre W.E w) (W.B.dye W.E w) χ R)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
