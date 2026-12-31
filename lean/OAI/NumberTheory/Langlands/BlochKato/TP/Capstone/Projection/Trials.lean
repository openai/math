module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Cut
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Exhibition
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Picnic
import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Unveiled

/-!
Activating calibration credentials in the chosen trial.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}

lemma seasoning (marquetry : Marquetry.API K)
    {P : Marquetry.Tablet K A.S.E.R} (canvas : Marquetry.Canvas A.S p P)
    (a : Axes A.b) (d₀ : Dress e tr) :
    ∀ᶠ b in boards, ∃ V, Marquetry.Seasoned P a.J c.R.P V ∧
      ∀ w ∈ S, w ≠ arch → (yard a d₀ b).Work P w V :=
  marquetry P canvas _ (d₀.main.festivity a)

variable [PeriodRings]

lemma visibility {z : Zenith R c.χ A e} {a : Axes A.b} {d₀ : Dress e tr}
    (showcase : Mikado.Exhibit z tr a d₀) :
    ∀ᶠ b in boards, ∀ w ∈ S, w ≠ arch → Visible A.T (yard a d₀ b) w := by
  filter_upwards [showcase] with b hb w mem ne
  refine at_later (Opened A.T (yard a d₀ b) w) ?_
  filter_upwards [hb ⟨w,mem,ne⟩] with i h
  exact h.counted.unveiled h.optic


end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
