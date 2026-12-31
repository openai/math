module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Doubling
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.PairAcuteAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Ballroom
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal

/-!
Activating pair propagation.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

section
open Scale Marquetry
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

lemma beat (T : Zoom A.E) (Y : Yard A p I) (D : ℝ≥0) (h : (Y.q D).PairAcute) :
    Beat T Y D := by
  intro y hy i j ne
  have ok := h T (height p) (warmed p).1 (warmed p).2 y hy ⟨i,j,ne⟩
  exact ok

end

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S}

lemma beating (acute : PairAcuteAPI K) (a : Axes A.b) (d₀ : Dress e tr) :
    ∀ᶠ b in boards, ∀ᶠ D in atTop, Beat A.T (yard a d₀ b) D := by
  filter_upwards [acute _ (d₀.main.festivity a)] with b hb
  filter_upwards [hb] with D hd
  exact beat A.T (yard a d₀ b) D hd

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
