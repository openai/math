module

public import OAI.NumberTheory.BSD.C04.Down.Core
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C04

open HeckeWeil.AR MeasureTheory

variable {α : Type}

/-- Cost integrated on strict levels. For decreasing scores and finite costs. -/
def levelCost (cost : LowerSet (Age α) → WithTop ℝ) (f : Age α → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), (cost (Age.above f t)).untopD 0

namespace DownRep

variable [Fintype α] {h : ℝ} {a : α → ℝ} {L : Type*} [RankLat L]

def CostBound (D : DownRep h a L) (ht : L → WithTop ℝ)
    (bd : ℝ → (α → ℝ) → ℝ) : Prop :=
  ∀ u d, u ∈ Set.Ioc 0 h → (∀ i, d i ∈ Set.Ioc 0 (a i)) →
    ∀ s : LowerSet (Age α),
      (∀ x ∈ s, x ∈ ageBox h a → x.1 < u ∧ ∀ i, x.2 i < d i) →
      ht (D.cut s) ≤ ↑(len (D.cut s) * bd u d)

def CostAdd (D : DownRep h a L) (ht : L → WithTop ℝ) (boxRank w : ℝ)
    (T : (Age α → ℝ) → (Age α → ℝ) → ℝ → ℝ) : Prop :=
  ∀ f g δ,
    Continuous f → Antitone f → 0 ≤ f →
    Continuous g → Antitone g → 0 ≤ g →
    0 < δ → T f g δ ≤ w →
    levelCost (ht ∘ D.cut) f + levelCost (ht ∘ D.cut) g ≤
      levelCost (ht ∘ D.cut) (f+g) + δ * boxRank

end DownRep

end OAI.NumberTheory.BSD.C04
