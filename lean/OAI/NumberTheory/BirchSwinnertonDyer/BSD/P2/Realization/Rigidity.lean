module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Impl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Probe P3.Support P3.Precision
open scoped ENNReal

variable (R : Realization) [R.World]

theorem pathRigidity {Z : R.W.arch.Space} (hz : Z ≠ ⊤)
    (hs : P3.Mask.PathStable Z) {c : ℝ} (hc : 0 < c) :
    ∃ E : Set ℝ, E.Finite ∧ ∃ k C : ℝ≥0∞, k ≠ ∞ ∧ C ≠ ∞ ∧
      ∀ {m n : Type} [Finite m] [Finite n] (A : Matrix n m (End R.W.arch)),
      (∀ i j, A i j ∈ R.realSupport Eᶜ) →
      ∀ (j : m) {t : ℝ}, 0 ≤ t →
        let ρ := Real.exp (-t)
        let P := feasibleMat A j ρ + R.W.arch.ball ρ
        h P (R.W.arch.ball ρ) ≤ ENNReal.ofReal (c*t) + k * h P (Z.part + R.W.arch.ball ρ) + C := by
  exact Rigid.theorem_main R hz hs hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
