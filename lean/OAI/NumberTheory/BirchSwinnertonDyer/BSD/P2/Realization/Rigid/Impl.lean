module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Pure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Feasible.Feasible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess

/-!
# Application to matrix tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol
open scoped ENNReal
variable (R : Realization)
open P3.Support P3.Precision
variable [R.World]

theorem theorem_main {Z : R.W.arch.Space} (hz : Z ≠ ⊤)
    (hs : P3.Mask.PathStable Z) {c : ℝ} (hc : 0 < c) :
    ∃ E : Set ℝ, E.Finite ∧ ∃ k C : ℝ≥0∞, k ≠ ∞ ∧ C ≠ ∞ ∧
      ∀ {m n : Type} [Finite m] [Finite n] (A : Matrix n m (End R.W.arch)),
      (∀ i j, A i j ∈ R.realSupport Eᶜ) →
      ∀ (j : m) {t : ℝ}, 0 ≤ t →
        let ρ := Real.exp (-t)
        let P := feasibleMat A j ρ + R.W.arch.ball ρ
        h P (R.W.arch.ball ρ) ≤ ENNReal.ofReal (c*t) + k * h P (Z.part + R.W.arch.ball ρ) + C := by
  obtain ⟨E,f,k,C,hk,hC,h⟩ := rigid hz hs hc
  refine ⟨E,f,k,C,hk,hC,?_⟩
  intro m n _ _ A a j t ht
  refine h ht ⟨Feasible.test A j _ ?_ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith)), Feasible.fixed A j _ a⟩
  intro i l
  rw [Contract.eq_realSupport] at a
  exact R.program.real_paint (a i l)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
