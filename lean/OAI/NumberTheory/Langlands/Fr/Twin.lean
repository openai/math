module

public import OAI.NumberTheory.Langlands.Fr.Path
public import OAI.NumberTheory.Langlands.Fr.Degree

/-!
Frame families on a fixed top and joint contact. All quantities here are
per unit rate (axes:observe).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Digit LatticeModifications.Period MeasureTheory

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

structure Inside (g : GL ι ℚ_[p]) (M : ℝ → Fr p ι) : Prop where
  step : StepOn M (slit p)
  upper (t : ℝ) : SubTo t M (fun _ => rat g)

variable (g : GL ι ℚ_[p]) (M N : ℝ → Fr p ι)

/-- Contact cost. -/
def twin (t : ℝ) : ℝ :=
  ∫ u in slit p,
    let d := t * Real.exp (-u)
    Real.exp u * (boxOut p (span d (rat g))
      (span d (M u) ⊔ span d (N u))).toReal

lemma twin_comm : twin g M N = twin g N M := by
  funext t; unfold twin; simp_rw [sup_comm]

/-- Hypotheses for axes:merge, besides activation. -/
structure Splice (K : ℝ → Fr p ι) : Prop where
  rate_join : rate g K = rate g M + rate g N
  sub_left (t) : SubTo t K M
  sub_right (t) : SubTo t K N
  orth : ∃ C, ∀ t : ℝ, 0 ≤ t → twin g M N t ≤ C

end OAI.NumberTheory.Langlands.Fr
