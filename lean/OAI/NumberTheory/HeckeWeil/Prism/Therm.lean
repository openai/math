module

public import OAI.NumberTheory.HeckeWeil.T.Generator

@[expose] public noncomputable section

open Real MeasureTheory

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

/-- Limiting density β*. -/
def starBeta (r : ℝ) : ℝ := 1 / (π * r ^ 4)

/-- Radial density β. -/
def fullBeta (r : ℝ) : ℝ :=
  cosh (r / 2) / (8 * π * r * sinh (r / 2) ^ 3)

/-- Radial density β_q. Value zero at zero. q=0 denotes the full version. -/
def beta (q : ℕ) (r : ℝ) : ℝ :=
  fullBeta r - (q : ℝ) ^ 4 * fullBeta ((q : ℝ) * r)

@[simp] lemma beta_unlimited (r : ℝ) : beta 0 r = fullBeta r := by simp [beta]

@[simp] lemma beta_zero (q : ℕ) : beta q 0 = 0 := by simp [beta, fullBeta]

/-- Density on momentum space. -/
def betaSite (q : ℕ) (v : Site) : ℝ := beta q ‖v‖

/-- Bose measure. -/
def bose (q : ℕ) : Measure Site :=
  volume.withDensity (fun v => ENNReal.ofReal (betaSite q v))

/-- Occupation range. -/
def Occ (q n : ℕ) : Prop := q = 0 ∨ n < q

/-- One-mode partition function (finite if q ≠ 0 or δ>0). -/
def partition (q : ℕ) (δ : ℝ) : ℝ :=
  ∑' n : {n // Occ q n}, exp (-δ * n.val)

/-- One-mode mean occupation. -/
def occMean (q : ℕ) (δ : ℝ) : ℝ :=
  (∑' n : {n // Occ q n}, n.val * exp (-δ * n.val)) / partition q δ

/-- One-mode variance. -/
def occVar (q : ℕ) (δ : ℝ) : ℝ :=
  (∑' n : {n // Occ q n}, (n.val - occMean q δ) ^ 2 * exp (-δ * n.val)) / partition q δ

end OAI.NumberTheory.HeckeWeil.Prism
