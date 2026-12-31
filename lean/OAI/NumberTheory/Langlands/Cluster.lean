module

public import OAI.NumberTheory.Langlands.PhaseData.Uniform

/-!
# Matched clusters in one fundamental phase interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*}

def StepProfile.Above (x : StepProfile G) (l : ℝ) : Prop :=
  ∀ ⦃s g⦄, x s g ≠ 0 → l ≤ s

namespace PhaseData

variable (P : PhaseData G)

/-- Occupancy everywhere `b`. -/
def Full (b : ℝ) (x : StepProfile G) : Prop :=
  ∀ s r, P.fold x s r = b

/-- Raw row mass everywhere zero or `b`, supported over one period. -/
structure Veil (l b : ℝ) (x : StepProfile G) : Prop where
  nonneg : 0 ≤ b
  interval : x.support ≤ Band.Ico l (l+P.L)
  flat s r : P.raw x s r = 0 ∨ P.raw x s r = b

/-- Cross-contact at a phase shift of `j` periods, before multiplying by
`exp(s)` at the first slope. Used for `j ≠ 0` or `g ≠ h`. -/
def cross (j : ℕ) (g h : G) : ℝ :=
  if j = 0 then P.contact g h else P.L / P.e

/-- A condition holds at all matching label pairs. -/
def AtMatch (j : ℕ) (x y : StepProfile G) (F : G → G → Prop) : Prop :=
  ∀ ⦃s g h⦄, x s g ≠ 0 → y (s + j * P.L) h ≠ 0 → P.row h = (P.step ^ j) (P.row g) → F g h

/-- Two profiles on matched fundamental intervals. `j` periods from the
first to the second, common occupied part after the shift, and lower
bound on the cross contact. -/
structure Cluster (l : ℝ) (j : ℕ) (b c : ℝ) (x y : StepProfile G) : Prop where
  left : P.Veil l b x
  right : P.Veil (l + j * P.L) b y
  equal s r : P.raw x s r = P.raw y (s + j * P.L) ((P.step ^ j) r)
  nonneg : 0 ≤ c
  contact : P.AtMatch j x y (fun g h => (j = 0 ∧ g = h) ∨ c ≤ P.cross j g h)

/-- Distinct with exact contact at each match. -/
def Exact (j : ℕ) (c : ℝ) (x y : StepProfile G) : Prop :=
  P.AtMatch j x y (fun g h => (j = 0 → g ≠ h) ∧ P.cross j g h = c)

end PhaseData

end OAI.NumberTheory.Langlands
