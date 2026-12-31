module

public import OAI.NumberTheory.Langlands.FinLaw.Map
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shannon entropy on finite laws

Natural logarithms throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {α β γ : Type*}

/-- Information content (surprisal) at an atom.
Values off support are junk (zero). -/
def info (p : FinLaw α) (x : α) : ℝ :=
  -Real.log (p x)

/-- Shannon entropy of a finite law. -/
def shannon (p : FinLaw α) : ℝ :=
  p.expect p.info

/-- Entropy of `X` under `p`. -/
def entropy (p : FinLaw α) (X : α → β) : ℝ :=
  (p.map X).shannon

/-- Conditional entropy of `X` given `Y`. -/
def condEntropy (p : FinLaw α) (X : α → β) (Y : α → γ) : ℝ :=
  p.entropy (fun x => (X x, Y x)) - p.entropy Y

/-- Mutual information. -/
def mutualInfo (p : FinLaw α) (X : α → β) (Y : α → γ) : ℝ :=
  p.entropy X + p.entropy Y - p.entropy (fun x => (X x, Y x))

end OAI.NumberTheory.Langlands.FinLaw
