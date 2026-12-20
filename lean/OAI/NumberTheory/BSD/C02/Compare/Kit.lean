module

public import OAI.NumberTheory.BSD.C02.Compare.Comb
public import OAI.NumberTheory.BSD.C02.Time

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter

/-- Polynomial row size in the t parameter, eventually in n. -/
def Slim (A : Row Time) : Prop :=
  ∀ᶠ n in divF, ∃ k : ℕ, ∀ᶠ t in divF, (Fintype.card (A ⟨n, t⟩) : ℝ) ≤ (t : ℝ) ^ k

/-- A family of integrally unimodular scored columns. -/
abbrev Reed (A : Row Time) := (t : Time) → Comb ℤ (A t)

namespace Reed

variable {A B : Row Time}

abbrev col (m : Reed A) : Row Time := fun t => (m t).col

def diag (A : Row Time) (f : (t : Time) → A t → ℝ) : Reed A :=
  fun t => .diag _ _ (f t)

def const {D : Slot} (b : Comb ℤ D) : Reed (fun _ => D) := fun _ => b

def shift (m : Reed A) (r : ℝ) : Reed A := fun t => (m t).shift r

def dilate (m : Reed A) (r : ℝ) : Reed A := fun t => (m t).dilate r

def reix (m : Reed A) (e : Row.Iso A B) : Reed B := fun t => (m t).reix (e t)

def prod (m : Reed A) (p : Reed B) : Reed (A * B) := fun t => (m t).prod (p t)

def sum (m : Reed A) (p : Reed B) : Reed (A + B) := fun t => (m t).sum (p t)

/-- Test/free reed. -/
structure Neat (m : Reed A) : Prop where
  slim : Slim A
  scores : ∃ b : ℝ, ∀ t i, |(m t).score i| ≤ b
  entries : ∀ᶠ n in divF, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in divF, ∀ i j,
    |((m ⟨n, t⟩).mat i j : ℝ)| ≤ Real.exp (ε * t) ∧
    |((m ⟨n, t⟩).inv j i : ℝ)| ≤ Real.exp (ε * t)

end Reed
end OAI.NumberTheory.BSD.C02
