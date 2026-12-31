module

public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
## Leg equations and Tate step convention

Shared definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF


/-- Frequency indices (powers of p), including a degenerate bottom cutoff. -/
abbrev Cut := WithBot ℤ

variable (p : ℕ) [Fact p.Prime]

def z : AinfC p := WittVector.teichmuller p (Tilt.pFlat p)

def phi (i : ℤ) : AinfC p ≃+* AinfC p := Witt.frob ^ i

/-- Equation at leg `p^i`. -/
def ξ (i : ℤ) : AinfC p := phi p i (z p) - p

/-- Canonical denominator for Tate at cutoff `p^i`
(all legs strictly lower than this frequency are included). -/
def δ : Cut → AinfC p :=
  WithBot.recBotCoe 1 (fun i => phi p i (WittVector.teichmuller p (Tilt.epsRoot p) - 1))

/-- The ratio of two Tate denominators (junk outside divisibility). -/
def jump (i j : Cut) : AinfC p := by
  classical
  exact if h : δ p i ∣ δ p j then h.choose else 0

@[simp] lemma δ_bot : δ p ⊥ = 1 := rfl

lemma δ_coe (i : ℤ) :
    δ p i = phi p i (WittVector.teichmuller p (Tilt.epsRoot p) - 1) := rfl

/-- Size a cutoff as positive (or zero) real. -/
def hz : Cut → ℝ := WithBot.recBotCoe 0 (fun i => (p : ℝ) ^ i)

omit [Fact p.Prime]

@[simp] lemma hz_bot : hz p ⊥ = 0 := rfl

lemma hz_coe (i : ℤ) : hz p i = (p : ℝ) ^ i := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
