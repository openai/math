module

public import OAI.NumberTheory.Langlands.PulseScene

/-!
# Linking two Scenes

An elementary lag comparison: the lower and higher scenes have
the same coordinates after gauge, with small real linear correction,
and differ by the last turn on a specified set of exposures (plus
small perturbations).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Matrix.GeneralLinearGroup LatticeModifications Period Digit

variable {ι E κ : Type} [Fintype ι] [DecidableEq ι]
variable [Field E] [NumberField E] [IsGalois ℚ E] [Fintype κ]

namespace Sheet
variable (S : Sheet ι κ)

open Classical in
def lengthen (D : Set κ) (P : ℝ) : Sheet ι κ :=
  ⟨S.color, S.lo, fun i => if i ∈ D then S.hi i + P else S.hi i⟩

open Classical in
def mult (D : Set κ) (i : ι) : ℤ :=
  ∑ a, if a ∈ D ∧ S.color a = i then 1 else 0

end Sheet

namespace Scene

/-- Link data for a single Frobenius lag test. -/
structure IsLink (l h : Scene ι E κ) {p : Nat.Primes} (v : AbovePrime E p)
    (T δ : ℝ) (g : GL ι ℚ) (D : Set κ) : Prop where
  low : l.Good v
  high : h.Good v
  split : v.val.arFrob ℚ = 1
  lines : ∃ a, h.L.coeff * map (algebraMap _ _) g = gdiag a * l.L.coeff
  arch (x) : ‖lin (h.Λ.real * map (algebraMap _ _) g * l.Λ.real⁻¹) x - x‖ ≤ δ * ‖x‖
  away (q : ℕ) [Fact q.Prime] : q ≠ p.val →
    Same (map (algebraMap _ _) g * l.Λ.fin q) (h.Λ.fin q)
  here : h.L.Matches v (h.Λ.fin p.val) (map (algebraMap _ _) g * l.Λ.fin p.val) (l.S.mult D)
  near : h.S.Near (l.S.lengthen D (logP p.val)) δ
  band : ∀ a ∈ D, l.S.lo a ≤ l.S.hi a
  depth : ∀ a ∈ D, T ≤ logP p.val * Real.exp (l.S.hi a)

/-- There exist link data. -/
def Link (l h : Scene ι E κ) {p : Nat.Primes} (v : AbovePrime E p) (T δ : ℝ) : Prop :=
  ∃ g D, l.IsLink h v T δ g D

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
