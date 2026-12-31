module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene

/-!
# Amplifying a comparison

We recover an amplified read (with one auxiliary through-wire) from a
small sum, with each term cheap *after restoring its proper scores*.
The recovery can depend on any reference tag. The changes in score must sum
along a string of observations in a fixed finite tag format.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

variable (c : LocalScene p N)

/-- Sum bound in front of a cash background. -/
def Allowance (W : Finset (Book N)) (C : ℝ) [Finite L] (cash : Probe c.D.data L) : Prop :=
  ∀ (J : Type) [Finite J] {A B : Bundle c.s} {T : Tag N}
    (f : J → Entries (QpBar p) L A B T),
    A.grade = B.grade → A.On W → B.On W → T.fmt.On W →
    (∀ j, Valid c.budget _ _ _ (f j)) →
    (cash * c.reader.read A B T (fun l t i b a => ∑ᶠ j, f j l t i b a)).price ≤
      (⨆ j, (cash * c.reader.read A B T (f j)).price) + ↑(C * Real.log (Nat.card J))

/-- One primitive of a recovery sum can be read at normalized price
`≤ limit`, adjusting from its preferred scoring to target scoring by
the reference tag. The correction along other tags uses their histories. -/
def Modest [Finite L] {T : Tag N} {A B : Bundle c.s}
    (T₀ : Tag N) {n : ℕ} (see : Fin n → T.Val → T₀.Val)
    (refTag : T.Val) (cash : Probe c.D.data L) (limit : ℝ)
    (f : Entries (QpBar p) L A B T) : Prop :=
  Valid c.budget _ _ _ f ∧
    ∃ (v : T.Val → ℝ) (ok : T.fmt.LocalSum v) (ν : T₀.Val → ℝ),
      T₀.fmt.LocalSum ν ∧
      (∀ t, v t - T.score t = ∑ j, ν (see j t)) ∧
      (cash * c.reader.read A B { T with score := v, ok := ok } f).price ≤
        ↑(limit + (v refTag - T.score refTag))

open Classical in
/-- Recover the given amount `goal` by a small sum with charge bounds.
This puts all the needed finiteness / uniformity in parameters. The
history strings `see` enable the use of `Modest`. -/
def Recovery (W : Finset (Book N)) (T₀ : Tag N)
    (wire : Space c.s) (s t C : ℝ)
    (n : ℕ) (goal : EReal) (maxTerms : ℕ) (limit : ℝ) : Prop :=
  ∃ (L : Type) (_ : Finite L) (A B : Bundle c.s) (T : Tag N)
    (see : Fin n → T.Val → T₀.Val)
    (cash : Probe c.D.data L) (f : Entries (QpBar p) L A B T),
    A.On W ∧ B.On W ∧ T.fmt.On W ∧
    (∀ j x a b, T.fmt.eqAt x a b → T₀.fmt.eqAt x (see j a) (see j b)) ∧
    Allowance c W C cash ∧ Valid c.budget _ _ _ f ∧
    (cash * c.reader.read A B T f).price = goal ∧
    ∀ refTag : T.Val, ∃ (J : Type) (_ : Finite J)
      (g : J → Entries (QpBar p) L (A ⊗ᵦ .leaf wire s) (B ⊗ᵦ .leaf wire t) T),
      Nat.card J ≤ maxTerms ∧
      (∀ j, Modest c T₀ see refTag cash limit (g j)) ∧
      ∀ l u, ∀ᶠ i in c.s.U, ∀ b y a x,
        (∑ᶠ j, g j l u i (b,y) (a,x)) =
          if y = x then f l u i b a else 0

class Amir : Prop where
  amplifier {p : ℕ} [Fact p.Prime] {N : Type} (c : LocalScene p N)
    {W : Finset (Book N)} {T₀ : Tag N} {wire : Space c.s} {s t C D : ℝ}
    (fst : (0,s) ∈ W) (snd : (0,t) ∈ W) (hlt : s < t)
    (grade : wire.grade = 1)
    (rank : ∀ᶠ i in c.s.U, c.frame.k i ≤ Nat.card (wire.basis i))
    {a : EReal} {bound : ℝ} {coef : ℕ}
    (amp : ∀ n : ℕ, 0 < n →
      Recovery c W T₀ wire s t C n (n • a) (n * coef) (n * bound + D)) :
    a ≤ bound

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
