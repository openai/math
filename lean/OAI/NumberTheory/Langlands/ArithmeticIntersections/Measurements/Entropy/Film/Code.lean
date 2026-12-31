module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Payload

/-!
# Prefix and token interfaces on the way to payloads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Real (exp)

/-- The level test used to separate low inputs from coded bits. -/
def Test.Deep {O Ω : Type} [CommRing O] {P : Params O} (s : Test P Ω)
    (n : ℕ) (y : Ω → O) : Prop :=
  s.level.At (P.e*n) (s.ev y)

/-- Uniform boxes of low inputs → prefix. -/
def Prefix : Prop :=
  ∀ {O : Type} [CommRing O] (P : Params O),
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {g}, 100 ≤ g → ∀ (j : ℕ),
      let L := P.p^j
      ∀ {r : ℕ}, 0 < r → ∀ {a b : ℝ}, 0 < a → 0 < b →
      ∀ (n : ℕ) {Ω : Type} (R : Rig P Ω) (x : Fin L → Ω → O),
      (∀ i w, P.box.InBox (P.p^n) (x i w)) →
      Build R.machine (L * exp (-g)/2)
        (fun y => P.box.Bound y ((P.p:ℝ)^(L*n) * exp (C*L*g)))
        (fun y s Q =>
          (∀ i, s.Low r a b g (x i)) →
          s.Good y ∧ s.Tagged ((↑(L*r):ℝ)*a) ((↑(L*r):ℝ)*b) (L*r) y ∧
          (s.Deep (L*n) y → ∀ i, s.Quiet (x i)) ∧
          ((∀ i, s.Quiet (x i)) → s.Quiet y ∧ Q))

/-- Token: one bit with noisy readings → bounded high-tag lift of that bit
times 2^k modulo quiet. -/
def Token : Prop :=
  ∀ {O : Type} [CommRing O] (P : Params O),
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {g}, 100 ≤ g → ∀ {D : ℕ}, C*g ≤ D →
    ∀ {m : ℕ}, 0 < m → ∃ k : ℕ,
      ∀ {a b : ℝ}, 0 < a → a < b → b ≤ 1.85*a →
      ∀ {Ω : Type} (R : Rig P Ω) (u : Pin Ω O),
      Build R.machine (exp (-g))
        (fun y => P.box.Bound y (C*2^k))
        (fun y s Q =>
          s.Ready a D u →
          s.Good y ∧ s.Tagged (m*a) (m*b) m y ∧
          s.Quiet (y - 2^k*u.bit) ∧ (s.Quiet u.bit → Q))

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
