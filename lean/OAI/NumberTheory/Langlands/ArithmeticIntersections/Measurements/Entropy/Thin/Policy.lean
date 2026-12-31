module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.API

/-!
# A stake is the reward to cover: comparison target minus total price and fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

variable {I : Type}

/-- One task per bin of each request. -/
abbrev Tasks (r : I → Request) := Σ i, (r i).idx

abbrev Signals (r : I → Request) (X : Type) := ∀ i, Signal (r i) X

variable [VerticalSystem] {V : Venue}
    {r : I → Request} {E : Finset Nat.Primes}

structure Contest (V : Venue) (E : Finset Nat.Primes) (r : I → Request) where
  valid i : (r i).Valid E
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  x : Signals r X
  P : ℝ → V.B.Pack X
  Q : ℝ → V.B.Pack X
  Δ : ℝ
  fee : ℝ
  tol : Tolerates V.B V.ap x P Δ
  link : V.M.Link E P Q (extensions V.B V.ap x) Δ fee
  f : ∀ p, V.B.sample p → ℝ
  bounded : ∀ p ∈ E, HasBound (f p)
  dominates : ∀ p ∈ E, ∀ i, (read V.B V.ap x Q 1 p i).price ≤ f p i
  p : Nat.Primes
  mem : p ∈ E
  z : ℝ
  pos : 0 < z
  τ : ℝ
  mass : 0 < (V.B.mean p).mass {i | τ ≤ (read V.B V.ap x P z p i).price}

attribute [instance] Contest.finite Contest.nonempty

namespace Contest

variable (g : Contest V E r)

def stake : ℝ := E.card / g.z * g.τ - (∑ p ∈ E, V.B.mean p (g.f p)) - g.fee
end Contest

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
