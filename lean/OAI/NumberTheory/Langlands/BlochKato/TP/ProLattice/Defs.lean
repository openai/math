module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-! # Pro-lattice data -/

@[expose] public section

noncomputable section
open Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Abstract quantitative input for the archimedean tangent construction.

Intended model: inverse limit of finite-modulus pulses on a fixed rectangle.
We need no compactness of the balls. Below radius 1 everything is junk.
The entropy-volume parameter `v` is allowed to include fixed constants.
-/
structure ProLattice (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] where
  stone : E.Stone X
  ball : ℝ → Set X
  C : ℕ
  two_le : 2 ≤ C
  v : ℝ
  v_nn : 0 ≤ v
  stable {r : ℝ} : 1 ≤ r → E.Stable (ball r)
  zero_mem {r : ℝ} : 1 ≤ r → (0 : X) ∈ ball r
  mono {r s} : 1 ≤ r → r ≤ s → ball r ⊆ ball s
  neg {r : ℝ} {x : X} : 1 ≤ r → x ∈ ball r → -x ∈ ball (C*r)
  sum {r : ℝ} {k : ℕ} : 1 ≤ r → 0 < k → ∀ {x : Fin k → X},
    (∀ i, x i ∈ ball r) → (∑ i, x i) ∈ ball (C*(k*r))
  div {r : ℝ} {n : ℕ} {x : X} : 1 ≤ r → 0 < n → n • x ∈ ball (n*r) → x ∈ ball (C*r)
  detect {r : ℝ} {n : ℕ} {x : X} : 1 ≤ r → C*r < n → n • x ∈ ball r → x = 0

  cover {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 1 ≤ r ∧ E.h univ {x | ∃ y, x - n • y ∈ ball r} ≤ .ofReal c
  dyadic (k : ℕ) {H : ℝ} (hH : 2 ≤ H) :
    E.h univ {x | ∃ y, x - (2^k : ℕ) • y ∈ ball (H^C * 2^k)} ≤ .ofReal (v/H)
  finite {n : ℕ} : 0 < n → E.h univ {x : X | ∃ y, x = n • y} ≠ ⊤

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

/-- One scale of a modulus for a pro-lattice map. -/
def Bound (A : ProLattice E X) (B : ProLattice E Y) (f : X →ₗ[E.R] Y) (K c : ℝ) : Prop :=
  ∀ r : ℝ, 1 ≤ r → E.h (A.ball r) (f ⁻¹' B.ball (K*r)) ≤ .ofReal c

/-- Lipschitz at cost. -/
def Lip (A : ProLattice E X) (B : ProLattice E Y) (f : X →ₗ[E.R] Y) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ K : ℝ, 1 ≤ K ∧ A.Bound B f K c

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
