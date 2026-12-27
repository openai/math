module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic

/-!
# Convenient single-valued invariants

Use for an abelian variety over a number field. `Independence` here
pins these functions: they return the same as using any data in the
specification in `Arithmetic`. Existence of data, nonzero/positive
and other well-definedness properties can also be seen in `Footing`
there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

variable {K : Type} [Field K]

namespace Points

variable (A : Points K)

/-- Dimension, by the Lie algebra. -/
def dim : ℕ := Classical.epsilon fun d => Nonempty (A.LieBasis d)

/-- Torsion count for (the rational points of) the dual. -/
def dualTorsion : ℕ :=
  Classical.epsilon fun t => ∃ D : Dual A, torsionOrder D.D = t

variable [NumberField K]

/-- The Euler product as specified by H¹. -/
def euler : EulerProduct K := Classical.epsilon (IsEuler A)

/-- The period (global: includes the discriminant normalization). -/
def period : ℝ :=
  Classical.epsilon fun r => ∃ x : Arithmetic A, x.Y.period = r

def regulator : ℝ :=
  Classical.epsilon fun r => ∃ x : Arithmetic A, x.Z.regulator = r

def tamagawa (v : FinitePrime K) : ℕ :=
  Classical.epsilon fun n => ∃ x : Arithmetic A, x.Y.tamagawa v = n

def shaOrder : ℕ :=
  Classical.epsilon fun n => ∃ C : Completions K, Nat.card (Sha A C) = n

/-- BSD arithmetic constant. -/
def B : ℝ :=
  A.period * A.regulator * A.shaOrder /
    ((torsionOrder A.rational : ℝ) * A.dualTorsion) *
    ∏ᶠ v, (A.tamagawa v : ℝ)

end Points

variable [NumberField K]

structure Stable (A : Points K) : Prop where
  dim {d : ℕ} : A.LieBasis d → d = A.dim
  dualTorsion (D : Dual A) : torsionOrder D.D = A.dualTorsion
  euler (D) : IsEuler A D ↔ D = A.euler
  period {d : ℕ} {C} {b : A.LieBasis d} (Y : LocalData C b) :
    Y.period = A.period
  regulator {C} {D : Dual A} (Z : HeightData C D) :
    Z.regulator = A.regulator
  tamagawa (v : FinitePrime K) (L : FiniteLocal v)
      (N : Neron (integers L.F) (A.over L.F)) (m : N.special.Model) :
    Nat.card m.ComponentPoints = A.tamagawa v
  shaOrder (C : Completions K) : Nat.card (Sha A C) = A.shaOrder
  B (x : Arithmetic A) : x.B = A.B

/-- Independence from auxiliary choices, term by term. -/
def Independence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : Points K), A.IsAV → Stable A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
