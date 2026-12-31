module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array

/-!
# Wide-market extension

Sensor comparison in the perturbative market form, for more general sensors
and gauges.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

variable {N L : Type} [VerticalSystem] [Nontrivial N] [Finite L]

namespace Wide

namespace Cluster

variable (r : Cluster N L) (B : Samples N)

/-- Supporting data at scale `t` with unscaled perturbation. -/
def shiftAt (t : ℝ) (z : r.Param) :=
  r.readAt B t (t * r.c) (t • r.s + z.1) z.2

lemma shiftAt_zero (t) : r.shiftAt B t 0 = r.grow B t := by simp [shiftAt,grow]
lemma shiftAt_one (z) : r.shiftAt B 1 z = r.support B z := by simp [shiftAt,support]

/-- Measured data balanced at supporting scale `t`. -/
structure BalancedAt (t : ℝ) (E : Finset Nat.Primes) (v : r.Move) : Prop where
  nonneg : ∀ p ∈ E, 0 ≤ v.γ p
  scale : ∑ p ∈ E, v.γ p = E.card * t
  center : ∑ p ∈ E, v.c p = E.card * (t * r.c)
  score : ∀ i, ∑ p ∈ E, v.s p i = E.card * (t * r.s i)

omit [VerticalSystem] [Nontrivial N] [Finite L] in
lemma Balanced.at_one {E} {v} (h : r.Balanced E v) : r.BalancedAt 1 E v where
  nonneg := h.nonneg
  scale := by rw [mul_one,h.scale]
  center := by rw [one_mul,h.center]
  score i := by rw [one_mul,h.score]

end Cluster

namespace Batch

variable (b : Batch N L) (B : Samples N)

def shiftAt (bg : B.Pack L) (t : ℝ) (z : b.Param) :=
  bg * ∏ g, (b.r g).shiftAt B t (z g)

lemma shiftAt_zero (bg : ℝ → B.Pack L) (t) : b.shiftAt B (bg t) t 0 = b.grow B bg t := by
  simp [shiftAt, grow, Cluster.shiftAt_zero]

lemma shiftAt_one (bg z) : b.shiftAt B bg 1 z = b.support B bg z := by
  simp [shiftAt,support,Cluster.shiftAt_one]

abbrev BalancedAt (t : ℝ) (E) (v : b.Moves) :=
  ∀ g, (b.r g).BalancedAt t E (v g)

abbrev Weights (d : b.Param) := ∀ g, (b.r g).Weights (d g)

/-- Statistical budget criterion (as used in N). `enhanced` denotes the
scale-one supporting background augmented by the specified extra records;
`err` bounds their cost. We use gauges at measured scale 1 on E. -/
def Budget (enhanced : B.Pack L) (E : Finset Nat.Primes) (err fee : ℝ) : Prop :=
  let prices := b.price B enhanced
  let v : b.Moves := fun g => ⟨1, fun _ => (b.r g).c, fun _ => (b.r g).s⟩
  ∀ d, b.Weights d →
    (∀ z : b.Param, (∀ g, (z g).2 = 0) → prices 0 + b.pair d z ≤ prices z + err) →
    ∀ ε : ℝ, 0 < ε → ∃ c, b.Pays E v d c ∧ ∑ g, c g ≤ fee + ε

end Batch

end Wide

namespace Market

open Wide

/-- Wide extension of a market (can be used alongside the market law). -/
structure Widen {B : Samples N} (M : Market B) : Prop where
  dil {L : Type} [Finite L] {r : Cluster N L} : r.Valid → M.Dil (r.grow B)
  compare {L : Type} [Finite L] {r : Cluster N L} {E t v d c} :
    r.Valid → 0 < t → r.BalancedAt t E v → r.Weights d → r.Pays E v d c →
      ∀ ε : ℝ, 0 < ε → ∃ z, M.Compare E
        (fun δ => r.shiftAt B t (δ • z)) (r.measure B v) (c + r.pair d z + ε)

end Market

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
