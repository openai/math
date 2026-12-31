module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples

/-!
# Regulatory layer for the sensor comparison

Internal interface. `Safe` stands for an explicit control on generic price.
An account `A` specifies the primes to be measured and the scale factor `A.t`
from supporting positions to the average measuring position.
`draw A y` is what can be grown on the support side from `y` on the measured
side. To prove the sensor comparison, we will interpolate using `Blend` in a
single sample at a time.

Also used on the input side of the comparison: predicates
`Background`, `Link` sufficient for compatibility.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

variable {N : Type}

structure Account where
  E : Finset Nat.Primes
  t : ℝ
  ne : E.Nonempty
  pos : 0 < t

namespace Account

variable (A : Account)

def rate : ℝ := A.t * A.E.card

theorem card_pos : 0 < (A.E.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr A.ne)

theorem rate_pos : 0 < A.rate := mul_pos A.pos A.card_pos

def standard {E : Finset Nat.Primes} (h : E.Nonempty) : Account :=
  ⟨E, 1, h, zero_lt_one⟩

@[simp] theorem standard_E {E} (h : Finset.Nonempty E) : (standard h).E = E := rfl
@[simp] theorem standard_t {E} (h : Finset.Nonempty E) : (standard h).t = 1 := rfl
@[simp] theorem standard_rate {E} (h : Finset.Nonempty E) : (standard h).rate = E.card :=
  one_mul _

end Account

structure Regulator (B : Samples N) where
  Safe {L : Type} [Finite L] : B.Pack L → Prop
  draw {L : Type} [Finite L] : Account → B.Pack L → B.Pack L

namespace Regulator

variable {B : Samples N}

class Law (R : Regulator B) : Prop where
  safe_lt_top {L} [Finite L] {x : B.Pack L} :
    R.Safe x → B.price x < ⊤
  safe_mono {L} [Finite L] {x y : B.Pack L} :
    R.Safe x → y ≤ x → R.Safe y
  safe_one {L} [Finite L] : R.Safe (1 : B.Pack L)
  safe_mul {L} [Finite L] {x y : B.Pack L} :
    R.Safe x → R.Safe y → R.Safe (x * y)
  safe_pull {L K} [Finite L] [Finite K] {x : B.Pack L} :
    R.Safe x → ∀ f : K → L, R.Safe (B.pull f x)
  safe_push {L K} [Finite L] [Finite K] {x : B.Pack L} :
    R.Safe x → ∀ f : L → K, R.Safe (B.push f x)
  safe_vert {L} [Finite L] {x : B.Pack L} :
    R.Safe x → ∀ v, R.Safe (B.vert v x)
  safe_shift {L} [Finite L] {x : B.Pack L} :
    R.Safe x → ∀ c : ℝ, R.Safe (B.shift x c)
  safe_score {L K} [Finite L] [Finite K] (b : Book N) (f : L → K) (s : K → ℝ) :
    R.Safe (B.score b f s)

  draw_bound {L} [Finite L] (A : Account) (x : B.Pack L) :
    (A.rate : EReal) * B.price (R.draw A x) ≤ ∑ p ∈ A.E, B.av p x
  draw_mono {L} [Finite L] (A : Account) {x y : B.Pack L} :
    (∀ p ∈ A.E, x p ≤ y p) → R.draw A x ≤ R.draw A y
  draw_one {L} [Finite L] (A) :
    1 ≤ R.draw A (1 : B.Pack L)
  draw_mul {L} [Finite L] (A) (x y : B.Pack L) :
    R.draw A x * R.draw A y ≤ R.draw A (x * y)
  draw_pull {L K} [Finite L] [Finite K] (A) (f : K → L) (x) :
    B.pull f (R.draw A x) ≤ R.draw A (B.pull f x)
  draw_push {L K} [Finite L] [Finite K] (A) (f : L → K) (x) :
    B.push f (R.draw A x) ≤ R.draw A (B.push f x)
  draw_vert {L} [Finite L] (A : Account) (x : B.Pack L) (u) (v : Nat.Primes → ℝ) :
    ∑ p ∈ A.E, v p = A.rate * u →
    B.vert u (R.draw A x) ≤ R.draw A (B.mix fun p => B.vert (v p) x)
  draw_shift {L} [Finite L] (A : Account) (x : B.Pack L) (c : ℝ) (d : Nat.Primes → ℝ) :
    ∑ p ∈ A.E, d p = A.rate * c →
    B.shift (R.draw A x) c ≤ R.draw A (B.mix fun p => B.shift x (d p))
  draw_score {L K} [Finite L] [Finite K] (A : Account)
      (a : Apt N) (u : Plane) (v : Nat.Primes → Plane)
      (f : L → K) (s : K → ℝ) (t : Nat.Primes → K → ℝ) :
    ∑ p ∈ A.E, v p = A.rate • u →
    (∀ k, ∑ p ∈ A.E, t p k = A.rate * s k) →
    B.score (a.site u) f s ≤ R.draw A (B.mix fun p => B.score (a.site (v p)) f (t p))

alias Safe.lt_top := Law.safe_lt_top
alias Safe.mono := Law.safe_mono
alias Safe.mul := Law.safe_mul
alias Safe.pull := Law.safe_pull
alias Safe.push := Law.safe_push
alias Safe.vert := Law.safe_vert
alias Safe.shift := Law.safe_shift

export Law (safe_one safe_score draw_bound draw_mono draw_one draw_mul draw_pull draw_push
  draw_vert draw_shift draw_score)

variable {L : Type} [Finite L]

/-- A dilating background that has a self-comparison. -/
structure Background (R : Regulator B) (x : ℝ → B.Pack L) : Prop where
  safe : ∀ {a : ℝ}, 0 ≤ a → R.Safe (x a)
  blend {ι : Type} [Finite ι] (w : Weight ι) (s v : ι → ℝ) : (∀ i, 0 ≤ s i) →
    B.Blend w (B.vert (w.bary v) (x (w.bary s))) (fun i => B.vert (v i) (x (s i)))
  funds : ∃ c : ℝ, ∀ (A : Account) {a}, 0 ≤ a →
    B.shift (x a) (-(c / A.rate) : ℝ) ≤ R.draw A (x (A.t * a))

/-- Hypothesis linking two backgrounds, with total measuring scale `Z`. -/
structure Link (R : Regulator B) (Z : ℝ) (x y : ℝ → B.Pack L) : Prop where
  left : R.Background x
  right : R.Background y
  funds {E : Finset Nat.Primes} (he : E.Nonempty) (γ : Nat.Primes → ℝ) :
    (∀ p ∈ E, 0 ≤ γ p) → ∑ p ∈ E, γ p = Z →
    x (Z / E.card) ≤ R.draw (.standard he) (B.mix fun p => y (γ p))

end Regulator
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
