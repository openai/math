module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawX
public import OAI.NumberTheory.Langlands.RepeatGate

/-! Inputs and outputs of the coupon argument (Seed, LAND). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Filter Real Tensor

variable {F S D R C I : Type} [Field F] [Fintype D] [Fintype R] [Fintype C] [Fintype I]
variable (u : RawX F S) (fmt : Format S D)
variable (A : Tri F R D C) (σ : I → Equiv.Perm R)

/-- Inputs, besides width control. `M` radius, `s` scale, `H` strike; the
smallness condition on a ray permits PG-path comparison of power pressures.
-/
structure Fits (M s H δ : ℝ) : Prop where
  scale : 0 < s
  strike : 0 ≤ H
  closed : ∀ i j, (σ j).trans (σ i) = Equiv.refl _ ∨ ∃ a, (σ j).trans (σ i) = σ a
  sound : A.Sound
  nonpos : ∀ j, A.score j ≤ 0
  zero : u.val fmt A = 0
  ray : ∀ a ∈ Set.Ioc (0 : ℝ) 1,
    u.val fmt (A.cat ((A.extra σ (s*H) (s*M)).shift (-(s * (1/a - 2))))) ≤ s*(δ^2*a^4)

/-- One-sided Lipschitz and monotonicity in distance combined. -/
def Gentle (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a b c : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ b + c → ∀ t, G a t ≤ G b t + c

variable [CharZero F] [Nonempty R] {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B]
variable (Gates : Finset (MatIso R R))

/-- The comparison. -/
structure Hits (M s H δ μ : ℝ) (ts : Set ℝ) (G : ℝ → ℝ → ℝ)
    {T : LMS B} {Z : Row B} (w y : T (Z.reps R)) : Prop where
  lower : shift 0 (-(s*M)) ≤ w
  le : w ≤ y
  upper : y ≤ 0
  gap_le : gap y w ≤ 2*δ*s
  fixed : ∀ g : MatIso R R, (A.gate g).Free A → T.gate g w = w
  cap : ∀ i, T.gate (.ofEquiv (σ i)) y ≤ shift y (s*H)
  call : ∀ g ∈ Gates, ∀ t : ℝ, 0 ≤ t →
    gap (T.gate g w) (shift w t) ≤ u.val fmt (A.cat ((A.gate g).shift (-t))) + μ*s
  dyadic : ∀ τ : Equiv.Perm R, Function.Involutive τ →
    ∀ t ∈ ts, ∀ᶠ k : ℕ in atTop,
      let J := Fin (2 ^ k)
      u.val (.pi fun _ ↦ fmt) ((A.pow J).cat (((A.move τ).pow J).shift (-(s*√(2^k)*t)))) ≤
      s*√(2^k) * (G (dist y (T.gate (.ofEquiv τ) y) / s) t + 10000*δ)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
