module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Shift
public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Actor

/-!
# Marker actors

An actor algebra realizing the arithmetic pin and marker
shifts of constants and variables, with polynomial multipliers
as in the binomial calculus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script MPoly MvPolynomial Binomial

variable {C : Ac.{0}} [Abel C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)}

def ShiftUnit {R : Type} [CommRing R] (act : R →+* g.Actor) (x : R) (p : Base μ) : Prop :=
  Shift (act x) p ∧ ∃ y : R, x * y = 1 ∧ Shift (act y) (-p)

/-- Commuting marker actors with multiplier laws. -/
structure Actors (g : Grid C (Context A μ)) where
  R : Type
  [ring : CommRing R]
  ink : Ink μ R
  raw : ink.Raw
  act : R →+* g.Actor
  bounded (x : R) : ∃ p, Shift (act x) p
  ok_shift {x h w} : ink.ok x h w → Shift (act x) (fee h w)
  scalar (a : K) : IsIntegral ℤ a → a ≠ 0 → ∀ r : ℚ, 0 ≤ r →
    ShiftUnit act (ink.write (MvPolynomial.C a) r) (spot ((r : ℝ) • Pin.log a))
  marker (i : μ) (r : ℚ) : 0 ≤ r →
    ShiftUnit act (ink.write (X i) r) (point i r)
  point_real (i : μ) (r : ℝ) : ∃ x, ShiftUnit act x (point i r)

attribute [instance] Actors.ring

def Actors.toBounded (b : Actors g) : b.R →+* Twist.bounded g :=
  b.act.codRestrict _ b.bounded

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
