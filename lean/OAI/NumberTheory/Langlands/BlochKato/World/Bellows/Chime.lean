module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PassiveSeat
public import OAI.NumberTheory.Langlands.LMS.Solar.Ticks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good

/-!
# The sound of a winding charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open ArithmeticIntersections EN Lab GaloisReciprocity Winding
section

variable {E : Base} [Arith.HaveSun] [E.R.Full]
variable {T : PlaceTower} {N : Sky finiteKit E.R} (g : GLift N)
variable (M : Sky.Screen E N (Meters.Physical.script T))

/-- Chime: tick return against a sensor in the passive `Y` factor,
padded with zeros. -/
def chime (X : Row E.R.B) (ℓ : Nat.Primes) (k : ℕ) (Y Z : ALab finiteKit)
    (p : Nat.Primes) (t : ℝ) :
    (X * g.row 1 (Y.prod Z).lab).bdl.Cut → ℝ :=
  let v := E.prime p
  v.canSun.ticks (X * g.row 1 (Y.prod Z).lab) (v.system.mul 0 (seat g M p ℓ k t Y Z))

end

variable {R : Arith}

structure Bet (X : R.Bundle) (M U : X.Cut) (credit ε : ℝ) : Prop where
  mask : X.height M < ⊤
  bare : X.height U < ⊤
  paid : (X.height M).toReal - credit ≤ (X.height U).toReal + ε

theorem place_bet (X : R.Bundle) (M U : X.Cut)
    {ι : Type} (s : Finset ι) (loss cost tick : ι → ℝ) (μ ν ε : ℝ)
    (hm : X.height M < ⊤) (hu : X.height U < ⊤)
    (hair : (X.height M).toReal + ∑ i ∈ s, loss i ≤
      (X.height U).toReal + ∑ i ∈ s, cost i * ν)
    (hpay : ∀ i ∈ s, cost i * μ ≤ loss i + tick i)
    (hd : (∑ i ∈ s, cost i) * (ν - μ) ≤ ε) :
    Bet X M U (∑ i ∈ s, tick i) ε := by
  refine ⟨hm,hu,?_⟩
  have h := Finset.sum_le_sum hpay
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h
  rw [← Finset.sum_mul] at hair
  rw [mul_sub] at hd
  linarith only [hd,hair,h]

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
