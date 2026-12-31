module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.Asym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Quote

/-!
# Asymptotic certificate criterion for the sensor theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


open Wide

variable {N : Type} [VerticalSystem] [Nontrivial N] {B : Samples N}

/-- Local primes at which gauge coefficients are integral. -/
def Wide.Quote.good {I L K : Type} [Field K] (o : Quote I L K) : Set Nat.Primes :=
  {p | ∀ (σ : K →+* QpBar p) (i z), ‖σ ((o.Q i).coeff z)‖ ≤ 1}

/-- Perturbation paid by the levy and fee. -/
structure Engine (R : Regulator B) : Prop where
  run {I J W L} [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Nonempty W] [Fintype L]
      (F : GField) (a : Apt N)
      {m : Model I J W} {y : I → L → F} (hy : ∀ i l, IsIntegral ℤ (y i l)) (hm : m.Valid)
      (r : Account) {γ : Nat.Primes → ℝ} {t : ℝ}
      {o : Quote I L F} (ho : o.Valid m y r.E γ)
      (ht : 0 < t) (hγ : ∀ p ∈ r.E, 0 ≤ γ p) (hs : ∑ p ∈ r.E, γ p = r.rate * t) :
    R.Asym r o.good
      (fun δ => listen B a (includeY F y) m t (fun i => -δ * o.d i) *
        B.score 0 id (fun l => -δ * o.levy l))
      (B.mix fun p => listen B a (includeY F y) m (γ p) 0)
      (o.fee m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
