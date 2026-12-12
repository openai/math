module

public import OAI.NumberTheory.ABC.Rational.Representatives
import OAI.NumberTheory.ABC.Residual.Budget
import OAI.NumberTheory.ABC.Witt.Expand

/-!
# Weight bounds in the residual lemma

After removing powers on the formal variables, substitute the digits into
the residual. This preserves the weight and energy bounds as long as
the costs assigned above reflect the degree of the digit polynomials.

The formal expansion allows extra cost on the increment, but here we do
not need it: in the first direction, where the cheap variable is used, the
increment actually vanishes.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Representatives

open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial

variable {σ : Type} {E : ℕ}
variable (F : Form σ E)

/-- The cost assigned to the first coordinate (and increment) for
expansion in direction `ℓ`. -/
private def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K

private theorem rate_le (ℓ : Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl

private theorem k_le_rate (ℓ : Fin 3) :
    ∑ i, powIdx i * (F.n ℓ i : ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ

private theorem deg_a (ℓ : Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _

private theorem deg_discrepancy (ℓ : Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate, ite_eq_right (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero

private theorem mu_eq (ℓ : Fin 3) (ε : ℝ) :
    F.mu ε ℓ = F.K - ((F.K : ℝ) - rate F ℓ) * (1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring

variable {p s : ℕ} [Fact p.Prime]

private theorem deg_digitW {a : MvPolynomial σ ℤ} {d : ℝ} (ha : Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW

private theorem deg_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)

private theorem energy_digitW (a : MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _

private theorem energy_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _

variable [NeZero s] {f : WP (Fin 2) s (ZMod p)} {ε ρ : ℝ} {T : ℕ}

theorem deg_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - ε) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ * T - ∑ i, (quota ε T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers, Nat.cast_mul, Nat.cast_pow]
    ring

theorem energy_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s : ℝ) - 1) * (T * (p : ℝ) ^ (s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)

end OAI.NumberTheory.ABC.Rational.Representatives
