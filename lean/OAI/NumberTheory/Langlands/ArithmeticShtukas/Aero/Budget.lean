module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Test
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Supply Emission

/-- Ray price at the integer scale `n`. -/
def fare (A : Face) (h : ℚ) (n : ℕ) : A → ℂ :=
  fun _ => (n:ℂ) * (-1 + h * Complex.I)

open Filter

lemma scale_fare (A : Face) (h : ℚ) (n : ℕ) :
    (n : ℝ) • fare A h 1 = fare A h n := by
  funext i; simp [fare, mul_add]

lemma im_fare (A : Face) (h : ℚ) (n : ℕ) (i) :
    (fare A h n i).im = n * (h : ℝ) := by simp [fare]

lemma fare_tube (A : Face) {h : ℚ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    fare A h n ∈ (orth A).tube := by
  intro i
  change 0 < (fare A h n i).im
  rw [im_fare]
  positivity

lemma fare_ctube (A : Face) {h : ℚ} {n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    fare A h n ∈ (orth A).ctube :=
  Lab.tube_subset_ctube _ (fare_tube A hh hn)

lemma eventually_fare (A : Face) {h : ℚ} (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, ∀ i, 1 ≤ (fare A h n i).im := by
  have tend := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (by exact_mod_cast hh : 0 < (h:ℝ))
  filter_upwards [tend.eventually (eventually_ge_atTop 1)] with n hn i
  rwa [im_fare]

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {R : RGov g K L} {D : Depot L} {Ξ : Galaxy g K}

/-- At all paid stations, the payroll account is within budget at the ray price. -/
def budget (o : Payroll D R Ξ) (c : Multiplier) (h : ℚ) : Budget Ξ :=
  fun q v b u n M => ∀ i, R.PaidAt v b.slot (b.palette mainU) i →
    (R.hub D b.face i).Funds (fare b.face h n) M
      (o.pay v c (b.palette mainU) i q.d q.good u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
