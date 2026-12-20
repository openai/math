module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter MeasureTheory

abbrev Grid (K : Type*) := ℕ × ℕ → K

variable {K : Type*}

def shift (p q : Equiv.Perm ℕ) (t : Grid K) : Grid K :=
  fun ik => t (p ik.1, q ik.2)

/-- Finitary permutation. -/
def FinPerm (p : Equiv.Perm ℕ) : Prop := (p : ℕ → ℕ) =ᶠ[atTop] id

def SymGrid [MeasurableSpace K] (μ : Measure (Grid K)) : Prop :=
  ∀ (p q : Equiv.Perm ℕ), FinPerm p → FinPerm q →
    MeasurePreserving (shift p q) μ μ

/-- Product comparing two rows via column k. -/
def link [Group K] (i j k : ℕ) (t : Grid K) : K :=
  t (i,k) * (t (j,k))⁻¹

variable [MeasurableSpace K] [MetricSpace K] [Group K]

def defect (μ : Measure (Grid K)) : ℝ :=
  ∫ t, dist (link 0 1 0 t) (link 0 1 1 t) ∂μ

structure Alignment (μ : Measure (Grid K)) (ε : ℝ) where
  g : ℕ → Grid K → Bool
  z : ℕ → ℕ → Grid K → K
  meas_g : ∀ i, Measurable (g i)
  meas_z : ∀ i j, Measurable (z i j)
  eq_g : ∀ p q, FinPerm p → FinPerm q → ∀ i,
    ∀ᵐ t ∂μ, g i (shift p q t) = g (p i) t
  eq_z : ∀ p q, FinPerm p → FinPerm q → ∀ i j,
    ∀ᵐ t ∂μ, z i j (shift p q t) = z (p i) (p j) t
  cocycle : ∀ i j k, ∀ᵐ t ∂μ,
    g i t → g j t → g k t → z i j t * z j k t = z i k t
  off : ∀ i j, ∀ᵐ t ∂μ, ¬(g i t ∧ g j t) → z i j t = 1
  bad : μ.real {t | g 0 t = false} ≤ ε
  close : ∫ t, dist (z 0 1 t) (link 0 1 0 t) ∂μ ≤ ε

variable (K)

def Alignable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ μ : Measure (Grid K), IsProbabilityMeasure μ → SymGrid μ →
      defect μ ≤ δ → Nonempty (Alignment μ ε)

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
