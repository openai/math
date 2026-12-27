module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.UniformSpace.UniformConvergence


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log

open Filter Sums MeasureTheory
open scoped Topology

/-- Euler factor (in the numerator). -/
def factor (q : ℕ) (Λ : Multiset ℂ) (s : ℂ) :=
  ((Λ.map (fun x ↦ 1 - x * (q : ℂ) ^ (-s))).prod)⁻¹

variable {ι : Type}

structure Valid (q : ι → ℕ) (Λ : ι → Multiset ℂ) (α : ℝ) : Prop where
  card_le : ∃ N, ∀ v, (Λ v).card ≤ N
  bound : ∀ v, ∀ x ∈ Λ v, ‖x‖ ≤ (q v : ℝ) ^ α

def factors (q : ι → ℕ) (Λ : ι → Multiset ℂ) (v : ι) : ℂ → ℂ :=
  factor (q v) (Λ v)

/-- Compressed first coefficients. -/
def coeffs (q : ι → ℕ) (Λ Λ' : ι → Multiset ℂ) : ℕ → ℂ :=
  aggregate q fun v ↦ (Λ v).sum - (Λ' v).sum

/-- A logarithmic continuation for a product with factors F. -/
structure IsLog (F : ι → ℂ → ℂ) (α : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f {s | α + 1/2 < s.re}
  absolute : ∀ s : ℂ, α + 1 < s.re → Summable (fun v ↦ ‖F v s - 1‖)
  hasProd : ∀ s : ℂ, α + 1 < s.re → HasProd (fun v ↦ F v s) (Complex.exp (f s))
  tendsto : Tendsto f (comap Complex.re atTop) (𝓝 0)
  growth : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ C > (0 : ℝ),
    ∀ s : ℂ, α + 1/2 + δ ≤ s.re → ‖f s‖ ≤ C * (2 + |s.im|) ^ k

/-- Locally uniform convergence of the product ordered by q
(active index set finite under our standing assumptions on q). -/
def Ordered (q : ι → ℕ) (F : ι → ℂ → ℂ) (f : ℂ → ℂ) (a : ℝ) (l : Filter ℝ) : Prop :=
  TendstoLocallyUniformlyOn
    (fun Y s ↦ ∏ᶠ v ∈ {v | (q v : ℝ) ≤ Y}, F v s)
    (fun s ↦ Complex.exp (f s)) l {s | a < s.re}

structure SharpLog (q : ι → ℕ) (F : ι → ℂ → ℂ) (α Z β : ℝ) (f : ℂ → ℂ) : Prop
    extends IsLog F α f where
  bound : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ C > (0 : ℝ),
    ∀ s : ℂ, α + 1/2 + δ ≤ s.re →
      ‖f s‖ ≤ C * (2 + |s.im|) ^ ((Z+1) * max (α+1-s.re) 0 + ε)
  ordered : Ordered q F f (α + 1 - 1 / U Z β) atTop
  outside : ∃ E ⊆ Set.Ici (2 : ℝ), MeasurableSet E ∧ IntegrableOn (fun y ↦ y⁻¹) E ∧
    Ordered q F f (α + 1 - min (1/2) (1 / (Z+1))) (atTop ⊓ principal (Eᶜ))

def Goal : Prop :=
  ∀ {ι : Type} (q : ι → ℕ) (Λ Λ' : ι → Multiset ℂ) (α : ℝ),
    (∀ v, 2 ≤ q v) →
    (∃ N, ∀ n, ∃ s : Finset ι, s.card ≤ N ∧ ∀ v, v ∈ s ↔ q v = n) →
    0 ≤ α → Valid q Λ α → Valid q Λ' α →
    (Mild (coeffs q Λ Λ') α → ∃ f, IsLog (factors q Λ / factors q Λ') α f) ∧
    ∀ Z β, 0 ≤ Z → 0 ≤ β → β ≤ maxBeta Z → Band (coeffs q Λ Λ') α 0 0 Z β →
      ∃ f, SharpLog q (factors q Λ / factors q Λ') α Z β f

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log
