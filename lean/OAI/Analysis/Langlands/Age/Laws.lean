module

public import OAI.Analysis.Langlands.Age.Score
public import OAI.Analysis.Langlands.Age.Pitch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fixed-level laws of spectral energy

API for P9 `sw:S1`, `sw:X2`, `sw:X4` and calibration.
-/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age
open NumberTheory.Langlands.TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Pitch shift by a real amount. -/
def slide (f : Age G) (t : ℝ) := f.left (ofAdd t, 1)

/-- Convolution. Only guaranteed to have the intended meaning with compact
inputs and a second-countable group. See `Age.Convolve` module. -/
def convolve (f g : Age G) : Age G :=
  let j z := ∫ y, f y * g (y⁻¹ * z) ∂kappa G
  open scoped Classical in
  if h : f.Compact ∧ g.Compact ∧ Regular (signal j) then mk j h.2.2 else 0

namespace Score

open NumberTheory.Langlands

variable (M : Score G)

/-- `k` represents pairing against f. -/
structure Kernel (f : Age G) (k : TimeGroup G → ℝ) : Prop where
  continuous : Continuous k
  bounded : ∃ C, ∀ z, |k z| ≤ C
  inner : ∀ g, ⟪M.vec g, M.vec f⟫ = ∫ z, g.sig z * k z ∂kappa G

/-- Pairing against f has a kernel. -/
def Test (f : Age G) : Prop := ∃ k, M.Kernel f k

open scoped Classical in
/-- Spectral pairing kernel. -/
def K (f : Age G) : TimeGroup G → ℝ :=
  if h : M.Test f then h.choose else 0

/-- Mixed-number kernel. See `sr-recurrence`. -/
def r (f : Age G) (z : TimeGroup G) : ℝ := V f + u z * H f - rt z * M.K f z

/-- Analytic step of the affine-intercept lemma (`sw:X2:hessian`).
Only short half-open pitch windows and displacements far to the right are required. -/
def AffineLaw : Prop :=
  ∀ R : Age G → ℝ,
  (∀ f g, M.Null g → R (f + g) = R f) →
  (∀ f g, M.Converges f g → Tendsto (fun n => R (f n)) atTop (𝓝 (R g))) →
  ∀ δ : ℝ, 0 < δ →
  (∀ a : ℝ, ∀ f : Age G, 0 ≤ f → f.InPitch (Ioc a (a+δ)) →
    ∃ C : ℝ, ∀ b : ℝ, a + δ + 1 < b → ∀ g : Age G, 0 ≤ g →
      g.InPitch (Ioc b (b+δ)) → ∀ q,
      R (q + g + f) - R (q + g) ≥ R (q + f) - R q - C * H g) →
  ∃ l : Age G →ₗ[ℝ] ℝ, ∀ q, R q = R 0 + l q

/-- Scalar contact of a good prime power moving left window to right window.
Used with scalar f so no group label is needed for the displacement. -/
def scalarFee (f g : Age G) (p : Nat.Primes) (n : ℕ+) : ℝ :=
  let l := Real.log (p.val : ℝ)
  let a : TimeGroup G := (ofAdd (n.val * l), 1)
  l * ∫ z, u z * f z * g (z * a) ∂kappa G

/-- Scalar distant estimate with a fixed finite set of payments chosen for the pair. -/
def Distant : Prop :=
  ∀ bad : Finset Nat.Primes, ∀ a δ : ℝ, 0 < δ → 2 * δ < Real.log 2 →
    ∀ b, a + δ + 1 < b → ∀ g : Age G, 0 ≤ g → g.InPitch (Ioc b (b+δ)) →
      ∃ s : Finset (Nat.Primes × ℕ+),
        (∀ q ∈ s, q.1 ∉ bad) ∧
        M.I (box 0 a (a+δ)) g ≤
          Real.exp ((a + δ)/2) *
            (10 + ∑ p ∈ bad, Real.log (p.val : ℝ)) * H g +
          ∑ q ∈ s, scalarFee (box 0 a (a+δ)) g q.1 q.2

/-- Finite probability average with controlled exponential moment annihilating
scalar energy up to any positive error. -/
def Annihilates (C : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ f : Age G, f.Scalar → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (p t : Fin n → ℝ),
      0 ≤ p ∧ (∑ i, p i) = 1 ∧
      (∑ i, p i * Real.exp (c * |t i|)) ≤ C c ∧
      ‖∑ i, p i • M.vec (f.slide (t i))‖ < ε

/-- The fixed-level laws. -/
structure Sound : Prop where
  dense : DenseRange M.vec
  congr_ae {f g : Age G} : (⇑f =ᵐ[kappa G] ⇑g) → M.vec f = M.vec g
  Q_check (f : Age G) : M.Q f.check = M.Q f
  Q_left (f : Age G) (a) : M.Q (f.left a) = M.Q f
  Q_right (f : Age G) (a) : M.Q (f.right a) = M.Q f
  continuous_left (f : Age G) : Continuous fun a => M.vec (f.left a)
  continuous_right (f : Age G) : Continuous fun a => M.vec (f.right a)
  converges_of_H (f : ℕ → Age G) (g : Age G) :
    (∃ a, ∀ n, |f n| ≤ a) →
    (∀ P, ∃ B, ∀ n, Modulus (f n).sig P B) →
    Tendsto (fun n => H (|f n - g|)) atTop (𝓝 0) →
    M.Converges f g
  converges_trunc (f : Age G) : M.Converges (fun n => f.trunc (n : ℝ)) f
  recurrent (f : Age G) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n => M.vec (f.slide (t n))) atTop (𝓝 (M.vec f))
  Kernel_unique {f k l} : M.Kernel f k → M.Kernel f l → k = l

  convolution (f g : Age G) (hf : f.Compact) (hg : g.Compact) :
    M.Kernel (f.convolve g) (fun z => ⟪M.vec (f.check.right z), M.vec g⟫)
  barrier : ∃ f : Age G, f.Scalar ∧ Continuous (⇑f) ∧ Age.barrier G ≤ f ∧ M.Null f
  majorant_H (f : Age G) (ε : ℝ) : 0 < ε →
    ∃ g, f ≤ g ∧ M.Null g ∧ H g < H f + ε ∧ Continuous (⇑g)
  majorant_V (f : Age G) (ε : ℝ) : 0 < ε →
    ∃ g, f ≤ g ∧ M.Null g ∧ V g < V f + ε ∧ Continuous (⇑g)
  affine : M.AffineLaw
  distant : M.Distant
  annihilates : ∃ C, M.Annihilates C

end Score
end OAI.Analysis.Langlands.Age
