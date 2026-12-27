module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRiemannRoch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Artin.Artin
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RepresentationTheory.Character

/-!
# Spectral energy and the zero recovery results
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral

open scoped ContDiff ComplexConjugate
open MeasureTheory

def critical (v : ℝ) : ℂ := 1/2 + Complex.I * v

def laplace (p : ℝ → ℝ) (s : ℂ) :=
  ∫ t : ℝ, Complex.exp (s * t) * p t

variable (w : Weights)

section Spectrum

variable (K : Type) [Field K] [NumberField K]

/-- Irreducible characters. -/
structure Character where
  fn : Gal(K/ℚ) → ℂ
  ok : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ Gal(K/ℚ) V), ρ.IsIrreducible ∧ ρ.character = fn

variable {K}

open scoped Matrix in
/-- Any choice of unitary matrices for this character. -/
structure Model (χ : Character K) where
  d : ℕ
  U : Gal(K/ℚ) →* Matrix (Fin d) (Fin d) ℂ
  unitary (g) : U g⁻¹ = (U g)ᴴ
  trace (g) : (U g).trace = χ.fn g

variable [IsGalois ℚ K]

def entry {χ : Character K} (M : Model χ) (p : Gal(K/ℚ) → ℝ → ℝ)
    (v : ℝ) (i j : Fin M.d) : ℂ :=
  (∑' g, laplace (p g) (critical v) * M.U (g⁻¹) i j) / degree K

def hs {χ : Character K} (M : Model χ) (p : Gal(K/ℚ) → ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑ i, ∑ j, ‖entry M p v i j‖ ^ 2

def Correct (χ : Character K) (s : ℂ) (m : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(K/ℚ) V),
    ρ.IsIrreducible → ρ.character = χ.fn → Artin.order ρ s = m

def mult (χ : Character K) (s : ℂ) : ℕ := Classical.epsilon (Correct χ s)

variable (K)

structure Formula : Prop where
  finite : Finite (Character K)
  models (χ : Character K) : Nonempty (Model χ)
  multiplicity (χ : Character K) (z : ℂ) :
    Correct χ z (mult χ z) ∧ (z.re ≠ 1/2 → mult χ z = 0)
  energy (j : K →ₐ[ℚ] Qbar) (p : Gal(K/ℚ) → ℝ → ℝ) (s : Seam) (h : Presents j p s) :
    (∀ (v : ℝ) (g), Integrable (fun t : ℝ => Complex.exp (critical v * t) * p g t)) ∧
    ∀ M : ∀ χ : Character K, Model χ,
      HasSum (fun z : Character K × ℝ => mult z.1 (critical z.2) * hs (M z.1) p z.2)
        (2 * w.energy s)

end Spectrum



def theta (k : ℝ → ℝ) (v : ℝ) := laplace k (Complex.I * v)

/-- Take any such kernel. -/
def Kernel (k : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ k t) ∧ ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
  ∀ v, ∃ r : ℝ, 0 < r ∧ theta k v = r

def Kernels : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k, Kernel k ∧ tsupport k ⊆ Set.Ioo (-ε) ε

def schedule (n : ℕ) : ℝ := 2 * Real.pi * (n + Real.sqrt 2 * n^2)

open Filter
open scoped Topology

open CategoryTheory

variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
  [(Ind.yoneda (C := C)).PreservesZeroMorphisms]
  [MonoidalCategory C] [Length C]
  (R : Cohomology C)

/-- Degree-one cohomology length for the seam s, with pole choices. -/
def L (s : Seam) (A B : Pole) : ℝ :=
  len (R.H (pair A B (-s)) 1)

/-- When using seam s take any poles canceling one of the widths.
E.g. A = μ(s) H and B arbitrary. -/
def Cancels (s : Seam) (A B : Pole) : Prop :=
  w.width A = w.μ s ∨ w.width B = w.ν s

section

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def cycled (e : Fin (Nat.card Gal(K/ℚ)) ≃ Gal(K/ℚ)) (n : ℕ) :=
  e ⟨n % _, Nat.mod_lt _ Nat.card_pos⟩


open Classical in
def probe (k : ℝ → ℝ) (g : Gal(K/ℚ)) (t : ℝ) : ℝ :=
  if g = 1 then degree K * Real.exp (-t/2) * k t else 0

def echo (k : ℝ → ℝ) (h : ℕ → Gal(K/ℚ)) (n : ℕ) (g : Gal(K/ℚ)) (t : ℝ) :=
  probe k g t + Real.exp (-schedule n / 2) * probe k ((h n)⁻¹ * g) (t - schedule n)

def Recovers (k : ℝ → ℝ) (h : ℕ → Gal(K/ℚ)) (y : ℕ → ℝ) : Prop :=
  ∃ mean : ℝ, Tendsto (fun N => (∑ n ∈ Finset.range N, y n) / N) atTop (𝓝 mean) ∧
    ∀ (χ : Character K) (v : ℝ),
      Tendsto (fun N =>
        (∑ n ∈ Finset.range N, (y n - mean : ℝ) *
          Complex.exp (-Complex.I * v * schedule n) * χ.fn (h n)) / N)
        atTop (𝓝 (mult χ (critical v) * theta k v ^ 2))

variable (K)

/-- Recovery at this level, all orders from one sequence. It suffices
to have the measurements from any index on (e.g. n ≥ 1). -/
def Recovery : Prop :=
  ∀ (k : ℝ → ℝ), Kernel k → Regular (probe (K := K) k) ∧
  ∀ (j : K →ₐ[ℚ] Qbar) (e : Fin (Nat.card Gal(K/ℚ)) ≃ Gal(K/ℚ)),
    let h := cycled e
    (∀ n, Regular (echo k h n)) ∧
    ∀ y : ℕ → ℝ, (∀ᶠ n in atTop, ∃ s A B,
      Presents j (echo k h n) s ∧ Cancels w s A B ∧ y n = L R s A B) →
      Recovers k h y



open Classical in
def spot {K : Type} [Field K] [NumberField K] (χ ψ : Character K) (v t : ℝ) : ℝ :=
  (if ψ.fn = χ.fn ∧ t = v then 1 else 0) +
  (if ψ.fn = (fun g => conj (χ.fn g)) ∧ t = -v then 1 else 0)

/-- A seam isolating the given coordinate together with its conjugate.
On either prescribed half-line. -/
def Isolation : Prop :=
  ∀ (χ : Character K) v, mult χ (critical v) ≠ 0 →
    ∀ I : Set ℝ, (∃ a, I = Set.Ici a ∨ I = Set.Iic a) →
      ∃ p : Gal(K/ℚ) → ℝ → ℝ,
        Regular p ∧ 0 ≤ p ∧ (∀ g, tsupport (p g) ⊆ I) ∧
        (∀ (ψ : Character K) (M : Model ψ) (t), mult ψ (critical t) ≠ 0 →
          hs M p t = spot χ ψ v t) ∧
        ∀ (j : K →ₐ[ℚ] Qbar) (s), Presents j p s →
          w.energy s = mult χ (critical v) ∧
          ∀ A B, Cancels w s A B →
            Concentrated R (pair A B (-s)) 1 (mult χ (critical v))

end

/-! ## The introductory zeta theorem -/

def zeros : Set ℂ :=
  {s | riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1}

def multiplicity (s : zeros) : ℕ := analyticOrderNatAt riemannZeta s

def p0 (p : ℝ → ℝ) := ∫ t, p t
def p1 (p : ℝ → ℝ) := ∫ t, Real.exp t * p t

def translateAdd (p : ℝ → ℝ) (u t : ℝ) :=
  p t + Real.exp (-u/2) * p (t-u)

/-- Seam independent of the Galois labels. -/
def Carries (p : ℝ → ℝ) (s : Seam) : Prop :=
  ∀ t σ, s.val (t,σ) = p t

structure Zeta : Prop where
  zeros_spec (z : zeros) :
    z.val.re = 1/2 ∧ analyticOrderAt riemannZeta z = multiplicity z ∧ 0 < multiplicity z
  intro_formula (p : ℝ → ℝ) (h : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    (∀ z, Integrable (fun t : ℝ => Complex.exp (z * t) * p t)) ∧
    laplace p 0 = p0 p ∧ laplace p 1 = p1 p ∧
    ∃ s : Seam, Carries p s ∧ ∃ c : ℝ,
      HasSum (fun z : zeros => multiplicity z * ‖laplace p z‖ ^ 2) c ∧
      ∀ A B,
        chi R (pair A B (-s)) =
          (w.width A - p0 p) * (w.width B - p1 p) - 1/2 * c ∧
        (w.width A = p0 p → Concentrated R (pair A B (-s)) 1 (1/2 * c))
  frequencies (p : ℝ → ℝ) (h : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) (u : ℝ) :
    let f := translateAdd p u
    ∃ s : Seam, Carries f s ∧
      ∀ A B, w.width A = p0 f →
        HasSum (fun z : zeros =>
          multiplicity z * ‖laplace p z‖ ^ 2 * (1 + Real.cos (u * z.val.im)))
          (L R s A B)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral
