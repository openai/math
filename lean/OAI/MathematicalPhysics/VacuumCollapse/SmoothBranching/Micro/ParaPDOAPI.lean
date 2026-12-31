module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Inward operators as quantizations

* Exact left symbol of the high pass built from the family of smoothers.
* Comparison of the inward paraproduct with any quantization agreeing well as a symbol.
* Variant Weyl paraproduct via explicit frequency cutoff (not inward).

Flat unit torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll

open Ultra
open scoped ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ}

/-- Left symbol for the high pass averaged over `len` consecutive dyadic scales. -/
def Stencil.highSymbol (st : Stencil n) (k len : ℕ) (z : PS n) : ℂ :=
  1 - (len : ℂ)⁻¹ * (∑ j ∈ Finset.range len, ∑ i, (st.patch i).χ z.1 * (st.patch i).μ (k+j) z.2)

/-- Low pass at frequency `brk ξ ^ δ`. -/
def bandCut (δ : ℝ) (ξ : V n) (k : Λ n) : ℝ :=
  Real.smoothTransition (2 - brk (freq k) / brk ξ ^ δ)

/-- Regularize a coefficient for use as symbol. -/
def bandSymbol (δ : ℝ) : (V n → ℂ) →ₗ[ℂ] (PS n → ℂ) :=
  LinearMap.pi fun z =>
    LinearMap.proj z.1 ∘ₗ synth ∘ₗ diagOp (fun k => bandCut δ z.2 k) ∘ₗ analyze

attribute [irreducible] bandSymbol

class ParaPDOAPI : Prop where

  /-- Exact even on unrestricted arrays. -/
  highSymbol_exact {n : ℕ} (st : Stencil n) (k len : ℕ) :
    qtC 0 (st.highSymbol k len) = LinearMap.id - st.sAvgSmooth k len

  highSymbol_exact_mat {n : ℕ} (st : Stencil n) (k len : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] :
    qt 0 (fun z => st.highSymbol k len z • (1 : Matrix I I ℂ)) =
      LinearMap.id - st.avgSmooth k len

  highSymbol_symb {n : ℕ} (st : Stencil n) (k : Hy ℕ) (len : ℕ) (b : Budget) :
    Symb b 1 0 0 (st.highSymbol k len)

  /-- Increasing the averaging length limits overshoot uniformly. -/
  highSymbol_len {n : ℕ} (st : Stencil n) {M : ℝ} (hM : 1 < M) :
    ∀ᶠ len in Filter.atTop, ∀ k z, ‖st.highSymbol k len z‖ ≤ M

  /-- Comparison with a model carrying enough symbol precision. No
  coarse-switch condition: if the coarse contribution is omitted,
  that only affects a bounded frequency region modulo rapid tails. -/
  pmul_sub_qt {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {ρ δ m B r : ℝ} {c : Hy (ParaCfg n)}
    {f : Hy (V n → Matrix J I ℂ)} {a : Hy (MSym n I J)}
    (gst : ∃ st : Stencil n, Ev (c.stencil = st))
    (gscale : c.scale ≲[b] 1) (hf : f ≲g[b, torGauge (sob r)] 1)
    (ha : Symb b ρ δ 0 a) (good : QTGood ρ δ)
    (close : HighBd b (-B) (fun z => a z - f z.1))
    (hB : 0 ≤ B) (hr : 2 * B + 2 * n + 10 ≤ r)
    (hm : (n:ℝ) + 1 - B ≤ m)
    (t : ℝ) :
    OrdOp b m (c.pmul f - qt t a)

  bandSymbol_star {n : ℕ} (δ : ℝ) (f : V n → ℂ) :
    bandSymbol δ (star f) = star (bandSymbol δ f)

  /-- Full symbol bounds, including after one spatial derivative.
  Error of order -1 through one derivative at (1,0) scale. -/
  bandSymbol_symb {n : ℕ} {b : Budget} {δ r : ℝ}
    (hδ : 0.8 ≤ δ) (hδ' : δ < 1) (hr : (n:ℝ) + 8 ≤ r)
    {f : Hy (V n → ℂ)} (hf : f ≲g[b, torGauge (sob r)] 1) :
    Symb b 1 δ 0 (bandSymbol δ f) ∧
    (∀ i, Symb b 1 δ 0 (px i (bandSymbol δ f))) ∧
    RawSym b 1 0 (-1) 1 (fun z => bandSymbol δ f z - f z.1)

  /-- Mismatch gain including fractional tail. -/
  bandSymbol_error {n : ℕ} {δ r p : ℝ}
    (hδ : 0.8 ≤ δ) (hδ' : δ < 1) (hr : (n:ℝ) + 8 ≤ r) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V n → ℂ} {A},
      TorBall (sob (r+p)) f A →
      Bd (sob (r-2)) (sob (r+δ*p))
        (mulOp f - weylC (bandSymbol δ f)) (C*A)

namespace Stencil
export ParaPDOAPI (highSymbol_exact highSymbol_exact_mat highSymbol_symb highSymbol_len)
end Stencil

namespace ParaCfg
export ParaPDOAPI (pmul_sub_qt)
end ParaCfg

export ParaPDOAPI (bandSymbol_star bandSymbol_symb bandSymbol_error)

theorem bandSymbol_error_ultra [ParaPDOAPI]
    {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [rel : GRel R b]
    {δ r p : ℝ}
    (hδ : 0.8 ≤ δ) (hδ' : δ < 1) (hr : (n:ℝ) + 8 ≤ r) (hp : 0 ≤ p)
    {f : Hy (V n → ℂ)} {A : Hy ℝ}
    (hf : GBound R (torGauge (sob (r+p))) f A) :
    RBd R (sob (r-2)) (sob (r+δ*p)) (mulOp f - weylC (bandSymbol δ f)) A := by
  obtain ⟨C, -, h⟩ := bandSymbol_error hδ hδ' hr hp
  obtain ⟨a,hf,ha⟩ := hf
  exact ⟨C*a, filter_all _i => h ¡hf, GRel.pre (b.of_bound (.const_mul C .rfl)) ha⟩

theorem bandSymbol_even (δ : ℝ) (f : V n → ℂ) (x ξ : V n) :
    bandSymbol δ f (x, -ξ) = bandSymbol δ f (x, ξ) := by
  simp [bandSymbol, bandCut, brk]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
