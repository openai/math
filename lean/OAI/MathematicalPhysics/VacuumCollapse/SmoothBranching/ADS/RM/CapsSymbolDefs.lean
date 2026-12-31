module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs

/-!
# Principal symbols for smooth cylinder operators

The spacetime manifold is the periodic cylinder; the period is not fixed and
the estimates are formulated for families in the ultrapower (as in `Smooth`).
Symbols are written using *frame* coordinates for covectors: in particular
`p 0 = -τ`. The order `m` is isotropic on spacetime. `Symbol` asks for estimates
only for covector norm (max norm in frame) greater than 1; thus homogeneous
symbols are usable without any cutoff. `Principal` relates a smooth operator
to a principal symbol via an estimate for the exact local left symbol:
apply to a plane wave, then demodulate. `leftOp` is one particular
quantization, using the atlas and a square partition of unity.

Cf. ADS, XLocal (smooth ingredients).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {n : ℕ} {E I J : Type}

/-- Frame symbol; the arguments are a spacetime point and the frame
components of a covector there (`p 0 = -τ`). -/
abbrev FSym (I J : Type) := ESU → V 4 → Matrix J I ℂ

section Estimates

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euclidean-coordinate symbol estimate at a point. Every standard jet
of `a` in a natural box is bounded by `A` times the order weight. -/
def SymbolAt (b : Budget) (A : Hy ℝ) (m : ℝ) (a : Hy (PS n → E))
    (x p : Hy (V n)) : Prop :=
  AllJetAt b (A * brk p ^ m)
    (fun h : PS n => a (x + h.1, p + brk p • h.2)) 0

/-- Torus symbol (all frequencies). -/
structure TorSymbol (b : Budget) (A : Hy ℝ) (m : ℝ)
    (a : Hy (PS n → E)) : Prop where
  per : Ev (∀ p, TPer (fun x => a (x,p)))
  jet (x p : Hy (V n)) : SymbolAt b A m a x p

/-- Symbol estimates on the cylinder, with the frequency in frame
coordinates. No requirements when ‖p‖ ≤ 1. -/
structure Symbol [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℝ)
    (a : Hy (ESU → V 4 → E)) : Prop where
  per : Ev (∀ p, 1 < ‖p‖ → Per (fun q => a q p))
  jet (s : Hy Patch) (x p : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) (hp : Ev (1 < ‖p‖)) :
    SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p

end Estimates

/-- Symbol in chart coordinates (frequency a chart covector). -/
def Patch.inChart (s : Patch) (a : ESU → V 4 → E) (z : PS 4) : E :=
  a (s.pt z.1) (s.freq z.1 *ᵥ z.2)

/-! ## Quantization -/

/-- Fixed radial high cutoff (support within the symbol region). -/
def freqCap (p : V 4) : ℝ :=
  Real.smoothTransition (p ⬝ᵥ p - 8)

/-- Cut away low frequency. -/
def cutLow [SMul ℝ E] (a : ESU → V 4 → E) (q : ESU) (p : V 4) : E :=
  freqCap p • a q p

/-- Pull a frame symbol to the torus, with a bump and without cutting
low frequencies. -/
def Patch.toTor (s : Patch) (d : V 4 → ℝ) : FSym I J →ₗ[ℂ] MSym 4 I J where
  toFun a z := d (intoCube z.1) • s.inChart a (intoCube z.1, z.2)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c a := funext fun z =>
    smul_comm _ c (s.inChart a (intoCube z.1, z.2))

/-- Left quantization on the torus, in matrix form. -/
def torLeft : MSym n I J →ₗ[ℂ] MatOp (Λ n × I) (Λ n × J) :=
  let m : (Λ n → Λ n → Matrix J I ℂ) →ₗ[ℂ] MatOp (Λ n × I) (Λ n × J) :=
    { toFun := fun K => ⟨fun j i => K j.1 i.1 j.2 i.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  m ∘ₗ qtKernel 0

/-- Insert an operator from a chart, with output and input bumps. -/
def Patch.implant [Period] (s : Patch) (d e : V 4 → ℝ) :
    MatOp (Λ 4 × I) (Λ 4 × J) →ₗ[ℂ] COp I J where
  toFun A := (s.pull d)† ⊚ A ⊚ s.pull e
  map_add' _ _ := by rw [MatOp.add_mul, MatOp.mul_add]
  map_smul' _ _ := by rw [MatOp.smul_mul, MatOp.mul_smul]; rfl

/-- Left quantization by summing local ones (without cutting low
frequencies). -/
def leftRaw [Period] : FSym I J →ₗ[ℂ] COp I J :=
  ∑ i : Pane × Bool, (meshChart i).implant mesh mesh ∘ₗ torLeft ∘ₗ (meshChart i).toTor meshCap

/-- Left quantization after cutting low frequencies. Thus only uses
the values at ‖p‖ > 1. -/
def leftOp [Period] : FSym I J →ₗ[ℂ] COp I J :=
  leftRaw ∘ₗ {
    toFun := cutLow
    map_add' _ _ := funext fun _ => funext fun _ => smul_add _ _ _
    map_smul' c a := funext fun q => funext fun p => smul_comm (freqCap p) c (a q p)
  }

/-! ## Probing -/

section Probe

/-- Positive plane wave. -/
def plusExp (p x : V n) : ℂ :=
  Complex.exp (Complex.I * (p ⬝ᵥ x))

/-- A half-density plane wave in a chart, with a bump supported
in the patch cube (1/4) and a fiber vector `v`. -/
def Patch.plane [Period] (s : Patch) (d : V 4 → ℝ) (p : V 4) (v : I → ℂ) : CField I :=
  coeff (s.pushFn d (fun x => plusExp p x • v))

/-- Exact left symbol on a patch (used for ‖x‖ ≤ 1/4). -/
def Patch.probe [Period] (s : Patch) (d : V 4 → ℝ) (T : COp I J) (z : PS 4) :
    Matrix J I ℂ :=
  Matrix.of fun j i =>
    conj (plusExp z.2 z.1) * s.half z.1 *
      toFn (T (s.plane d z.2 (unit i))) (s.pt z.1) j

end Probe

variable [HPeriod] [Fintype I] [Fintype J]

/-- Operator of order m with a given principal symbol (only prescribed
where ‖p‖ > 1, unique modulo symbols of order m−1 there).
Defined using plane waves in the atlas; no choice of quantization is needed. -/
structure Principal (b : Budget) (A : Hy ℝ) (m : ℝ)
    (T : Hy (COp I J)) (a : Hy (FSym I J)) : Prop where
  smooth : Smooth b A m T
  symbol : Symbol b A m a
  test (s : Hy Patch) (x ξ : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/8))
      (hξ : Ev (1 < ‖s.freq x *ᵥ ξ‖)) :
    SymbolAt b A (m - 1) ((s.probe meshCap T) - s.inChart a) x ξ

-- Potentially large expansions. Use `unfold` or the API when needed.

attribute [irreducible] SymbolAt torLeft leftRaw leftOp Patch.probe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
