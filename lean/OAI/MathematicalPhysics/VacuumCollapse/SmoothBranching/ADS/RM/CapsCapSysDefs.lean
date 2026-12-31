module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolDefs

/-!
# Single-scale calculus of kernels

For either the spatial or the space-time calculus, we introduce a criterion
`Snap` on an operator X and a symbol a at frequency scale p.
The symbol is written in frame variables, with frequency divided by p.
The criterion describes the leading asymptotics of the kernel: when pulled
to a patch with half-density factors, it should be the inverse Fourier
kernel of a plus a rapidly decaying error. Size of the error is r/p with r
an allowed base Lipschitz rate. There is also an enhanced (`k = 2`) criterion
asking for control of translations of the error, with applications to first
order asymptotics for commutators of two such operators even for symbols
just C¹¹ in base. See ADS XLocal for the setting of the annular calculus.

We work up to finite depth n throughout: rapidly decaying means decay to
power n. Also the symbol has this many frequency derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {I J E : Type}

/-- Choice of space for the calculus. The spatial case doesn't use the
period parameter in definitions that involve it. -/
inductive Page
  | space
  | cyl

namespace Page

abbrev dim : Page → ℕ
  | .space => 3
  | .cyl => 4

abbrev M : Page → Type
  | .space => S3
  | .cyl => ESU

abbrev Idx : Page → Type
  | .space => S3.Freq
  | .cyl => CIdx

abbrev Chart : Page → Type
  | .space => SPatch
  | .cyl => Patch

abbrev Vec (d : Page) := V d.dim
abbrev Sym (d : Page) (I J : Type) := d.M → d.Vec → Matrix J I ℂ
abbrev Op (d : Page) (I J : Type) := MatOp (d.Idx × I) (d.Idx × J)

instance : (d : Page) → MetricSpace d.M
  | .space => inferInstanceAs (MetricSpace S3)
  | .cyl => inferInstanceAs (MetricSpace ESU)

instance : (d : Page) → MeasurableSpace d.M
  | .space => inferInstanceAs (MeasurableSpace S3)
  | .cyl => inferInstanceAs (MeasurableSpace ESU)

def waves [Period] : (d : Page) → Modes d.M d.Idx
  | .space => spaceWaves
  | .cyl => cylWaves

def cdist [Period] : (d : Page) → d.M → d.M → ℝ
  | .space => dist
  | .cyl => RM.cdist

def pt : (d : Page) → d.Chart → d.Vec → d.M
  | .space => SPatch.pt
  | .cyl => Patch.pt

def half : (d : Page) → d.Chart → d.Vec → ℝ
  | .space => SPatch.half
  | .cyl => Patch.half

def freq : (d : Page) → d.Chart → d.Vec → Mat d.dim d.dim
  | .space => SPatch.freq
  | .cyl => Patch.freq

/-- Symbol pulled to chart with frequency in chart coordinates. -/
def chartSym (d : Page) (s : d.Chart) (a : d.M → d.Vec → E) (x ξ : d.Vec) : E :=
  a (d.pt s x) (d.freq s x *ᵥ ξ)

end Page

section Kernel
variable [Period] (d : Page)

/-- Candidate continuous kernel, given by successive synthesis, first
output then input variable. -/
def kernel (X : d.Op I J) (x y : d.M) : Matrix J I ℂ :=
  Matrix.of fun j i =>
    conj (d.waves.fn₀ (fun k => conj (d.waves.fn (X.col (k,i)) x j)) y)

/-- Matrix of integral operator with given kernel. -/
def kernelOp (K : d.M → d.M → Matrix J I ℂ) : d.Op I J :=
  ⟨fun q p => d.waves.cf₀ (fun x =>
    conj (d.waves.cf₀ (fun y => conj (K x y q.2 p.2)) p.1)) q.1⟩

/-- The matrix has a continuous kernel. -/
structure RegularKernel (X : d.Op I J) : Prop where
  cont : Continuous (Function.uncurry (kernel d X))
  eq : kernelOp d (kernel d X) = X

/-- Pullback as half-density in each slot. -/
def chartKernel (s : d.Chart) (X : d.Op I J) (x y : d.Vec) : Matrix J I ℂ :=
  (d.half s x * d.half s y) • kernel d X (d.pt s x) (d.pt s y)

attribute [irreducible] kernel kernelOp

end Kernel

/-- Euclidean inverse Fourier transform (radian frequency). -/
def kernelIFT {m : ℕ} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : V m → E) (z : V m) : E :=
  ((((2 * Real.pi : ℝ) : ℂ) ^ m)⁻¹) • ∫ ξ, plusExp ξ z • a ξ

/-- Difference between actual chart kernel and principal expression.
Both have had the scale factor p^dim divided out. -/
def chartError [Period] [Fintype I] [Fintype J] (d : Page)
    (s : d.Chart) (p : ℝ) (X : d.Op I J) (a : d.Sym I J)
    (x y : d.Vec) : Matrix J I ℂ :=
  (p ^ d.dim)⁻¹ • chartKernel d s X x y -
    kernelIFT (d.chartSym s a x) (p • (x-y))

attribute [irreducible] kernelIFT chartError

section Criteria
variable [HPeriod]

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite Schwartz bounds. -/
def Fleet {m : ℕ} (b : Budget) (A : Hy ℝ) (n : ℕ) (a : Hy (V m → E)) : Prop :=
  ∀ ξ : Hy (V m), JetAt b n (A / (1 + ‖ξ‖) ^ n) a ξ

/-- Symbol decay, frequency smoothness and base regularity. Estimates use
frame frequencies even when testing the base dependence in charts.
Typically `k = 1` or `k = 2`; only the latter asks C¹¹ rather than Lipschitz. -/
structure Profile (d : Page) (b : Budget) (A r : Hy ℝ) (n k : ℕ)
    (a : Hy (d.M → d.Vec → E)) : Prop where
  fleet (x : Hy d.M) : Fleet b A n (a x)
  lip (x y : Hy d.M) : Fleet b (A * r * d.cdist x y) n (a x - a y)
  quad (hk : 2 ≤ k) (s : Hy d.Chart) (x y : Hy d.Vec)
      (hx : Ev (‖x‖ ≤ 1/8)) (hy : Ev (‖y‖ ≤ 1/8)) :
    Fleet b (A * r^2 * ‖y-x‖^2) n
      (fun ξ => a (d.pt s y) ξ - a (d.pt s x) ξ -
        fderiv ℝ (fun z => a (d.pt s z) ξ) x (y-x))
  diff (hk : 2 ≤ k) :
    Ev (∀ s x, ‖x‖ ≤ 1/8 → ∀ ξ, DifferentiableAt ℝ (fun z => a (d.pt s z) ξ) x)

end

variable [Fintype I] [Fintype J]

/-- Rapid off-diagonal decay at scale 1/p. -/
structure Swift (d : Page) (b : Budget) (A p : Hy ℝ) (n : ℕ)
    (X : Hy (d.Op I J)) : Prop where
  reg : Ev (RegularKernel d X)
  bound (x y : Hy d.M) :
    ‖kernel d X x y‖ ≲[b] A * p ^ d.dim / (1 + p * d.cdist x y) ^ n

/-- Single scale kernel criterion with prescribed principal profile.

Designed for p ≥ 1 and 1 ≤ r ≲ p. These inequalities are not part of
the definition. -/
structure Snap (d : Page) (b : Budget) (A p r : Hy ℝ) (n k : ℕ)
    (X : Hy (d.Op I J)) (a : Hy (d.Sym I J)) : Prop where
  swift : Swift d b A p n X
  profile : Profile d b A r n k a
  lead (s : Hy d.Chart) (c : ℝ) (hc : c < 1/8)
      (x y : Hy d.Vec) (hx : Ev (‖x‖ ≤ c)) (hy : Ev (‖y‖ ≤ c)) :
    ‖chartError d s p X a x y‖ ≲[b]
      A * (r/p) / (1 + p * ‖x-y‖) ^ n
  jet (hk : 2 ≤ k) (s : Hy d.Chart) (c : ℝ) (hc : c < 1/8)
      (x y h : Hy d.Vec) (hx : Ev (‖x‖ ≤ c)) (hy : Ev (‖y‖ ≤ c))
      (hxh : Ev (‖x+h‖ ≤ c)) (hyh : Ev (‖y+h‖ ≤ c)) :
    ‖chartError d s p X a (x+h) (y+h) - chartError d s p X a x y‖ ≲[b]
      A * (r/p)^2 * (1 + p * ‖h‖) / (1 + p * ‖x-y‖) ^ n

end Criteria

/-! ## Quantization using square mesh bumps -/

/-- Pull a spatial symbol to the torus (as in `Patch.toTor`). -/
def SPatch.toTor (s : SPatch) (d : V 3 → ℝ) : Page.space.Sym I J →ₗ[ℂ] MSym 3 I J where
  toFun a z := d (intoCube z.1) • Page.space.chartSym s a (intoCube z.1) z.2
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c a := funext fun z =>
    smul_comm _ c (Page.space.chartSym s a (intoCube z.1) z.2)

def SPatch.implant (s : SPatch) (d e : V 3 → ℝ) :
    MatOp (Λ 3 × I) (Λ 3 × J) →ₗ[ℂ] SOp I J where
  toFun A := (s.pull d)† ⊚ A ⊚ s.pull e
  map_add' _ _ := by rw [MatOp.add_mul, MatOp.mul_add]
  map_smul' _ _ := by rw [MatOp.smul_mul, MatOp.mul_smul]; rfl

/-- Spatial analogue of `leftRaw`. -/
def sleftRaw : Page.space.Sym I J →ₗ[ℂ] SOp I J :=
  ∑ i : Bool, (spChart i).implant spMesh spMesh ∘ₗ torLeft ∘ₗ (spChart i).toTor meshCap

/-- Raw quantization. -/
def Page.left [Period] : (d : Page) → (d.Sym I J →ₗ[ℂ] d.Op I J)
  | .space => sleftRaw
  | .cyl => leftRaw

/-- Quantization of a symbol with normalized frequency variable. -/
def snapQuant [Period] (d : Page) (p : ℝ) : d.Sym I J →ₗ[ℂ] d.Op I J :=
  d.left ∘ₗ {
    toFun := fun a x ξ => a x (p⁻¹ • ξ)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

attribute [irreducible] sleftRaw snapQuant

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
