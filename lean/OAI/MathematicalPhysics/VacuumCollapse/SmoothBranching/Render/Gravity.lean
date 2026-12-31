module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Gravitational operators on the cylinder

Normalized second order expressions, in global punctured Cartesian coordinates.
For the spacetime reduction of C-method type (manuscript Zb, Ma2, Xf1),
we work directly with metric and stress-density fields. All Euler and
divergence algebra is from `EAlg`. The operators here are local, commute
with dilations and use the physical connection, **not** the Levi-Civita
connection of a conformally rescaled metric.

* `grav`: Einstein density times radius squared.
* `divert`: compatible normalization of divergence on stresses.
* `gaugeC`, `gaugeZ`: factor the gauge term in the reduced equation. With the
  connection adapted to a regular station, `D Z` on gauge errors will be
  nonnegative elliptic with trivial kernel, used to recover Einstein's equations.
  The gauge is held fixed over variations in the same chart.

These operators on fields are marked irreducible to limit unintentional unfolding.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "U" => Mat 4 10

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rj1 (f : T → E) (x : T) : Jet1 E :=
  scaleJet1 (rad x) (j1 f x)

/-- Ordinary jet with derivatives scaled by powers of the radius. No derivative
falls on the radius. -/
def rj2 (f : T → E) (x : T) : Jet2 E :=
  scaleJet2 (rad x) (j2 f x)
end

/-! ## Gauge settings -/

def Block.A (b : Block) : M := symmMat b.1
def Block.B (b : Block) : N := symmMat b.2.1
def Block.gamma (b : Block) : U := b.2.2

def Block.Pos (b : Block) : Prop := b.A.PosDef ∧ b.B.PosDef

def BlockField.Pos (b : BlockField) : Prop :=
  ∀ ⦃x⦄, x ≠ 0 → (b x).Pos

/-- The connection is the metric connection. -/
def BlockField.Adapted (b : BlockField) (g : Tensor) : Prop :=
  ∀ ⦃x⦄, x ≠ 0 → (b x).gamma = chr (rj1 g x)

def canonical (g : Tensor) : BlockField :=
  Cyl.puncture fun x => (1, 1, chr (rj1 g x))

/-! ## Jet expressions -/

namespace Gravity

/-- Pure Hessian terms in the gravitational equation. -/
def prin (g : G) (h : Hess G) : G :=
  -(∑ i, ∑ j, einA g i j *ᵥ h i j)

/-- Remainder after linearization and updating the principal part. -/
def error (g : Jet2 G) (h : Jet1 G) : G :=
  ein 0 (g + (h, 0)) - ein 0 g - fderiv ℝ (ein 0) g (h, 0)

/-- Normalized divergence; `η` is gradient of the radius throughout (set it to zero
to work instead in physical normalization, i.e., freezing the radius function at one). -/
def dJet (η : T) (g s : Jet1 G) : T :=
  dvg g s - (2 : ℝ) • ∑ i, η i • (q i *ᵥ s.1)

/-- Divergence remainder after linearization. Independent of derivatives of stresses. -/
def dError (g : Jet1 G) (s : G) (h : Jet1 G) (t : G) : T :=
  (chr (g+h) - chr g) *ᵥ (s+t) - fderiv ℝ chr g h *ᵥ s

def zJet (η : T) (b : Block) (u : Jet1 T) : G :=
  b.B *ᵥ (b.gammaᵀ *ᵥ u.1 - ∑ i, (q i)ᵀ *ᵥ (u.2 i - η i • u.1))

def cTop (b : Block) (i : Ix) : U :=
  q i * b.B

def cLow (b : Jet1 Block) : U :=
  b.1.gamma * b.1.B + ∑ i, q i * (b.2 i).B

def cJet (b : Jet1 Block) (h : Jet1 G) : T :=
  b.1.A *ᵥ (cLow b *ᵥ h.1 + ∑ i, cTop b.1 i *ᵥ h.2 i)

end Gravity

open Gravity

/-! ## Field operators -/

/-- Radius squared times Einstein with both indices raised, densitized and
in stress coordinates. -/
def grav (g : Tensor) : Tensor :=
  Cyl.puncture fun x => ein 0 (rj2 g x)

def gravLin (g h : Tensor) : Tensor :=
  Cyl.puncture fun x => fderiv ℝ (ein 0) (rj2 g x) (rj2 h x)

def gravPrin (g h : Tensor) : Tensor :=
  Cyl.puncture fun x => prin (g x) (rj2 h x).2

/-- On a normalized stress `r² s`, returns `r³` times physical divergence of `s`. -/
def divert (g s : Tensor) : VField :=
  Cyl.puncture fun x => dJet (dir x) (rj1 g x) (rj1 s x)

/-- Variation only in the metric slot. -/
def divertLin (g h s : Tensor) : VField :=
  Cyl.puncture fun x => fderiv ℝ chr (rj1 g x) (rj1 h x) *ᵥ s x

/-- Gauge addition. For adapted gauge: `Z u = r² B killing(u / r)`. -/
def gaugeZ (b : BlockField) (u : VField) : Tensor :=
  Cyl.puncture fun x => zJet (dir x) (b x) (rj1 u x)

/-- Gauge detector. For adapted gauge: `C h = r A dvg(B h)`. -/
def gaugeC (b : BlockField) (h : Tensor) : VField :=
  Cyl.puncture fun x => cJet (rj1 b x) (rj1 h x)

attribute [irreducible] canonical grav gravLin gravPrin divert divertLin gaugeZ gaugeC

namespace Gravity

/-! ## Coefficients

For both the gravitational operator and the reduced one, we use the convention

  `L h = − A r²∂²h − B r∂h − C h.`

Coefficient input jets are normalized radius jets (`rj2`). Use plain
physical-coordinate jets and set `η = 0` to work in physical conventions. -/

def einB (g : Jet1 G) (i : Ix) : N :=
  samples fun v => -(fderiv ℝ (ein 0) (g, 0) ((0, Pi.single i v), 0))

def einC (g : Jet2 G) : N :=
  samples fun v => -(fderiv ℝ (ein 0) g ((v, 0), 0))

def fixA (b : Block) (i j : Ix) : N :=
  (cTop b i)ᵀ * b.A * cTop b j

def fixB (b : Jet1 Block) (j : Ix) : N :=
  let p := b.1
  (∑ i, (cTop p i)ᵀ * ((b.2 i).A * cTop p j + p.A * cTop (b.2 i) j)) +
  (cTop p j)ᵀ * p.A * cLow b - (p.B * p.gammaᵀ * p.A * cTop p j)

def cLowDer (η : T) (b : Jet2 Block) (i : Ix) : U :=
  let p := b.1.1
  let v := b.1.2
  (v i).gamma * p.B + p.gamma * (v i).B +
  ∑ j, (cTop (b.2 i j) j + η i • cTop (v j) j)

def fixC (η : T) (b : Jet2 Block) : N :=
  let p := b.1.1
  let c := p.A * cLow b.1
  (∑ i, (cTop p i)ᵀ *
    ((b.1.2 i).A * cLow b.1 + p.A * cLowDer η b i - η i • c)) -
  (p.B * p.gammaᵀ * c)

def linA (g : G) (b : Block) : Ix → Ix → N :=
  einA g + fixA b

def linB (g : Jet1 G) (b : Jet1 Block) : Ix → N :=
  einB g + fixB b

def linC (η : T) (g : Jet2 G) (b : Jet2 Block) : N :=
  einC g + fixC η b

attribute [irreducible] einB einC linA linB linC

/-- Gauge symbol for use with `EAlg.TT`. -/
def gaugeSymbol (b : Block) (ξ : T) : U :=
  ∑ i, ξ i • cTop b i

/-- On rescaling, also change the connection weight in blocks. -/
def scaleBlock (t : ℝ) (b : Block) : Block :=
  (b.1, b.2.1, t • b.2.2)

def scaleBlock1 (t : ℝ) (b : Jet1 Block) : Jet1 Block :=
  (scaleBlock t b.1, fun i => t • scaleBlock t (b.2 i))

def scaleBlock2 (t : ℝ) (b : Jet2 Block) : Jet2 Block :=
  (scaleBlock1 t b.1, fun i j => t^2 • scaleBlock t (b.2 i j))

/-! ## Algebraic stress correction

In the joint reduction we need the stress on the cap evolved to the
perturbed metric. There is an algebraic ansatz `s ↦ s + J h` inspired
by harmonic-map stresses. It makes the principal divergence error vanish
on Lorenz polarizations; even the derivative-quadratic error is then in
total derivative form (if the divergence is lowered). -/

/-- Lowered divergence, in bilinear form (no need even for nondegeneracy). -/
def dLower (η : T) (g s : Jet1 G) : T :=
  ∑ i, (mat (g.2 i) *ᵥ q i *ᵥ s.1 +
    mat g.1 *ᵥ q i *ᵥ (s.2 i - (2 * η i) • s.1) -
    Pi.single i ((s.1 ⬝ᵥ g.2 i) / 2))

def stressCorrection (g s h : G) : G :=
  let a := (mat g)⁻¹
  let s' := dualMat s
  dualTen (-(a * mat h * s' + s' * mat h * a) +
    ((s ⬝ᵥ h) / 2) • a + ((dualTen a ⬝ᵥ h) / 2) • s')

def stressJ (g s : G) : N :=
  samples (stressCorrection g s)

def stressDJ (g s : Jet1 G) (i : Ix) : N :=
  fderiv ℝ (Function.uncurry stressJ) (g.1, s.1) (g.2 i, s.2 i)

/-- Zeroth-order part of the linear divergence error. -/
def stressLinear (η : T) (g s : Jet1 G) : U :=
  samples fun h =>
    dLower η (h, 0) s +
    dLower η g (stressJ g.1 s.1 *ᵥ h, fun i => stressDJ g s i *ᵥ h)

def stressFlux (g s h : G) (i : Ix) : T :=
  let u := stressJ g s *ᵥ h
  mat h *ᵥ (q i *ᵥ u) - Pi.single i ((u ⬝ᵥ h) / 4)

/-- Quadratic error after extracting the divergence of `stressFlux`. -/
def stressLower (η : T) (g s : Jet1 G) (h : G) : T :=
  let u := stressJ g.1 s.1 *ᵥ h
  ∑ i, (Pi.single i (((stressDJ g s i *ᵥ h) ⬝ᵥ h) / 4)
    - (2 * η i) • (mat h *ᵥ q i *ᵥ u))

attribute [irreducible] dLower stressJ stressDJ stressLinear stressFlux stressLower

end Gravity

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
