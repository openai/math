module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTreeAPICoreProject
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Dia.CommonEmptyGeoDiamondAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot

/-!
# Momentum-spinor formula

Positive chiral field in Minkowski diamonds, ADS `qquartic`. We work with
the compact cylinder normalization (`graviton`, see `WBase.Modes`).

* `plane`: its exact plane-wave integral formula, with conformal factors.
* `scalar_disk`: conformal scalar analogue.
* `corner_plane`: corresponding cubic wall trace as tangential Fourier
  pushforward, in collar frames.
* `lie_shape`: algebraic translation law, for a local ambient extension
  `shape` of this trace.

Core of the calculation: the real Gaussian integral with momentum phase
and holomorphic polarization (`gauss_beam`). `gauss_pol` records it for
normalized coherent states, including normalization inside the exponential;
useful also in any other normalization via the `Grav` API.

Spinors are columns, quaternion frame right-invariant, as in `Empty.Spin`.
In wall-centered diamonds the compactification factor is Ω = cos t − q₃
(subscript meaning third spatial axis, Lean index 2). We give formulas on
the full overlap Ω ≠ 0 (both signs).

`API` is the assembly contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open MeasureTheory Matrix
open Spin ADS.Tree
open scoped Real ComplexConjugate Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Momentum dotted with flat position in signature −+++. -/
def arg (X z : V 4) : ℝ := tang z ⬝ᵥ imQ X + Tree.rad z * X 3

def den (X : V 4) : CM 2 :=
  1 - Complex.I • dual X

/-- Unitary compactified Minkowski position by Cayley transform. -/
def cayley (X : V 4) : CM 2 :=
  (2 : ℂ) • (den X)⁻¹ - 1

def turn (b : Bool) : CM 2 :=
  if b then Grav.wallQuarter else 1

/-- Spin frame factor (flat to compact, not determinant-normalized). -/
def lift (b : Bool) (x : ESU) : CM 2 :=
  turn b * den (Dia.coord b x)

/-- Corner from chiral Weyl, evaluated on the oscillator wave.
The matrix between normals and tangents here is also a simple quarter turn. -/
def corner (a : GravOsc) (p : cyl) : CM 3 :=
  let C := graviton a (p.1, S3.equator p.2)
  let w := Complex.ofReal ∘ p.2.1
  let P := vecMulVec w w
  let J := P + Complex.I • (1 - P)
  (-2 / 3 : ℂ) • (Jᵀ * C * J)

def y (x : V 4) : V 3 := imQ (Dia.dcoord x)

/-- Local extension off the wall.
In particular use on distances where `dscale ≠ 0`. -/
def shape (a : GravOsc) (x : V 4) : CM 4 :=
  let J := (jacmat y x).map Complex.ofReal
  ((8 : ℂ) / 3 / Dia.dscale x) • (Jᵀ * wallPol a (y x) * J)

def generate (v : V 3) (a : GravOsc) : GravOsc :=
  fun z => Complex.I * ((tang z ⬝ᵥ v : ℝ) : ℂ) * a z

class API : Prop where
  arg_spin (X z : V 4) :
    star (asSpin z) ⬝ᵥ dual X *ᵥ asSpin z = (2 : ℂ) * arg X z
  det_den (X : V 4) :
    (den X).det = 2 * ((Dia.quad X : ℂ) + Complex.I * X 0)
  det_den_ne (X : V 4) : (den X).det ≠ 0
  cayley_unitary (X : V 4) : (cayley X)ᴴ * cayley X = 1

  det_den_coord {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) :
    (den (Dia.coord b x)).det = 2 * cis x.1 / Dia.scale b x
  cayley_coord {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) :
    cayley (Dia.coord b x) = cis (-x.1) • (turn b * (qmat x.2.1)ᴴ * turn b)
  dual_lor {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) (v : V 4) :
    dual (Dia.lor b x *ᵥ v) =
      ((Dia.scale b x : ℂ) / 2) • ((lift b x)ᴴ * dual v * lift b x)

  gauss_beam (X : V 4) (v w : CV 2) {f : CV 2 → ℂ}
      (hf : Differentiable ℂ f)
      (hi : Integrable fun z => Grav.beam v w z * f (asSpin z)) :
    ∫ z, Grav.beam v w z * cis (arg X z) * f (asSpin z) =
      4 * π^2 / (den X).det * Complex.exp (star w ⬝ᵥ cayley X *ᵥ v) *
        f ((2 : ℂ) • ((den X)⁻¹ *ᵥ v))


  gauss_pol (X x ξ : V 4) (A : CM 2) :
    (∫ z, (Grav.coherent x ξ z * cis (arg X z)) • pol (A *ᵥ asSpin z)) =
      let v := Grav.labelV (x, ξ)
      let w := Grav.labelW (x, ξ)
      (4 * π / (den X).det *
        Complex.exp (star w ⬝ᵥ cayley X *ᵥ v - (star v ⬝ᵥ v + star w ⬝ᵥ w)/2)) •
          pol (A *ᵥ ((2 : ℂ) • ((den X)⁻¹ *ᵥ v)))

  scalar_disk {a : GravOsc} (ha : Rapid a) :
    ∃ F : V 4 → ℂ, ContDiff ℝ ∞ F ∧
      Function.Periodic F (tx (2*π) 0) ∧
      ∀ x, Dia.dscale x ≠ 0 →
        (∫ z, a z * cis (arg (Dia.dcoord x) z)) = (Dia.dscale x : ℂ) * F x

  plane {a : GravOsc} (ha : Rapid a)
      {x : ESU} (hx : Dia.scale true x ≠ 0) :
    graviton a x =
      (cis (-2 * x.1) / (4 * Dia.scale true x)) •
        ∫ z, (a z * cis (arg (Dia.coord true x) z)) • pol (lift true x *ᵥ asSpin z)

  corner_plane {a : GravOsc} (ha : Rapid a)
      {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    corner a p =
      let J := (Dia.wallLor p).map Complex.ofReal
      ((8 : ℂ)/3 / (Dia.wallScale p : ℂ)^3) • (Jᵀ * wallPol a (Dia.wallMap p) * J)


  shape_wall {a : GravOsc} (ha : Rapid a)
      {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    let J := (Collar.frame 0 p.2.1).map Complex.ofReal
    Jᵀ * shape a (cylMap p) * J = Collar.block 0 0 0 (corner a p)

  rapid_generate {a : GravOsc} (ha : Rapid a) (v : V 3) : Rapid (generate v a)
  contDiffAt_shape {a : GravOsc} (ha : Rapid a)
      {x : V 4} (hx : Dia.dscale x ≠ 0) : ContDiffAt ℝ ∞ (shape a) x

  lie_shape {a : GravOsc} (ha : Rapid a)
      {x : V 4} (hx : Dia.dscale x ≠ 0)
      {X : V 4 → V 4} (hX : DifferentiableAt ℝ X x)
      {r : ℝ} (hr : fderiv ℝ Dia.dscale x (X x) = r * Dia.dscale x)
      {v : V 3} (hv : ∀ᶠ z in 𝓝 x, jacmat y z *ᵥ X z = v) :
    Ext.EE.Spot.lieCov (fun z => Complex.ofReal ∘ X z) (shape a) x +
      (r : ℂ) • shape a x = shape (generate v a) x

export API
  (arg_spin det_den det_den_ne cayley_unitary det_den_coord cayley_coord dual_lor
   gauss_beam gauss_pol scalar_disk plane corner_plane shape_wall rapid_generate
   contDiffAt_shape lie_shape)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
