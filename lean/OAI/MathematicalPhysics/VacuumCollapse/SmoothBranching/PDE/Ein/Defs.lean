module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal

/-!
# Local reduced Einstein equations

Definitions per Ha2.1. This module specifies the differential operators (all in finite
coordinates); the reduction identities are stated separately.

We work in **physical** metric variables. This is only the *local* equation, applicable
e.g. away from all actuators. We use the homogeneous gauge prescription; this also covers
the ordinary harmonic gauge as a special case.

## Main definitions

* `Settings` (finite-dimensional)
* `C` : constraint, a covector
* `F` : wave equation residual, principal coefficients `g⁻¹`
* `P` : lower-order source in that wave equation
* `Q` : lower-order linear source in the constraint wave equation

## Convention

Partial derivatives indexed first (e.g. `dg i a b`). Christoffels (`gamma`) upper index
first. Symmetrizations have weights (e.g. `1/2`). No sign assumptions in definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

local notation "Ix" => Fin 4
local notation "Vec" => V 4
local notation "M" => Mat 4 4

/-- Target covector, damping field (vector density), background connection. When
passing from Ha2.1 to this representation, absorb the factor depending on the reference
volume density into the damping field. -/
abbrev Settings := Vec × Vec × (Ix → M)

/-- Only the target nonzero. Set all settings to zero for harmonic gauge. -/
def target (b : Vec) : Settings := (b, 0, 0)

def damping (s : Settings) (g : M) : Vec :=
  ((Real.sqrt (Real.sqrt |g.det|))⁻¹) • s.2.1

def background (s : Settings) (k : Ix) : M := symmMat (s.2.2 k)

def contractGamma (g : M) (γ : Ix → M) : Vec :=
  fun k => ∑ i, ∑ j, g⁻¹ i j * γ k i j

def gaugeBase (s : Settings) (g : M) : Vec :=
  s.1 - g *ᵥ (contractGamma g (background s) + damping s g)

def gaugePrincipal (g : M) (dg : Ix → M) : Vec :=
  fun i => ∑ a, ∑ b, g⁻¹ a b * (dg a b i - dg i a b / 2)

def gauge (s : Settings) (g : M) (dg : Ix → M) : Vec :=
  gaugePrincipal g dg + gaugeBase s g

/-- Constraint one-form. -/
def C (S : Vec → Settings) (g : Vec → M) (x : Vec) : Vec :=
  gauge (S x) (g x) (grad g x)

/-- Christoffels from metric variables and first derivatives. -/
def gamma (g : M) (dg : Ix → M) (a : Ix) : M :=
  .of fun i j => ∑ b, g⁻¹ a b * (dg i j b + dg j i b - dg b i j) / 2

def symGrad (dc : Ix → Vec) : M := symmMat (.of dc)

/-!
The reduced equation in Ricci form is
`ricci - symGrad ∂C + feed C = 0`,
where `feed` incorporates the background connection and the trace reversal
of the damping term.
-/

def feedCol (s : Settings) (g : M) (k : Ix) : M :=
  let T := damping s g
  let t := g *ᵥ T
  let e : Vec := Pi.single k 1
  background s k +
    symmMat (.of fun i j => t i * e j - g i j * T k / 2)

def feed (s : Settings) (g : M) (c : Vec) : M :=
  ∑ k, c k • feedCol s g k

/-- Polynomial expressing Ricci in terms of Christoffels and their first derivatives. -/
def connectionRic (γ : Ix → M) (dγ : Ix → Ix → M) : M :=
  .of fun i j => ∑ a,
    (dγ a a j i - dγ j a a i + ∑ b, (γ a a b * γ b j i - γ a j b * γ b a i))

/-!
Compute the wave source by evaluating the reduced equation at vanishing second metric
derivatives.
-/

def ricLow (g : M) (dg : Ix → M) : M :=
  connectionRic (gamma g dg) fun i => fderiv ℝ (fun z => gamma z dg) g (dg i)

def dGaugeLow (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M) : Ix → Vec :=
  fun i => fderiv ℝ (fun z : Settings × M => gauge z.1 z.2 dg) (s, g) (ds i, dg i)

def P (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M) : M :=
  (2 : ℝ) • symmMat
    (ricLow g dg - symGrad (dGaugeLow s ds g dg) + feed s g (gauge s g dg))

/-- Reduced wave residual. Compared with Ha2, not normalized by the coefficient of
`∂t²`. -/
def F (S : Vec → Settings) (g : Vec → M) (x : Vec) : M :=
  wavePrincipal (g x)⁻¹ g x - P (S x) (grad S x) (g x) (grad g x)

/-! ### Constraint wave source -/

def dFeed (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M)
    (c : Vec) (dc : Ix → Vec) (i : Ix) : M :=
  feed s g (dc i) +
    ∑ k, c k • fderiv ℝ (fun z : Settings × M => feedCol z.1 z.2 k) (s, g) (ds i, dg i)

/-- Reconstruct Ricci in terms of `C`, its derivatives, and `F`. -/
def ricExpr (s : Settings) (g : M) (c : Vec) (dc : Ix → Vec) (f : M) : M :=
  symGrad dc - feed s g c - (1/2 : ℝ) • f

abbrev SourceVars := (Vec × (Ix → Vec)) × (M × (Ix → M))

def Qfun (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M)
    (z : SourceVars) : Vec :=
  let c := z.1.1
  let dc := z.1.2
  let f := z.2.1
  let df := z.2.2
  (2 : ℝ) •
    (ricExpr s g c dc f *ᵥ contractGamma g (gamma g dg) +
      gaugePrincipal g (dFeed s ds g dg c dc + (1/2 : ℝ) • df))

/-- Bundle `Qfun` (linear, so given by its own derivative) as a continuous linear map. -/
def Q (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M)
    : SourceVars →L[ℝ] Vec :=
  fderiv ℝ (Qfun s ds g dg) 0

theorem target_zero : target 0 = 0 := rfl

theorem background_target (b : Vec) : background (target b) = 0 := by
  funext k
  exact map_zero symmMat

theorem damping_target (b : Vec) (g : M) : damping (target b) g = 0 :=
  smul_zero _

theorem gaugeBase_target (b : Vec) (g : M) : gaugeBase (target b) g = b := by
  have h : contractGamma g 0 = 0 := by
    funext k
    simp [contractGamma]
  rw [gaugeBase, background_target, damping_target, h, add_zero,
      Matrix.mulVec_zero, sub_zero]
  rfl

theorem gauge_target (b : Vec) (g : M) (dg : Ix → M) :
    gauge (target b) g dg = gaugePrincipal g dg + b := by
  rw [gauge, gaugeBase_target]

theorem feed_zero (s : Settings) (g : M) : feed s g 0 = 0 := by
  simp [feed]

theorem feed_target (b : Vec) (g : M) (c : Vec) : feed (target b) g c = 0 := by
  have h (k) : feedCol (target b) g k = 0 := by
    simp only [feedCol, background_target, damping_target, Matrix.mulVec_zero, Pi.zero_apply,
      zero_mul, mul_zero, zero_div, sub_zero, zero_add]
    exact map_zero symmMat
  simp [feed, h]

theorem P_symm (s : Settings) (ds : Ix → Settings) (g : M) (dg : Ix → M) :
    (P s ds g dg).IsSymm :=
  (isSymm_symmMat _).smul _

open Filter
open scoped Topology

theorem C_congr {S S' : Vec → Settings} {g g' : Vec → M} {x : Vec}
    (hS : S =ᶠ[𝓝 x] S') (hg : g =ᶠ[𝓝 x] g') :
    C S g x = C S' g' x := by
  rw [C, C, grad_congr hg, hS.eq_of_nhds, hg.eq_of_nhds]

theorem F_congr {S S' : Vec → Settings} {g g' : Vec → M} {x : Vec}
    (hS : S =ᶠ[𝓝 x] S') (hg : g =ᶠ[𝓝 x] g') :
    F S g x = F S' g' x := by
  rw [F, F, wavePrincipal_congr _ hg, grad_congr hg, grad_congr hS,
      hS.eq_of_nhds, hg.eq_of_nhds]

theorem C_translate (S : Vec → Settings) (g : Vec → M) (c x : Vec) :
    C (fun y => S (y + c)) (fun y => g (y + c)) x = C S g (x + c) := by
  rw [C, C, grad_translate]

theorem F_translate (S : Vec → Settings) (g : Vec → M) (c x : Vec) :
    F (fun y => S (y + c)) (fun y => g (y + c)) x = F S g (x + c) := by
  rw [F, F, wavePrincipal_translate, grad_translate, grad_translate]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein
