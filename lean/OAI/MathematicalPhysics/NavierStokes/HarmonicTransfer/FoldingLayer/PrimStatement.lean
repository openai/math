module

public import OAI.Analysis.AsymptoticField.ConormalBounds.Algebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Route
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.NearlyInternalMeasure.Basic

/-!
# Torus labels for folding (Paper II A5)

The layer lives on the quotient of this torus, punctured around holes at the
four branch centers in the meridional torus. The remaining direction is
the angle about the axis. Use the cover with the evident actions to respect;
see also Long, meridional geometry.

Coordinates are adapted as $(u,θ,v)$ with $u,v$ along the two eigendirections,
$θ$ in turns, and with this order for convenience (the peculiar direction is
the last one). We use the Euclidean coordinates of $\mathbb R^3$ for the
physical space, not curvilinear.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.ConormalBounds
open OAI.Analysis.AsymptoticField.NearlyInternalMeasure
open OAI.Analysis.AsymptoticField.PlanarIsometry OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField Meridian Long Set
open scoped FastCol

variable [Scale]

abbrev Lab := AsymptoticVector3

/-- Meridian projection. -/
def foot : Lab →L[𝓡] Plane :=
  (ContinuousLinearMap.proj 0).smulRight eu +
  (ContinuousLinearMap.proj 2).smulRight ev

def loc (p : Plane) (θ : 𝓡) : Lab := ![u p, θ, v p]

def Period (h : Lab) : Prop := Deck (foot h) ∧ h 1 ∈ cInt

def Per {Y : Type} (f : Lab → Y) : Prop := ∀ x h, Period h → f (x + h) = f x

/-- Lift of negation to the revolved cover. -/
def blink (x : Lab) : Lab := ![-x 0, x 1, -x 2]

def Axisym {Y : Type} (f : Lab → Y) : Prop :=
  ∀ x (θ : 𝓡), f (x + θ • (asymptoticUnitVec 1 : Lab)) = f x

/-- Free torus lift of a meridian map, retaining the angle. -/
def cyl (g : Plane → Plane) (x : Lab) : Lab := loc (g (foot x)) (x 1)

/-- Leafwise direction in the material coordinates. -/
def leaf (b : Lab → 𝓡) (x : Lab) : Lab := ![1, 0, b x]

/-- Conormal alphabet at slope b and thickness $K^{-1}$. -/
def alf (b : Lab → 𝓡) (K : 𝓡) : Set (Lab → Lab) :=
  {leaf b, fun _ => asymptoticUnitVec 1, fun _ => K⁻¹ • asymptoticUnitVec 2}

/-- Periodic and conormal. -/
structure Con {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (b : Lab → 𝓡) (K : 𝓡) (f : Lab → Y) (A : ℝ) : Prop where
  reg : Regular f
  per : Per f
  co (x) : CoAt (alf b K) f x A

/-- Vertical derivative. -/
abbrev vv {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] (f : Lab → Y) :=
  cv (fun _ => asymptoticUnitVec 2) f

/-- A conormal frame. -/
structure Frame (b : Lab → 𝓡) (K : 𝓡) : Prop where
  large : 1 ≤ ‖K‖
  axis : Axisym b
  even : ∀ x, b (blink x) = b x
  con : Con b K b 1
  con_vv : Con b K (vv b) 1

def unit : CMeasure 𝓡 :=
  CIvl.vol ⟨0, 1, zero_le_one⟩

/-- Meridian torus volume in standard coordinates. -/
def square : CMeasure Plane := unit.prod unit

/-- Meridian mean. -/
def av (f : Lab → 𝓡) (θ : 𝓡) : 𝓡 :=
  square.intR (fun p => f (loc p θ))

/-- L² cost on the torus (used for exterior moments). -/
def mass (f : Lab → 𝓡) : ℝ :=
  Real.sqrt ‖unit.intR (av fun x => f x ^ 2)‖

/-- Ordinary smooth rate (possibly large), used to construct the primitive
before considering the layer estimates. -/
structure Coarse (r : ℝ) (f : Lab → 𝓡) (A : ℝ) : Prop where
  pos : 0 < r
  reg : Regular f
  per : Per f
  jet (x) : JetBound {d | ‖d‖ ≤ r} f x A

/-- Characterization of the primitive at a coarse rate. -/
structure IsPrim (f g : Lab → 𝓡) : Prop where
  reg : Regular g
  per : Per g
  av_zero : av g = 0
  vv_eq (x) : vv g x = f x - av f (x 1)

/-- Zero-mean vertical primitive, discarding the plane-average term. -/
def prim (f : Lab → 𝓡) : Lab → 𝓡 :=
  Classical.epsilon (IsPrim f)

/-- Vertical registration. -/
def slide (η : Lab → 𝓡) (x : Lab) : Lab :=
  x + η x • asymptoticUnitVec 2

/-!
## A layer at a node of the folding schedule

Meridional samples as in Paper II A5.2. We use a nonlinear stress as
in Stress. The marker $g$ lets us cut off the raw material
tangent in an advected fashion.
-/

/-- Revolve meridian area coordinates by θ turns. -/
def revolve (p : Plane) (θ : 𝓡) : AsymptoticVector3 :=
  ![csqrt (2 * p.1) * ccos (2 * cpi * θ), csqrt (2 * p.1) * csin (2 * cpi * θ), p.2]

namespace Route

variable (r : Route)

/-- Three-dimensional placement in physical coordinates at a node. -/
def place (j : 𝓡) (x : Lab) : AsymptoticVector3 :=
  revolve (r.Y j (foot x)) (x 1)

/-- Smooth clearance score. -/
def level (j : 𝓡) (x : Lab) : 𝓡 := r.score j (foot x)

end Route

structure Sample where
  /-- Transverse registration displacement. -/
  eta : Lab → 𝓡
  /-- Primitive $α\,du$. -/
  alpha : Lab → 𝓡
  /-- Material square-root weight. -/
  a : Lab → 𝓡
  /-- Factor for cutting off the material tangent. -/
  g : Lab → 𝓡

namespace Sample

def Site (s : Sample) (r : Route) (j : 𝓡) (x : Lab) : AsymptoticVector3 :=
  r.place j (slide s.eta x)

/-- Registered meridional vorticity coefficient. -/
def vort (s : Sample) (r : Route) (j : 𝓡) (x : Lab) : 𝓡 :=
  vv s.alpha x / (r.J * r.lam j * (1 + vv s.eta x))

/-- The sample describes a physical slice in node coordinates. -/
structure Represents (s : Sample) (r : Route) (j : 𝓡) (f : Raw) : Prop where
  cover : Function.support f ⊆ s.Site r j '' {x | 2 ≤ r.level j x}
  vort {x} (hx : 2 ≤ r.level j x) :
    f.ω (s.Site r j x) = s.vort r j x • O2.spin (s.Site r j x)
  tangent {x} (hx : 2 ≤ r.level j x) :
    f.W (s.Site r j x) = s.g x • O2.spin (s.Site r j x)
  weight {x} (hx : 2 ≤ r.level j x) : f.a (s.Site r j x) = s.a x

structure Plot (s : 𝓡 → Sample) : Prop where
  eta (x) : Disc fun z => (s z).eta x
  alpha (x) : Disc fun z => (s z).alpha x
  a (x) : Disc fun z => (s z).a x
  g (x) : Disc fun z => (s z).g x

/-- Regularity, symmetry and clearance conditions.
At node j we take $K=q_j λ_j P$ and $A=‖q_j‖^{-1}$. -/
structure Profile (s : Sample) (r : Route) (j : 𝓡)
    (b : Lab → 𝓡) (K : 𝓡) (clear : 𝓡) (A σ : ℝ) : Prop where
  eta : Con b K s.eta (σ * A)
  eta_v : Con b K (vv s.eta) σ
  alpha : Con b K s.alpha A
  a : Con b K s.a 1
  g : Con b K s.g 1
  ax_eta : Axisym s.eta
  ax_alpha : Axisym s.alpha
  ax_a : Axisym s.a
  ax_g : Axisym s.g
  odd_eta (x) : s.eta (blink x) = -s.eta x
  odd_alpha (x) : s.alpha (blink x) = -s.alpha x
  even_a (x) : s.a (blink x) = s.a x
  even_g (x) : s.g (blink x) = s.g x
  supp_eta {x} (hx : r.level j x < 8) : s.eta x = 0
  supp_alpha {x} (hx : r.level j x < clear) : vv s.alpha x = 0
  supp_a {x} (hx : r.level j x < clear) : s.a x = 0
  supp_g {x} (hx : r.level j x < clear) : s.g x = 0

/-- On the forcing set, the tangent is the true angular generator. -/
def Full (s : Sample) : Prop := ∀ x, s.a x ≠ 0 → s.g x = 1

theorem Represents.unique {s : Sample} {r : Route} {j : 𝓡} {f h : Raw}
    (hf : s.Represents r j f) (hh : s.Represents r j h) : f = h := by
  funext y
  by_cases hy : y ∈ s.Site r j '' {x | 2 ≤ r.level j x}
  · obtain ⟨x, hx, rfl⟩ := hy
    exact Prod.ext ((hf.vort hx).trans (hh.vort hx).symm) (Prod.ext
      ((hf.tangent hx).trans (hh.tangent hx).symm)
      ((hf.weight hx).trans (hh.weight hx).symm))
  · have hf0 : f y = 0 := by_contra fun h => hy (hf.cover h)
    have hh0 : h y = 0 := by_contra fun h => hy (hh.cover h)
    exact hf0.trans hh0.symm

end Sample

/-!
## Tangencies through folding

The triangularity of the modified cat maps in the geometric schedule
(`Route`, Paper II A5.1) gives quantitative transport of the conormal
alphabets through the entire folding stage. This file specifies what the
dynamics needs before and after solving through this stage.

* `Tube`: an evolved frame and transport between any pair of indices,
  allowing direct propagation of increments to any later index, also
  clearance and mass estimates for this operation.
* After solving with transverse registration, return to the original
  labels via `Sample.restore`. The fold and the corresponding transport
  of a horizontal primitive α give an extra decay for a second primitive,
  in spite of the increments along the solution (`Tube.Evolves`). The
  result can use a frame fixed across perturbations (by restoring the
  frame using just **one reference solution**); also preservation of
  analytic families from before to after restoring (provided the shift
  variation respects the fine scale).

-/

def Route.rate (r : Route) (P i : 𝓡) : 𝓡 := r.q i * r.lam i * P

abbrev Route.fwd (r : Route) (i : 𝓡) : Lab → Lab := cyl (r.G i)

structure Tube (r : Route) (P : 𝓡) where
  /-- Evolved slope. -/
  b : 𝓡 → Lab → 𝓡
  /-- Map from labels at j back to labels at i. -/
  pull : 𝓡 → 𝓡 → Lab → Lab

namespace Tube

variable {r : Route} {P : 𝓡}

abbrev Layer (t : Tube r P) (i : 𝓡) (f : Lab → 𝓡) (A : ℝ) : Prop :=
  Con (t.b i) (r.rate P i) f A

/-- Structural conditions for following the primitive. -/
structure Good (t : Tube r P) : Prop where
  route : r.Good
  b_ni : NearlyInternalOn (Function.uncurry t.b) (r.nodes ×ˢ univ)
  pull_ni : NearlyInternalOn (fun p => t.pull p.1.1 p.1.2 p.2) ((r.nodes ×ˢ r.nodes) ×ˢ univ)
  frame {i} (hi : i ∈ r.nodes) : Frame (t.b i) (r.rate P i)
  push {i} (hi : i ∈ r.steps) (x) :
    cv (leaf (t.b i)) (r.fwd i) x = r.B i • leaf (t.b (i + 1)) (r.fwd i x)
  self {i} (hi : i ∈ r.nodes) (x) : t.pull i i x = x
  comp {i j k} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hk : k ∈ r.nodes) (x) :
    t.pull i j (t.pull j k x) = t.pull i k x
  pull_succ {i} (hi : i ∈ r.steps) : t.pull (i + 1) i = r.fwd i

  small (hq : 1 < ‖r.q r.N‖) (x) : |t.b r.N x| ≤ 0.1
  reg {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) : Regular (t.pull i j)
  neg {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    t.pull i j (blink x) = blink (t.pull i j x)

  theta {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) (θ : 𝓡) :
    t.pull i j (x + θ • asymptoticUnitVec 1) = t.pull i j x + θ • asymptoticUnitVec 1
  periodic {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) {h} (hh : Period h) :
    Period (t.pull i j (x + h) - t.pull i j x)
  clear {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
      {m} (hm : m ∈ Icc 2 100) {x} (hx : m ≤ r.level i (t.pull i j x)) :
    m ≤ r.level j x
  con {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
      {f A} (hf : t.Layer i f A) :
    t.Layer j (fun x => f (t.pull i j x)) A
  mass_le {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
      {f A} (hf : t.Layer i f A) :
    mass (fun x => f (t.pull i j x)) ≤ (‖r.q j‖ / ‖r.q i‖) * mass f
  vertical {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (x) :
    ∃ a : 𝓡, vv (t.pull i j) x = a • asymptoticUnitVec 2
  vertical_clear {i j} (hi : i ∈ r.nodes) (hj : j ∈ r.nodes) (hij : i ≤ j)
      {x} (hx : 2 ≤ r.level i (t.pull i j x)) :
    vv (t.pull i j) x = (r.rate P j / r.rate P i) • asymptoticUnitVec 2

/-- Conditions needed to get the sharp second primitive from a sequence
of samples through the folds. `eta_change` and `alpha_change` are bounds
on increments, in the unfolded coordinates (η_v naturally carries
no step factor). -/
structure Evolves (t : Tube r P) (σ : ℝ) (s : 𝓡 → Sample) : Prop where
  profile {i} (hi : i ∈ r.nodes) :
    (s i).Profile r i (t.b i) (r.rate P i) 60 ‖r.q i‖⁻¹ σ
  eta_ni : NearlyInternalOn (fun p => (s p.1).eta p.2) (r.nodes ×ˢ univ)
  alpha_ni : NearlyInternalOn (fun p => (s p.1).alpha p.2) (r.nodes ×ˢ univ)
  eta_change {i} (hi : i ∈ r.steps) (x) :
    ‖vv (s (i + 1)).eta (r.fwd i x) - vv (s i).eta x‖ ≤ ‖r.q i‖⁻¹
  alpha_change {i} (hi : i ∈ r.steps) (x) :
    ‖r.B i * (s (i + 1)).alpha (r.fwd i x) - (s i).alpha x‖ ≤ ‖r.q i‖⁻¹ ^ 2

end Tube

def unslide (η : Lab → 𝓡) : Lab → Lab := Function.invFun (slide η)

namespace Sample

def restore (s : Sample) : Sample :=
  ⟨0, s.alpha ∘ unslide s.eta, s.a ∘ unslide s.eta, s.g ∘ unslide s.eta⟩

/-- Slope after undoing the registration. -/
def unslope (s : Sample) (b : Lab → 𝓡) : Lab → 𝓡 :=
  (b + cv (leaf b) s.eta) ∘ unslide s.eta

/-- End result of restoration at the terminal node. -/
structure Terminal (s : Sample) (r : Route) (b : Lab → 𝓡) (K : 𝓡) : Prop where
  eta_zero : s.eta = 0
  profile : s.Profile r r.N b K 50 ‖r.q r.N‖⁻¹ 0
  second : Con b K (prim s.alpha) (‖r.q r.N‖⁻¹ ^ 2)

end Sample

namespace Tube
variable {r : Route} {P : 𝓡}

/-- Terminal sample before restoring. -/
def Last (t : Tube r P) (σ : ℝ) (s : Sample) : Prop :=
  ∃ g, t.Evolves σ g ∧ s = g r.N

/-- API at the terminal node. -/
structure Restores (t : Tube r P) (σ : ℝ) : Prop where
  frame {s} (hs : t.Last σ s) :
    Frame (s.unslope (t.b r.N)) (r.rate P r.N)
  small (hq : 1 < ‖r.q r.N‖) {s} (hs : t.Last σ s) (x) :
    |s.unslope (t.b r.N) x| ≤ 1 / 4
  terminal {s s₀} (hs : t.Last σ s) (h₀ : t.Last σ s₀)
      (hc : ∀ x, ‖s.eta x - s₀.eta x‖ ≤ ‖r.rate P r.N‖⁻¹) :
    s.restore.Terminal r (s₀.unslope (t.b r.N)) (r.rate P r.N)
  rep {s} (hs : t.Last σ s) {f} (hf : s.Represents r r.N f) :
    s.restore.Represents r r.N f

  plot {s} (hs : ∀ z, ‖z‖ < 1 → t.Last σ (s z))
      (hp : Sample.Plot s)
      (hc : ∀ z, ‖z‖ < 1 → ∀ x, ‖(s z).eta x - (s 0).eta x‖ ≤ ‖r.rate P r.N‖⁻¹) :
    Sample.Plot (fun z => (s z).restore)

end Tube

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
