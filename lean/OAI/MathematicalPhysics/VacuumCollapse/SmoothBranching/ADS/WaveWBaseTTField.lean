module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Dirac

/-!
# Free Weyl waves

ADS qres (positive and negative graviton, curling tensors),
qecho (doubled Dirac system). We operate on the Einstein static
cylinder, using right-frame components throughout. Spatial geometry
is the unit round 3-sphere.

* `TT.IsTT`, `TT.cotton`: smooth TT tensors, and the local differential
  map onto these tensors.
* `TT.d`: cylinder Dirac and `TT.q`: compatibility operator.
* `TT.Free` (chiral Weyl on the cylinder) and `TT.HalfFree` (matched
  pair of chiral Weyls on the half-cylinder). `TT.WeakFree`: the latter
  in Weyl-tensor format.
* `GravPair.field` and `GravPair.weyl`: chiral Weyl resp. both chiralities
  packed into a Weyl tensor in the same frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

namespace TT

/-! ## Spatial -/

def curl (f : S3 → CM 3) (p : S3) : CM 3 :=
  WCart.symcurl (f p) fun i => Qderiv i f p

def div (f : S3 → CM 3) (p : S3) : CV 3 :=
  WCart.div fun i => Qderiv i f p

/-- Infinitesimal rotation about axis i on two-tensor values.
Commutator with the cross product by the i-th unit vector. -/
def crossAction (i : Fin 3) (A : CM 3) : CM 3 :=
  WCart.xGen i * A - A * WCart.xGen i

/-- Tracefree symmetrized gradient. -/
def grad (v : S3 → CV 3) (p : S3) : CM 3 :=
  let A := of fun i j => Qderiv i v p j
  (2 : ℂ)⁻¹ • (A + Aᵀ) - (A.trace / 3) • 1

/-- Cotton-type operator. On symmetric tracefree tensors,
a signed multiple of the TT projection with weight proportional
to the cube-minus-first-power of the curl frequency. -/
def cotton (f : S3 → CM 3) : S3 → CM 3 :=
  curl (curl (curl f) - curl f + (4 : ℂ)⁻¹ • S3.lap f)

structure IsTT (f : S3 → CM 3) : Prop where
  smooth : Cm S3 ∞ f
  stf : ∀ p, IsSTF (f p)
  div_eq : div f = 0

/-- Inverse on TT tensors. -/
def ofCotton (f : S3 → CM 3) : S3 → CM 3 :=
  Classical.epsilon fun g => IsTT g ∧ cotton g = f

/-! ## Space-time -/

def jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ESU → E) (x : ESU) (i : Fin 4) : E :=
  Ederiv i f x

def d (χ : ℂ) (f : ESU → CM 3) (x : ESU) : WCart.RHS ℂ :=
  WCart.dirac χ (f x) (jet f x)

def q (χ : ℂ) (b : ESU → WCart.RHS ℂ) (x : ESU) : CV 3 :=
  WCart.compat χ (b x) (jet b x)

def flipO (p : S3) : CM 3 :=
  (Reflection.rot p).map Complex.ofReal

def flipB (b : ESU → WCart.RHS ℂ) (x : ESU) : WCart.RHS ℂ :=
  WCart.pullB (flipO x.2) (b (ESU.mirror x))

structure Free (f : ESU → CM 3) : Prop where
  smooth : Cm ESU ∞ f
  stf : ∀ x, IsSTF (f x)
  dirac : d Complex.I f = 0

/-- Free evolution of TT initial data from time zero, via the
conformal wave operator. -/
def evol (f : S3 → CM 3) (x : ESU) : CM 3 :=
  Complex.exp (-2 * Complex.I * (x.1 : ℝ)) •
    (S3.slopeSine x.1 f x.2 +
      Complex.I • S3.sine x.1 ((2 : ℂ) • f - curl f) x.2)

/-- Regularity through the wall is imposed separately on both
fields; no compatibility of jets is assumed, only the order zero
mirror matching. -/
structure HalfFree (p m : ESU → CM 3) : Prop where
  smooth_plus : ∀ x ∈ ESU.half, CmAt ESU ∞ p x
  smooth_minus : ∀ x ∈ ESU.half, CmAt ESU ∞ m x
  stf_plus : ∀ x ∈ ESU.half, IsSTF (p x)
  stf_minus : ∀ x ∈ ESU.half, IsSTF (m x)
  plus : ∀ x ∈ ESU.half, d Complex.I p x = 0
  minus : ∀ x ∈ ESU.half, d (-Complex.I) m x = 0
  matching : ∀ x, ESU.z x = 0 → p x = flip m x

def pack (f : ESU → CM 3) (x : ESU) : WCart.R4 ℂ :=
  WCart.both Complex.I (f x) (flip f x)

/-- Half-cylinder free Weyl tensor in the mirror class. -/
structure WeakFree (w : ESU → WCart.R4 ℂ) : Prop where
  smooth : ∀ x ∈ ESU.half, CmAt ESU ∞ w x
  isW : ∀ x ∈ ESU.half, WCart.IsW (w x)
  plus : ∀ x ∈ ESU.half, d Complex.I (WCart.chiral Complex.I ∘ w) x = 0
  minus : ∀ x ∈ ESU.half, d (-Complex.I) (WCart.chiral (-Complex.I) ∘ w) x = 0
  matching : ∀ x, ESU.z x = 0 →
    WCart.chiral Complex.I (w x) = flip (WCart.chiral (-Complex.I) ∘ w) x

end TT

namespace GravPair

/-- Doubled chiral field, compact cylinder. -/
def field (a : GravPair) : ESU → CM 3 :=
  Grav.polar a.1 (star a.2)

/-- Weyl tensor in the frame. -/
def weyl (a : GravPair) : ESU → WCart.R4 ℂ :=
  TT.pack (field a)

def wall (a : GravPair) : cyl → CM 3 :=
  TT.trace (field a)

/-- Read off the oscillator pair from the half-cylinder. -/
def ofWeyl (w : ESU → WCart.R4 ℂ) : GravPair :=
  Classical.epsilon fun a : GravPair => a.State ∧ Set.EqOn (weyl a) w ESU.half

end GravPair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
