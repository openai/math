module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Local
public import OAI.MathematicalPhysics.NewtonianGravity.Three.NormBaseDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Tensor

/-!
# Normalized-base analytic germs

Definitions: see subsequent files for proofs of the analyticity
and bounds on all the data defined here, and the basic exact algebraic identities
in normalized coordinates.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter

variable {ι : Type}

abbrev NGerm (D : Dim) (l : Filter ι) := LGerm l D.nbDom
abbrev AlphaGerm (l : Filter ι) := LGerm l (Set.univ : Set Alpha)

variable {D : Dim} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace NB

def q : NGerm D l ℝ := AGerm.safe (fun _ p ↦ p.q)
def yaw : NGerm D l D.NB := AGerm.safe (fun _ p ↦ p.yawField)
def inertia : NGerm D l ℝ := AGerm.safe (fun _ p ↦ p.spin.I)
def moment (m : ℕ) : NGerm D l ℂ := AGerm.safe (fun _ p ↦ p.moment m)

/-- Pure angular harmonic of charge m. -/
def Charge (m : ℤ) (f : NGerm D l ℂ) : Prop :=
  f.dir yaw = (Complex.I * m) • f

/-- Invariant under proper joint rotations, homogeneous under scaling. -/
def Invariant (w : ℤ) (f : NGerm D l E) : Prop :=
  ∀ᶠ z in (ADom.local l (D.nbDom ×ˢ D.nbDom)).filter, ∀ g : D.Symmetry,
    g.Diag → z.2.2 = g.nb z.2.1 →
    f.rep z.1 z.2.2 = g.factor ^ w • f.rep z.1 z.2.1

open ContinuousLinearMap

def projAlpha (D : Dim) : D.NB →L[ℝ] Alpha :=
  (fst ..).comp ((snd ..).comp (fst ..))

def alpha : NGerm D l Alpha :=
  .ofFun (fun _ ↦ projAlpha D) (.of_forall fun _ ↦ (projAlpha D).analyticAt _)

theorem alpha_rep : (alpha : NGerm D l Alpha).Rep (fun _ p ↦ p.alpha) := rfl

theorem alpha_into :
    (alpha : NGerm D l Alpha).Into id (ADom.local l Set.univ) := by
  apply alpha_rep.into_iff.mpr
  exact ADom.tendsto_local_map (g := projAlpha D) tendsto_id
    (fun _ _ ↦ (projAlpha D).continuous.continuousAt) (fun _ _ ↦ Set.mem_univ _)

/-- Lift a scalar observable on α alone. -/
def lift (D : Dim) {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] :
    AlphaGerm l R →ₐ[ℝ] NGerm D l R :=
  AGerm.pullAlg alpha_into

end NB

namespace NBScale.Valid
variable {s : ι → NBScale D}

-- explicitly bind h for dot notation
def tensor (_h : Valid s l) : Tensor (ADom.local l D.nbDom) :=
  .safe (fun i ↦ (s i).tensor)

def par (_h : Valid s l) : NGerm D l D.NBPar :=
  .safe (fun i ↦ (s i).par)

def base (_h : Valid s l) : NGerm D l D.Base :=
  .safe (fun i ↦ (s i).base)

def inputs (_h : Valid s l) : NGerm D l D.Inputs :=
  .safe (fun i ↦ (s i).inputs)

def sc (_h : Valid s l) : NGerm D l ℝ :=
  .safe (fun i ↦ (s i).sc)

def propField (_h : Valid s l) : NGerm D l D.NB :=
  .safe (fun i ↦ (s i).propField)

def scInv (_h : Valid s l) : NGerm D l ℝ :=
  .safe (fun i p ↦ ((s i).sc p)⁻¹)

def lam (_h : Valid s l) : NGerm D l ℝ :=
  AGerm.const (fun i ↦ (s i).dq) * NB.q

def j (_h : Valid s l) : AlphaGerm l ℝ :=
  .safe (fun i a ↦ ((s i).raw a).1)

/-- Derivative with respect to unscaled j. -/
def delta (_h : Valid s l) [CompleteSpace E] :
    AlphaGerm l E →ₗ[ℝ] AlphaGerm l E :=
  AGerm.dirL.flip (AGerm.const fun i ↦ (((s i).ell)⁻¹, 0))

end NBScale.Valid

/-! ## Slope of sensor observables -/

/-- Unit change in the (offset) spin. -/
def spinDirection (D : Dim) : D.NB :=
  ((0, (1, 0), 0), 0)

/-- Variation bound used to avoid measurement boundaries. -/
def ObsSlope (l : Filter ι) (s : ι → NBScale D) (q : ι → ℝ)
    (obs : ι → D.NB → ℝ) : Prop :=
  ∀ᶠ x in (ADom.local l D.nbDom).filter, x.2.q = q x.1 →
    (s x.1).ell ≤ |fderiv ℝ (obs x.1) x.2 (spinDirection D)|

end OAI.MathematicalPhysics.NewtonianGravity.Three
