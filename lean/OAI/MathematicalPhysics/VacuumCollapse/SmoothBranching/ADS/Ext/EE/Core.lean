module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Curvature polynomials and differential algebra

Here are the operators for Einstein density in the reflecting exterior construction.
Working over a commutative algebra over the rationals means the **same** formulas and
variation identities serve many purposes; in particular they apply to rings with
nilpotents and to formal series. Applications include the WKB machinery; see F, Sec. A2
(“The operator and phase labels”), A3 (“The action coefficient and its cuts”), and
ADS, bchirp (“Equations at successive frequency scales”).

* Metric $g$; inverse $u$.
* Volume factor $\mu$ (absolute square root of determinant in real signature).
* Cosmological constant $\Lambda$, e.g., $-3m^2$.
* Arrays: rank-two tensors as matrices, rank-three and higher tensors generally as
  curried functions. Indices are in any small finite type.
* Our curvature convention is such that the unit round sphere has positive scalar curvature;
  $R^i{}_{jkl}$, $\mathrm{Ric}_{jl}$ with Christoffels $\Gamma^i_{jk}$ in those orders.
  Covariant derivatives have differentiating index first.

The pointwise polynomials take not just the value $g$ but also $u$, the array $dg$
of first partials (order: $\partial_i g_{jk}$), and (if needed) $ddg$ of second partials
($\partial_i\partial_j g_{kl}$). No division. With a variation $h$, we analogously
take $dh$, $ddh$.

Given commuting derivations, the `CoordD` operators are defined simply by inserting
the actual derivatives into the pointwise polynomials; they take inverse by the
standard matrix operation.

All definitions here have no symmetry or non-degeneracy requirements; of course to
get curvature identities we will require symmetry and invertibility. And to reason
about the density we will want $\mu$ to differentiate compatibly (see `CoordD.IsVolume`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open scoped Matrix

variable {ι R : Type}
variable [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

/-- The image of $1/2$. -/
def half : R := algebraMap ℚ R 2⁻¹

/-- Fully contracted product, without conjugation. -/
def pair (a b : Matrix ι ι R) : R :=
  ∑ i, ∑ j, a i j * b i j

/-- Symmetric tensor product **without** $1/2$. -/
def sym (v w : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => v i * w j + w i * v j

/-- Trace reversal of a covariant rank-two tensor. -/
def rev (g u h : Matrix ι ι R) : Matrix ι ι R :=
  h - (half * pair u h) • g

/-- Raise indices, or lower (passing $g$ instead of $u$). -/
def raise (u h : Matrix ι ι R) : Matrix ι ι R :=
  u * h * u

/-- Variation of inverse. -/
def linInv (u h : Matrix ι ι R) : Matrix ι ι R :=
  -raise u h

/-- Variation of volume. -/
def linVol (μ : R) (u h : Matrix ι ι R) : R :=
  half * μ * pair u h

/-- Christoffel symbols, differentiating index second. -/
def christ (u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (i j k : ι) : R :=
  half * ∑ a, u i a * (dg j k a + dg k j a - dg a j k)

/-- Variation of Christoffels. -/
def linChrist (u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) : ι → ι → ι → R :=
  christ u dh + christ (linInv u h) dg

def dChrist (u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (ddg : ι → ι → Matrix ι ι R) (i : ι) : ι → ι → ι → R :=
  linChrist u dg (dg i) (ddg i)

/-- Exterior derivative term for curvature. -/
def curl (dΓ : ι → ι → ι → ι → R) (i j k l : ι) : R :=
  dΓ k i l j - dΓ l i k j

/-- Wedge product term for curvature. -/
def wedge (Γ Δ : ι → ι → ι → R) (i j k l : ι) : R :=
  ∑ a, (Γ i k a * Δ a l j - Γ i l a * Δ a k j)

/-- Curvature $R^i{}_{jkl}$. -/
def riemannUp (u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (ddg : ι → ι → Matrix ι ι R) : ι → ι → ι → ι → R :=
  curl (dChrist u dg ddg) + wedge (christ u dg) (christ u dg)

def riemann (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (ddg : ι → ι → Matrix ι ι R) (i j k l : ι) : R :=
  ∑ a, g i a * riemannUp u dg ddg a j k l

/-- Contraction of first with third index for Ricci. -/
def contract (W : ι → ι → ι → ι → R) : Matrix ι ι R :=
  Matrix.of fun j l => ∑ i, W i j i l

section Curvature

variable (Λ μ : R)
  (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)

def ricci : Matrix ι ι R :=
  contract (riemannUp u dg ddg)

def scalar : R :=
  pair u (ricci u dg ddg)

/-- Einstein tensor including $\Lambda$ term. -/
def einstein : Matrix ι ι R :=
  ricci u dg ddg + (Λ - half * scalar u dg ddg) • g

/-- Contravariant Einstein density, with the factor $2$. -/
def density : Matrix ι ι R :=
  (2 * μ) • raise u (einstein Λ g u dg ddg)

/-- Einstein-Hilbert Lagrangian including $\Lambda$ term. -/
def lagr : R :=
  -2 * μ * (scalar u dg ddg - 2 * Λ)

end Curvature

/-! Linearized operators, by the ordinary product rule. (For the Christoffels see above.) -/

def linRaise (u h t s : Matrix ι ι R) : Matrix ι ι R :=
  raise u s + linInv u h * t * u + u * t * linInv u h

section Variation

variable (Λ μ : R)
  (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
  (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

def linDChrist (i : ι) : ι → ι → ι → R :=
  linChrist u (ddg i) h (ddh i) +
    christ (linInv u (dg i)) dh +
    christ (-linRaise u h (dg i) (dh i)) dg

def linRiemannUp : ι → ι → ι → ι → R :=
  curl (linDChrist u dg ddg h dh ddh) +
    wedge (linChrist u dg h dh) (christ u dg) +
    wedge (christ u dg) (linChrist u dg h dh)

def linRicci : Matrix ι ι R :=
  contract (linRiemannUp u dg ddg h dh ddh)

def linScalar : R :=
  pair u (linRicci u dg ddg h dh ddh) + pair (linInv u h) (ricci u dg ddg)

def linEinstein : Matrix ι ι R :=
  linRicci u dg ddg h dh ddh +
    (Λ - half * scalar u dg ddg) • h -
    (half * linScalar u dg ddg h dh ddh) • g

def linDensity : Matrix ι ι R :=
  (2 * μ) • linRaise u h (einstein Λ g u dg ddg) (linEinstein Λ g u dg ddg h dh ddh) +
    density Λ (linVol μ u h) g u dg ddg

def linLagr : R :=
  -2 * μ * linScalar u dg ddg h dh ddh + lagr Λ (linVol μ u h) u dg ddg

/-- Divergence-boundary term $\Theta$ for Lagrangian variation. Convention
$\delta L=h:E+\partial\cdot\Theta$. -/
def boundary (i : ι) : R :=
  -2 * μ * ∑ a, ∑ b, (u a b * linChrist u dg h dh i a b - u i a * linChrist u dg h dh b a b)

end Variation

/-! Covariant derivatives (argument $\Gamma$ can be a general connection). -/

/-- Of a covariant rank-two tensor. -/
def nabla (Γ : ι → ι → ι → R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
    (i : ι) : Matrix ι ι R :=
  Matrix.of fun j k => dh i j k - ∑ a, (Γ a i j * h a k + Γ a i k * h j a)

/-- Of a covector. -/
def nablaCov (Γ : ι → ι → ι → R) (w : ι → R) (dw : ι → ι → R)
    (i j : ι) : R :=
  dw i j - ∑ a, Γ a i j * w a

/-- Of a vector. -/
def nablaVec (Γ : ι → ι → ι → R) (X : ι → R) (dX : ι → ι → R)
    (i j : ι) : R :=
  dX i j + ∑ a, Γ j i a * X a

/-- Divergence of covariant tensor. -/
def divCov (u : Matrix ι ι R) (Γ : ι → ι → ι → R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
    (i : ι) : R :=
  ∑ a, ∑ b, u a b * nabla Γ h dh a b i

/-- Divergence of contravariant density (with $\Gamma$ torsion-free). -/
def divDen (Γ : ι → ι → ι → R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
    (i : ι) : R :=
  (∑ a, dh a a i) + ∑ a, ∑ b, Γ i a b * h a b

/-- Lie derivative (rank-two covariant tensor). -/
def lieCov (X : ι → R) (dX : ι → ι → R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) :
    Matrix ι ι R :=
  Matrix.of fun i j => ∑ a, (X a * dh a i j + dX i a * h a j + dX j a * h i a)

/-- Lie derivative (rank-two contravariant density). -/
def lieDen (X : ι → R) (dX : ι → ι → R) (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) :
    Matrix ι ι R :=
  Matrix.of fun i j =>
    ∑ a, (X a * dh a i j + dX a a * h i j - dX a i * h a j - dX a j * h i a)

/-! Flat principal symbol (cf. F, A2). -/

def gaugeSymbol (u : Matrix ι ι R) (p : ι → R) (h : Matrix ι ι R) : ι → R :=
  h *ᵥ (u *ᵥ p) - (half * pair u h) • p

/-- Principal symbol of twice-Ricci ($\partial \mapsto ip$). -/
def ricciSymbol (u : Matrix ι ι R) (p : ι → R) (h : Matrix ι ι R) : Matrix ι ι R :=
  (p ⬝ᵥ (u *ᵥ p)) • h - sym p (gaugeSymbol u p h)

/-- Principal symbol normalized to unit volume ($\partial \mapsto ip$). -/
def symbol (g u : Matrix ι ι R) (p : ι → R) (h : Matrix ι ι R) : Matrix ι ι R :=
  raise u (rev g u (ricciSymbol u p h))

/-! Differential operators. -/

/-- A system of commuting derivations. -/
structure CoordD (ι R : Type) [CommRing R] [Algebra ℚ R] where
  der : ι → Derivation ℚ R R
  commute (i j : ι) (f : R) : der i (der j f) = der j (der i f)

instance : CoeFun (CoordD ι R) (fun _ => ι → Derivation ℚ R R) := ⟨CoordD.der⟩

structure IsMetric (g : Matrix ι ι R) : Prop where
  isSymm : g.IsSymm
  isUnit_det : IsUnit g.det

namespace CoordD

variable (D : CoordD ι R)

def dm (g : Matrix ι ι R) (i : ι) : Matrix ι ι R :=
  g.map (D i)

def ddm (g : Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  D.dm (D.dm g j) i

def dv (w : ι → R) (i j : ι) : R :=
  D i (w j)

/-- Compatibility condition for a volume density (we don't require nonzero).
Take $\mu^2 = \pm \det g$ in the usual case. -/
def IsVolume (g : Matrix ι ι R) (μ : R) : Prop :=
  ∀ i, D i μ = linVol μ g⁻¹ (D.dm g i)

section Curvature

variable (Λ μ : R) (g h : Matrix ι ι R)

def christ : ι → ι → ι → R :=
  EE.christ g⁻¹ (D.dm g)

def dChrist : ι → ι → ι → ι → R :=
  EE.dChrist g⁻¹ (D.dm g) (D.ddm g)

def riemannUp : ι → ι → ι → ι → R :=
  EE.riemannUp g⁻¹ (D.dm g) (D.ddm g)

def riemann : ι → ι → ι → ι → R :=
  EE.riemann g g⁻¹ (D.dm g) (D.ddm g)

def ricci : Matrix ι ι R :=
  EE.ricci g⁻¹ (D.dm g) (D.ddm g)

def scalar : R :=
  EE.scalar g⁻¹ (D.dm g) (D.ddm g)

def einstein : Matrix ι ι R :=
  EE.einstein Λ g g⁻¹ (D.dm g) (D.ddm g)

def density : Matrix ι ι R :=
  EE.density Λ μ g g⁻¹ (D.dm g) (D.ddm g)

def lagr : R :=
  EE.lagr Λ μ g⁻¹ (D.dm g) (D.ddm g)

def linChrist : ι → ι → ι → R :=
  EE.linChrist g⁻¹ (D.dm g) h (D.dm h)

def linDChrist : ι → ι → ι → ι → R :=
  EE.linDChrist g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def linRiemannUp : ι → ι → ι → ι → R :=
  EE.linRiemannUp g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def linRicci : Matrix ι ι R :=
  EE.linRicci g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def linScalar : R :=
  EE.linScalar g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def linEinstein : Matrix ι ι R :=
  EE.linEinstein Λ g g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def linDensity : Matrix ι ι R :=
  EE.linDensity Λ μ g g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def linLagr : R :=
  EE.linLagr Λ μ g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def boundary : ι → R :=
  EE.boundary μ g⁻¹ (D.dm g) h (D.dm h)

def nabla : ι → Matrix ι ι R :=
  EE.nabla (D.christ g) h (D.dm h)

def nablaCov (w : ι → R) : ι → ι → R :=
  EE.nablaCov (D.christ g) w (D.dv w)

def nablaVec (X : ι → R) : ι → ι → R :=
  EE.nablaVec (D.christ g) X (D.dv X)

def divCov : ι → R :=
  EE.divCov g⁻¹ (D.christ g) h (D.dm h)

def divDen : ι → R :=
  EE.divDen (D.christ g) h (D.dm h)

end Curvature

def lieCov (X : ι → R) (h : Matrix ι ι R) : Matrix ι ι R :=
  EE.lieCov X (D.dv X) h (D.dm h)

def lieDen (X : ι → R) (h : Matrix ι ι R) : Matrix ι ι R :=
  EE.lieDen X (D.dv X) h (D.dm h)

end CoordD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
