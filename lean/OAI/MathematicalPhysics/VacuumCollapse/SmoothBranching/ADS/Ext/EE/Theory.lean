module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo

/-!
# Curvature and variation theory

`Theory` (assembly contract) gives, among other results:

* Bianchi identities, divergence formulas;
* first variation of the Einstein-Hilbert Lagrangian (F, Sec. A3);
* Lie derivative formulas including infinitesimal gauge covariance;
* wave form of the linearized operator;
* coordinate transformation identities;
* Weyl tensor and conformal identities (relevant e.g. for the echoes).

Everything holds over a commutative rational algebra. Some of the results are on the
level of pointwise jets already. Use with commuting derivations for the full theory.
See also `Algebra` for curvature symmetries and the principal symbol.

```
variable [EE.Theory]
-- D : EE.CoordD ...; hg : EE.IsMetric g; hΛ : D.IsConst Λ; hμ : D.IsVolume g μ
-- (D.facts hg).divDen_density hΛ hμ
```
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open scoped Matrix

variable {ι R S : Type} [Fintype ι] [DecidableEq ι]
variable [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-! ## Algebraic operations -/

/-- Second derivative in a plane wave. -/
def plane (p : ι → R) (h : Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  -(p i * p j) • h

def ricciAct (u r h : Matrix ι ι R) : Matrix ι ι R :=
  r * u * h + h * u * r

def riemannAct (u : Matrix ι ι R) (r : ι → ι → ι → ι → R) (h : Matrix ι ι R) :
    Matrix ι ι R :=
  Matrix.of fun i j => ∑ a, ∑ b, r i a j b * raise u h a b

/-- Kulkarni–Nomizu product. -/
def kul (g h : Matrix ι ι R) (i j k l : ι) : R :=
  g i k * h j l - g j k * h i l - g i l * h j k + g j l * h i k

/-- Algebraic curvature symmetries. -/
structure IsCurv (W : ι → ι → ι → ι → R) : Prop where
  skew_left (i j k l : ι) : W i j k l = -W j i k l
  skew_right (i j k l : ι) : W i j k l = -W i j l k
  swap (i j k l : ι) : W i j k l = W k l i j
  cyclic (i j k l : ι) : W i j k l + W i k l j + W i l j k = 0

section Curvature

variable (g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
  (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)

def linRiemann (i j k l : ι) : R :=
  ∑ a, (g i a * linRiemannUp u dg ddg h dh ddh a j k l +
    h i a * riemannUp u dg ddg a j k l)

/-- Schouten tensor (four dimensions). -/
def schouten : Matrix ι ι R :=
  (half : R) • ricci u dg ddg - (algebraMap ℚ R 12⁻¹ * scalar u dg ddg) • g

def linSchouten : Matrix ι ι R :=
  (half : R) • linRicci u dg ddg h dh ddh -
    (algebraMap ℚ R 12⁻¹ * linScalar u dg ddg h dh ddh) • g -
    (algebraMap ℚ R 12⁻¹ * scalar u dg ddg) • h

/-- Weyl tensor (four dimensions). -/
def weyl : ι → ι → ι → ι → R :=
  riemann g u dg ddg - kul g (schouten g u dg ddg)

def linWeyl : ι → ι → ι → ι → R :=
  linRiemann g u dg ddg h dh ddh -
    kul g (linSchouten g u dg ddg h dh ddh) -
    kul h (schouten g u dg ddg)

end Curvature

/-- Covariant derivative (covariant rank four). -/
def nablaFour (Γ : ι → ι → ι → R)
    (W : ι → ι → ι → ι → R) (dW : ι → ι → ι → ι → ι → R) (b i j k l : ι) : R :=
  dW b i j k l - ∑ a, (Γ a b i * W a j k l + Γ a b j * W i a k l +
    Γ a b k * W i j a l + Γ a b l * W i j k a)

/-- Lie derivative (covariant rank four). -/
def lieFour (X : ι → R) (dX : ι → ι → R)
    (W : ι → ι → ι → ι → R) (dW : ι → ι → ι → ι → ι → R) (i j k l : ι) : R :=
  ∑ a, (X a * dW a i j k l + dX i a * W a j k l + dX j a * W i a k l +
    dX k a * W i j a l + dX l a * W i j k a)

/-- Covariant derivative (covariant rank three). -/
def nablaThree (Γ : ι → ι → ι → R) (T : ι → Matrix ι ι R) (dT : ι → ι → Matrix ι ι R)
    (i j : ι) : Matrix ι ι R :=
  Matrix.of fun k l =>
    dT i j k l - ∑ a, (Γ a i j * T a k l + Γ a i k * T j a l + Γ a i l * T j k a)

/-- Komar potential from the covariant derivative of a vector. -/
def komar (μ : R) (u : Matrix ι ι R) (A : ι → ι → R) : Matrix ι ι R :=
  let K := u * Matrix.of A
  (-2 * μ) • (K - Kᵀ)

omit [DecidableEq ι] [Algebra ℚ R] in
theorem transpose_komar (μ : R) (u : Matrix ι ι R) (A : ι → ι → R) :
    (komar μ u A)ᵀ = -komar μ u A := by
  simp only [komar, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose, ← smul_neg, neg_sub]

/-! ## Coordinate changes

In pullbacks, columns of $J$ are images of basis vectors.
-/

def pull (J g : Matrix ι ι R) : Matrix ι ι R :=
  Jᵀ * g * J

def pullFour (J : Matrix ι ι R) (W : ι → ι → ι → ι → R) (i j k l : ι) : R :=
  ∑ a, ∑ b, ∑ c, ∑ d, J a i * J b j * J c k * J d l * W a b c d

def pullD (J : Matrix ι ι R) (dJ : ι → Matrix ι ι R) (g : Matrix ι ι R)
    (dg : ι → Matrix ι ι R) (i : ι) : Matrix ι ι R :=
  ((dJ i)ᵀ * g + Jᵀ * (∑ a, J a i • dg a)) * J + Jᵀ * g * dJ i

def pullDD (J : Matrix ι ι R) (dJ : ι → Matrix ι ι R) (ddJ : ι → ι → Matrix ι ι R)
    (g : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (i j : ι) : Matrix ι ι R :=
  let mi := ∑ a, J a i • dg a
  let mj := ∑ b, J b j • dg b
  let mij := ∑ b, (dJ i b j • dg b + J b j • (∑ a, J a i • ddg a b))
  ((ddJ i j)ᵀ * g + (dJ j)ᵀ * mi + ((dJ i)ᵀ * mj + Jᵀ * mij)) * J +
    ((dJ j)ᵀ * g + Jᵀ * mj) * dJ i +
    (((dJ i)ᵀ * g + Jᵀ * mi) * dJ j + Jᵀ * g * ddJ i j)

/-! ## Conformal changes

Weighted first and second derivatives: those of $z^{-2}g$, multiplied by $z^3$ and $z^4$
respectively. The formulas make sense also at $z=0$.
-/

def weightOne (z : R) (dz : ι → R) (g : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (i : ι) : Matrix ι ι R :=
  z • dg i - (2 * dz i) • g

def weightTwo (z : R) (dz : ι → R) (ddz g : Matrix ι ι R)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R) (i j : ι) : Matrix ι ι R :=
  z ^ 2 • ddg i j - (2 * z) • (ddz i j • g + dz j • dg i + dz i • dg j) +
    (6 * dz i * dz j) • g

def hess (Γ : ι → ι → ι → R) (dz : ι → R) (ddz : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of (nablaCov Γ dz (fun i j => ddz i j))

/-- Correction to the weighted Schouten tensor. -/
def conformalTerm (z : R) (dz : ι → R) (ddz g u : Matrix ι ι R) (dg : ι → Matrix ι ι R) :
    Matrix ι ι R :=
  z • hess (christ u dg) dz ddz - (half * (dz ⬝ᵥ (u *ᵥ dz))) • g

/-! ## Symmetry hypotheses for pointwise jets -/

structure IsSymmJet (h : Matrix ι ι R) (dh : ι → Matrix ι ι R)
    (ddh : ι → ι → Matrix ι ι R) : Prop where
  isSymm : h.IsSymm
  d_symm (i : ι) : (dh i).IsSymm
  dd_symm (i j : ι) : (ddh i j).IsSymm
  comm (i j : ι) : ddh i j = ddh j i

structure IsMetricJet (g : Matrix ι ι R) (dg : ι → Matrix ι ι R)
    (ddg : ι → ι → Matrix ι ι R) : Prop extends IsSymmJet g dg ddg where
  isUnit_det : IsUnit g.det

omit [Algebra ℚ R] in
lemma IsMetricJet.isMetric {g : Matrix ι ι R} {dg : ι → Matrix ι ι R}
    {ddg : ι → ι → Matrix ι ι R} (hg : IsMetricJet g dg ddg) : IsMetric g :=
  ⟨hg.isSymm, hg.isUnit_det⟩

structure IsJacJet (J : Matrix ι ι R) (dJ : ι → Matrix ι ι R)
    (ddJ : ι → ι → Matrix ι ι R) : Prop where
  isUnit_det : IsUnit J.det
  mixed (i j k : ι) : dJ i k j = dJ j k i
  dd_mixed (a i j k : ι) : ddJ a i k j = ddJ a j k i
  comm (i j : ι) : ddJ i j = ddJ j i

/-! ## Differential operators -/

namespace CoordD

variable (D : CoordD ι R)

def IsConst (a : R) : Prop :=
  ∀ i, D i a = 0

/-- Jacobian relating two systems of derivations. -/
structure Jac (D' : CoordD ι S) (φ : R →+* S) (J : Matrix ι ι S) : Prop where
  isUnit_det : IsUnit J.det
  mixed (i j k : ι) : D'.dm J i k j = D'.dm J j k i
  chain (i : ι) (f : R) : D' i (φ f) = ∑ a, J a i * φ (D a f)

def ds (z : R) (i : ι) : R :=
  D i z

def dds (z : R) : Matrix ι ι R :=
  Matrix.of (D.dv (D.ds z))

def dFour (W : ι → ι → ι → ι → R) (a i j k l : ι) : R :=
  D a (W i j k l)

def lieFour (X : ι → R) (W : ι → ι → ι → ι → R) : ι → ι → ι → ι → R :=
  EE.lieFour X (D.dv X) W (D.dFour W)

/-- Ordinary coordinate divergence. -/
def div (X : ι → R) : R :=
  ∑ i, D i (X i)

def komar (μ : R) (g : Matrix ι ι R) (X : ι → R) : Matrix ι ι R :=
  EE.komar μ g⁻¹ (D.nablaVec g X)

def weightOne (z : R) (g : Matrix ι ι R) : ι → Matrix ι ι R :=
  EE.weightOne z (D.ds z) g (D.dm g)

def weightTwo (z : R) (g : Matrix ι ι R) : ι → ι → Matrix ι ι R :=
  EE.weightTwo z (D.ds z) (D.dds z) g (D.dm g) (D.ddm g)

variable (g h : Matrix ι ι R)

def linRiemann : ι → ι → ι → ι → R :=
  EE.linRiemann g g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def schouten : Matrix ι ι R :=
  EE.schouten g g⁻¹ (D.dm g) (D.ddm g)

def linSchouten : Matrix ι ι R :=
  EE.linSchouten g g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

def weyl : ι → ι → ι → ι → R :=
  EE.weyl g g⁻¹ (D.dm g) (D.ddm g)

def linWeyl : ι → ι → ι → ι → R :=
  EE.linWeyl g g⁻¹ (D.dm g) (D.ddm g) h (D.dm h) (D.ddm h)

/-- Variation of `D.divCov g t` in $g$ (argument $t$ fixed). -/
def varDivCov (t : Matrix ι ι R) : ι → R :=
  EE.divCov (linInv g⁻¹ h) (D.christ g) t (D.dm t) + EE.divCov g⁻¹ (D.linChrist g h) t 0

/-- Variation of `D.divDen g t` in $g$ (argument $t$ fixed). -/
def varDivDen (t : Matrix ι ι R) : ι → R :=
  EE.divDen (D.linChrist g h) t 0

def nablaFour (W : ι → ι → ι → ι → R) : ι → ι → ι → ι → ι → R :=
  EE.nablaFour (D.christ g) W (D.dFour W)

def nablaThree (T : ι → Matrix ι ι R) : ι → ι → Matrix ι ι R :=
  EE.nablaThree (D.christ g) T (fun i j => D.dm (T j) i)

/-- Second covariant derivative of a covariant 2-tensor. -/
def second : ι → ι → Matrix ι ι R :=
  D.nablaThree g (D.nabla g h)

def secondCov (w : ι → R) (i j k : ι) : R :=
  D.nabla g (Matrix.of (D.nablaCov g w)) i j k

def hess (z : R) : Matrix ι ι R :=
  EE.hess (D.christ g) (D.ds z) (D.dds z)

/-- Rough wave operator. -/
def wave : Matrix ι ι R :=
  ∑ i, ∑ j, g⁻¹ i j • D.second g h i j

def waveCov (w : ι → R) : ι → R :=
  ∑ i, ∑ j, g⁻¹ i j • D.secondCov g w i j

def bGauge : ι → R :=
  D.divCov g (rev g g⁻¹ h)

def deform (w : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j => D.nablaCov g w i j + D.nablaCov g w j i

end CoordD

namespace CoordD

variable (D : CoordD ι R)

omit [Fintype ι] [DecidableEq ι] in
theorem dds_isSymm (z : R) : (D.dds z).IsSymm := by
  ext i j
  exact D.commute _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem isSymmJet {h : Matrix ι ι R} (hh : h.IsSymm) : IsSymmJet h (D.dm h) (D.ddm h) :=
  ⟨hh, fun i => hh.map (D i), fun i j => (hh.map (D j)).map (D i), D.ddm_comm h⟩

theorem isMetricJet {g : Matrix ι ι R} (hg : IsMetric g) :
    IsMetricJet g (D.dm g) (D.ddm g) :=
  ⟨D.isSymmJet hg.isSymm, hg.isUnit_det⟩

theorem Jac.isJacJet {D : CoordD ι R} {D' : CoordD ι S} {φ : R →+* S}
    {J : Matrix ι ι S} (hJ : D.Jac D' φ J) : IsJacJet J (D'.dm J) (D'.ddm J) :=
  ⟨hJ.isUnit_det, hJ.mixed, fun a i j k => congrArg (D' a) (hJ.mixed i j k), D'.ddm_comm J⟩

end CoordD

/-! ## Theory (assembly contract)

First pointwise jets: conformal formulas; then coordinate transformation.
Finally results with commuting derivations.
-/

set_option genSizeOf false
set_option genInjectivity false

/-- Conformal formulas, for `IsMetricJet g dg ddg`, `ddz.IsSymm`.
Here `w₁`, `w₂` stand for `weightOne`, `weightTwo` on that jet. -/
structure WeightFacts (z : R) (dz : ι → R) (ddz g : Matrix ι ι R)
    (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (w₁ : ι → Matrix ι ι R) (w₂ : ι → ι → Matrix ι ι R) : Prop where
  isMetricJet : IsMetricJet g w₁ w₂
  christ_weight (i j k : ι) :
    christ g⁻¹ w₁ i j k = z * christ g⁻¹ dg i j k -
      (1 : Matrix ι ι R) i j * dz k - (1 : Matrix ι ι R) i k * dz j + g j k * (g⁻¹ *ᵥ dz) i
  riemann_weight :
    riemann g g⁻¹ w₁ w₂ = z ^ 2 • riemann g g⁻¹ dg ddg +
      kul g (conformalTerm z dz ddz g g⁻¹ dg)
  ricci_weight :
    ricci g⁻¹ w₁ w₂ = z ^ 2 • ricci g⁻¹ dg ddg +
      ((Fintype.card ι : R) - 2) • conformalTerm z dz ddz g g⁻¹ dg +
      pair g⁻¹ (conformalTerm z dz ddz g g⁻¹ dg) • g
  einstein_weight (hd : Fintype.card ι = 4) (Λ : R) :
    einstein Λ g g⁻¹ w₁ w₂ = z ^ 2 • einstein 0 g g⁻¹ dg ddg +
      (2 : R) • conformalTerm z dz ddz g g⁻¹ dg +
      (Λ - 2 * pair g⁻¹ (conformalTerm z dz ddz g g⁻¹ dg)) • g
  schouten_weight (hd : Fintype.card ι = 4) :
    schouten g g⁻¹ w₁ w₂ = z ^ 2 • schouten g g⁻¹ dg ddg + conformalTerm z dz ddz g g⁻¹ dg
  weyl_weight (hd : Fintype.card ι = 4) :
    weyl g g⁻¹ w₁ w₂ = z ^ 2 • weyl g g⁻¹ dg ddg
  linWeyl_weight (hd : Fintype.card ι = 4) {h dh ddh} (hh : IsSymmJet h dh ddh) :
    linWeyl g g⁻¹ w₁ w₂ h (weightOne z dz h dh) (weightTwo z dz ddz h dh ddh) =
      z ^ 2 • linWeyl g g⁻¹ dg ddg h dh ddh

/-- Pointwise covariance of linearized curvatures. Here `q` is the pullback of `g`
and `k` of `h`. -/
structure PullVarFacts (J : Matrix ι ι R)
    (g : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (q : Matrix ι ι R) (dq : ι → Matrix ι ι R) (ddq : ι → ι → Matrix ι ι R)
    (h : Matrix ι ι R) (dh : ι → Matrix ι ι R) (ddh : ι → ι → Matrix ι ι R)
    (k : Matrix ι ι R) (dk : ι → Matrix ι ι R) (ddk : ι → ι → Matrix ι ι R) : Prop where
  isSymmJet : IsSymmJet k dk ddk
  linChrist_pull (i j l : ι) :
    ∑ a, J i a * linChrist q⁻¹ dq k dk a j l =
      ∑ b, ∑ c, J b j * J c l * linChrist g⁻¹ dg h dh i b c
  linRiemann_pull :
    linRiemann q q⁻¹ dq ddq k dk ddk = pullFour J (linRiemann g g⁻¹ dg ddg h dh ddh)
  linRicci_pull :
    linRicci q⁻¹ dq ddq k dk ddk = pull J (linRicci g⁻¹ dg ddg h dh ddh)
  linScalar_pull :
    linScalar q⁻¹ dq ddq k dk ddk = linScalar g⁻¹ dg ddg h dh ddh
  linWeyl_pull :
    linWeyl q q⁻¹ dq ddq k dk ddk = pullFour J (linWeyl g g⁻¹ dg ddg h dh ddh)
  linEinstein_pull (Λ : R) :
    linEinstein Λ q q⁻¹ dq ddq k dk ddk = pull J (linEinstein Λ g g⁻¹ dg ddg h dh ddh)
  linDensity_pull (Λ μ r : R) :
    J * linDensity Λ (r * μ) q q⁻¹ dq ddq k dk ddk * Jᵀ =
      r • linDensity Λ μ g g⁻¹ dg ddg h dh ddh
  linLagr_pull (Λ μ r : R) :
    linLagr Λ (r * μ) q⁻¹ dq ddq k dk ddk = r * linLagr Λ μ g⁻¹ dg ddg h dh ddh
  boundary_pull (μ r : R) :
    J *ᵥ boundary (r * μ) q⁻¹ dq k dk = r • boundary μ g⁻¹ dg h dh

/-- Pointwise covariance; `IsJacJet`, `IsMetricJet`. Here `q` is the pullback of `g`.
For densities we allow any volume multiplier $r$ (e.g., the determinant of $J$). -/
structure PullFacts (J : Matrix ι ι R) (dJ : ι → Matrix ι ι R) (ddJ : ι → ι → Matrix ι ι R)
    (g : Matrix ι ι R) (dg : ι → Matrix ι ι R) (ddg : ι → ι → Matrix ι ι R)
    (q : Matrix ι ι R) (dq : ι → Matrix ι ι R) (ddq : ι → ι → Matrix ι ι R) : Prop where
  isMetricJet : IsMetricJet q dq ddq
  inv_pull : J * q⁻¹ * Jᵀ = g⁻¹
  christ_pull (i j k : ι) :
    ∑ a, J i a * christ q⁻¹ dq a j k =
      (∑ b, ∑ c, J b j * J c k * christ g⁻¹ dg i b c) + dJ j i k
  riemann_pull : riemann q q⁻¹ dq ddq = pullFour J (riemann g g⁻¹ dg ddg)
  ricci_pull : ricci q⁻¹ dq ddq = pull J (ricci g⁻¹ dg ddg)
  scalar_pull : scalar q⁻¹ dq ddq = scalar g⁻¹ dg ddg
  weyl_pull : weyl q q⁻¹ dq ddq = pullFour J (weyl g g⁻¹ dg ddg)
  einstein_pull (Λ : R) : einstein Λ q q⁻¹ dq ddq = pull J (einstein Λ g g⁻¹ dg ddg)
  density_pull (Λ μ r : R) :
    J * density Λ (r * μ) q q⁻¹ dq ddq * Jᵀ = r • density Λ μ g g⁻¹ dg ddg
  lagr_pull (Λ μ r : R) : lagr Λ (r * μ) q⁻¹ dq ddq = r * lagr Λ μ g⁻¹ dg ddg
  lin {h dh ddh} (hh : IsSymmJet h dh ddh) :
    PullVarFacts J g dg ddg q dq ddq h dh ddh
      (pull J h) (pullD J dJ h dh) (pullDD J dJ ddJ h dh ddh)

namespace CoordD

/-- Curvature, Bianchi, action and wave identities. For any system `D` of commuting
derivations, given `IsMetric g`. -/
structure Facts (D : CoordD ι R) (g : Matrix ι ι R) : Prop where
  -- Differential Bianchi
  bianchi (a i j k l : ι) :
    D.nablaFour g (D.riemann g) a i j k l +
    D.nablaFour g (D.riemann g) k i j l a +
    D.nablaFour g (D.riemann g) l i j a k = 0
  contracted_bianchi (j k l : ι) :
    ∑ a, ∑ b, g⁻¹ a b * D.nablaFour g (D.riemann g) a b j k l =
      D.nabla g (D.ricci g) k j l - D.nabla g (D.ricci g) l j k
  bGauge_ricci : D.bGauge g (D.ricci g) = 0
  divCov_einstein {Λ} (hΛ : D.IsConst Λ) : D.divCov g (D.einstein Λ g) = 0
  divDen_density {Λ μ} (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) :
    D.divDen g (D.density Λ μ g) = 0
  -- Linearized divergence identities
  divCov_linEinstein {Λ} (hΛ : D.IsConst Λ) {h : Matrix ι ι R} (hh : h.IsSymm) :
    D.divCov g (D.linEinstein Λ g h) = -D.varDivCov g h (D.einstein Λ g)
  divDen_linDensity {Λ μ} (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ)
      {h : Matrix ι ι R} (hh : h.IsSymm) :
    D.divDen g (D.linDensity Λ μ g h) = -D.varDivDen g h (D.density Λ μ g)
  -- Divergence formulas
  divDen_raise {μ} (hμ : D.IsVolume g μ) (t : Matrix ι ι R) :
    D.divDen g (μ • raise g⁻¹ t) = μ • (g⁻¹ *ᵥ D.divCov g t)
  pair_lieCov {t : Matrix ι ι R} (ht : t.IsSymm) (X : ι → R) :
    pair t (D.lieCov X g) =
      2 * (D.div (t *ᵥ (g *ᵥ X)) - D.divDen g t ⬝ᵥ (g *ᵥ X))
  torque {Λ μ} (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) (X : ι → R) :
    pair (D.density Λ μ g) (D.lieCov X g) = 2 * D.div (D.density Λ μ g *ᵥ (g *ᵥ X))
  -- Action
  first_variation (Λ : R) {μ} (hμ : D.IsVolume g μ) {h : Matrix ι ι R} (hh : h.IsSymm) :
    D.linLagr Λ μ g h = pair (D.density Λ μ g) h + D.div (D.boundary μ g h)
  -- Lie variation
  linVol_lie {μ} (hμ : D.IsVolume g μ) (X : ι → R) :
    linVol μ g⁻¹ (D.lieCov X g) = D.div (μ • X)
  linRiemann_lie (X : ι → R) :
    D.linRiemann g (D.lieCov X g) = D.lieFour X (D.riemann g)
  linRicci_lie (X : ι → R) : D.linRicci g (D.lieCov X g) = D.lieCov X (D.ricci g)
  linScalar_lie (X : ι → R) : D.linScalar g (D.lieCov X g) = X ⬝ᵥ D.ds (D.scalar g)
  linWeyl_lie (X : ι → R) : D.linWeyl g (D.lieCov X g) = D.lieFour X (D.weyl g)
  linEinstein_lie {Λ} (hΛ : D.IsConst Λ) (X : ι → R) :
    D.linEinstein Λ g (D.lieCov X g) = D.lieCov X (D.einstein Λ g)
  linDensity_lie {Λ μ} (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) (X : ι → R) :
    D.linDensity Λ μ g (D.lieCov X g) = D.lieDen X (D.density Λ μ g)
  linLagr_lie {Λ μ} (hΛ : D.IsConst Λ) (hμ : D.IsVolume g μ) (X : ι → R) :
    D.linLagr Λ μ g (D.lieCov X g) = D.div (D.lagr Λ μ g • X)
  boundary_lie (Λ : R) {μ} (hμ : D.IsVolume g μ) (X : ι → R) (i : ι) :
    D.boundary μ g (D.lieCov X g) i =
      D.lagr Λ μ g * X i - 2 * (D.density Λ μ g *ᵥ (g *ᵥ X)) i +
        ∑ a, D a (D.komar μ g X a i)
  -- Commutators
  secondCov_comm (w : ι → R) (i j k : ι) :
    D.secondCov g w i j k - D.secondCov g w j i k =
      -∑ a, D.riemannUp g a k i j * w a
  second_comm (h : Matrix ι ι R) (i j k l : ι) :
    D.second g h i j k l - D.second g h j i k l =
      -∑ a, (D.riemannUp g a k i j * h a l + D.riemannUp g a l i j * h k a)
  -- Wave form
  linChrist_eq {h : Matrix ι ι R} (hh : h.IsSymm) :
    D.linChrist g h = EE.christ g⁻¹ (D.nabla g h)
  bGauge_eq (h : Matrix ι ι R) :
    D.bGauge g h = D.divCov g h - (half : R) • D.ds (pair g⁻¹ h)
  lieCov_eq (X : ι → R) : D.lieCov X g = D.deform g (g *ᵥ X)
  bGauge_deform (w : ι → R) :
    D.bGauge g (D.deform g w) = D.waveCov g w + D.ricci g *ᵥ (g⁻¹ *ᵥ w)
  linRicci_wave {h : Matrix ι ι R} (hh : h.IsSymm) :
    (2 : R) • D.linRicci g h =
      -D.wave g h + D.deform g (D.bGauge g h) +
        ricciAct g⁻¹ (D.ricci g) h - (2 : R) • riemannAct g⁻¹ (D.riemann g) h

/-- Conformal metric $z^{-2}g$, expressed via the weighted jets.
For `IsMetric g`, `z * w = 1`, `q = w ^ 2 • g`, `w₁ = D.weightOne z g`, `w₂ = D.weightTwo z g`. -/
structure ScaleFacts (D : CoordD ι R) (g : Matrix ι ι R) (z w : R) (q : Matrix ι ι R)
    (w₁ : ι → Matrix ι ι R) (w₂ : ι → ι → Matrix ι ι R) : Prop where
  isMetric : IsMetric q
  inv_scale : q⁻¹ = z ^ 2 • g⁻¹
  dm_scale : D.dm q = w ^ 3 • w₁
  ddm_scale : D.ddm q = w ^ 4 • w₂
  christ_scale : D.christ q = w • EE.christ g⁻¹ w₁
  riemann_scale : D.riemann q = w ^ 4 • EE.riemann g g⁻¹ w₁ w₂
  ricci_scale : D.ricci q = w ^ 2 • EE.ricci g⁻¹ w₁ w₂
  scalar_scale : D.scalar q = EE.scalar g⁻¹ w₁ w₂
  einstein_scale (Λ : R) : D.einstein Λ q = w ^ 2 • EE.einstein Λ g g⁻¹ w₁ w₂
  density_scale (Λ μ : R) : D.density Λ μ q = z ^ 2 • EE.density Λ μ g g⁻¹ w₁ w₂
  linChrist_scale (h : Matrix ι ι R) :
    D.linChrist q (w ^ 2 • h) = w • EE.linChrist g⁻¹ w₁ h (D.weightOne z h)
  boundary_scale (μ : R) (h : Matrix ι ι R) :
    D.boundary μ q (w ^ 2 • h) = z • EE.boundary μ g⁻¹ w₁ h (D.weightOne z h)
  isVolume {μ} (hμ : D.IsVolume g μ) : D.IsVolume q (w ^ Fintype.card ι * μ)
  weyl_scale (hd : Fintype.card ι = 4) : D.weyl q = w ^ 2 • D.weyl g
  linWeyl_scale (hd : Fintype.card ι = 4) {h : Matrix ι ι R} (hh : h.IsSymm) :
    D.linWeyl q (w ^ 2 • h) = w ^ 2 • D.linWeyl g h

/-- Covariance of linearized curvatures with respect to Jacobians. -/
structure JacVarFacts (D : CoordD ι R) (D' : CoordD ι S) (φ : R →+* S)
    (J : Matrix ι ι S) (g : Matrix ι ι R) (q : Matrix ι ι S)
    (h : Matrix ι ι R) (k : Matrix ι ι S) : Prop where
  isSymm : k.IsSymm
  linChrist_pull (i j l : ι) :
    ∑ a, J i a * D'.linChrist q k a j l =
      ∑ b, ∑ c, J b j * J c l * φ (D.linChrist g h i b c)
  linRiemann_pull :
    D'.linRiemann q k = pullFour J (fun a b c d => φ (D.linRiemann g h a b c d))
  linRicci_pull : D'.linRicci q k = pull J ((D.linRicci g h).map φ)
  linScalar_pull : D'.linScalar q k = φ (D.linScalar g h)
  linWeyl_pull :
    D'.linWeyl q k = pullFour J (fun a b c d => φ (D.linWeyl g h a b c d))
  linEinstein_pull (Λ : R) :
    D'.linEinstein (φ Λ) q k = pull J ((D.linEinstein Λ g h).map φ)
  linDensity_pull (Λ μ : R) (r : S) :
    J * D'.linDensity (φ Λ) (r * φ μ) q k * Jᵀ = r • (D.linDensity Λ μ g h).map φ
  linLagr_pull (Λ μ : R) (r : S) :
    D'.linLagr (φ Λ) (r * φ μ) q k = r * φ (D.linLagr Λ μ g h)
  boundary_pull (μ : R) (r : S) :
    J *ᵥ D'.boundary (r * φ μ) q k = r • (fun i => φ (D.boundary μ g h i))

/-- Covariance, for `D.Jac D' φ J`, `IsMetric g` and `q = pull J (g.map φ)`. -/
structure JacFacts (D : CoordD ι R) (D' : CoordD ι S) (φ : R →+* S)
    (J : Matrix ι ι S) (g : Matrix ι ι R) (q : Matrix ι ι S) : Prop where
  isMetric : IsMetric q
  inv_pull : J * q⁻¹ * Jᵀ = (g⁻¹).map φ
  dm_pull :
    D'.dm q = pullD J (D'.dm J) (g.map φ) (fun i => (D.dm g i).map φ)
  ddm_pull :
    D'.ddm q = pullDD J (D'.dm J) (D'.ddm J) (g.map φ)
      (fun i => (D.dm g i).map φ) (fun i j => (D.ddm g i j).map φ)
  christ_pull (i j k : ι) :
    ∑ a, J i a * D'.christ q a j k =
      (∑ b, ∑ c, J b j * J c k * φ (D.christ g i b c)) + D'.dm J j i k
  riemann_pull : D'.riemann q = pullFour J (fun a b c d => φ (D.riemann g a b c d))
  ricci_pull : D'.ricci q = pull J ((D.ricci g).map φ)
  scalar_pull : D'.scalar q = φ (D.scalar g)
  weyl_pull : D'.weyl q = pullFour J (fun a b c d => φ (D.weyl g a b c d))
  einstein_pull (Λ : R) : D'.einstein (φ Λ) q = pull J ((D.einstein Λ g).map φ)
  density_pull (Λ μ : R) (r : S) :
    J * D'.density (φ Λ) (r * φ μ) q * Jᵀ = r • (D.density Λ μ g).map φ
  lagr_pull (Λ μ : R) (r : S) : D'.lagr (φ Λ) (r * φ μ) q = r * φ (D.lagr Λ μ g)
  divDen_pull (t : Matrix ι ι R) :
    J *ᵥ D'.divDen q (J.det • (J⁻¹ * t.map φ * (J⁻¹)ᵀ)) =
      J.det • (fun i => φ (D.divDen g t i))
  isVolume {μ} (hμ : D.IsVolume g μ) : D'.IsVolume q (J.det * φ μ)
  lin {h : Matrix ι ι R} (hh : h.IsSymm) : JacVarFacts D D' φ J g q h (pull J (h.map φ))

end CoordD

/-- Assembly contract: Bianchi, action, wave and covariance formulas. -/
class Theory : Prop where
  weightFacts {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    {g : Matrix ι ι R} {dg ddg}
    (hg : IsMetricJet g dg ddg) (z : R) (dz : ι → R) {ddz : Matrix ι ι R} (hz : ddz.IsSymm) :
    WeightFacts z dz ddz g dg ddg (weightOne z dz g dg) (weightTwo z dz ddz g dg ddg)
  pullFacts {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    {J : Matrix ι ι R} {dJ ddJ}
    (hJ : IsJacJet J dJ ddJ) {g dg ddg} (hg : IsMetricJet g dg ddg) :
    PullFacts J dJ ddJ g dg ddg (pull J g) (pullD J dJ g dg) (pullDD J dJ ddJ g dg ddg)
  facts {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (D : CoordD ι R) {g} (hg : IsMetric g) : CoordD.Facts D g
  scaleFacts {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]
    (D : CoordD ι R) {g} (hg : IsMetric g) {z w : R} (hz : z * w = 1) :
    CoordD.ScaleFacts D g z w (w ^ 2 • g) (D.weightOne z g) (D.weightTwo z g)
  jacFacts {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    {D : CoordD ι R} {D' : CoordD ι S} {φ J}
    (hJ : D.Jac D' φ J) {g} (hg : IsMetric g) :
    CoordD.JacFacts D D' φ J g (pull J (g.map φ))

namespace IsMetricJet
export Theory (weightFacts)
end IsMetricJet

namespace IsJacJet
export Theory (pullFacts)
end IsJacJet

namespace CoordD
export Theory (facts scaleFacts)
namespace Jac
export Theory (jacFacts)
end Jac
end CoordD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
