module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlag
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuct

/-!
# The principal propagator on a duct

Clock formulation with full flag transport. ERays.5 for Beam: leading
tensor transport on an aperture through many turns.

In namespace `Duct`; `Delivery` says the duct supports such
propagation. Theorems: DeliveryAPI.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct

set_option autoImplicit false

open ER Fourth

section
variable (d : Duct)

/-- Slice Jacobian. -/
def det (q : X 4) : ℝ :=
  |(jac d.emb q).det| / d.speed q

/-- The propagator along the aperture. Includes both the geometric
spreading and the gain from scale variation. Units of displacement.
To apply in the complexification use
`(d.prop ...).map Complex.ofReal *ᵥ h`. -/
def prop (k : Shape) (s : Frozen) (g : TenF) (a b : ℝ) (y : X 3) :
    Matrix k.Idx k.Idx ℝ :=
  let q := X.cons a y
  let r := X.cons b y
  Real.sqrt (d.det q / d.det r) • Action.R k s g
    (d.cyl q) (d.cyl r) (d.pose (d.emb q))

/-- Scalar factor converting the clock derivative to the derivative
along the ray in the transport operator, for the acceleration LHS. -/
def bulk (g : TenF) (q : X 4) : ℝ :=
  let x := d.emb q
  2 * (wp (g x)).ell.mv (d.cov x) 0 / d.speed q

/-- Generator in clock coordinates: terms at order iK on the LHS are
`bulk * (clock partial of displacement − gen × displacement)`. -/
def gen (k : Shape) (s : Frozen) (g : TenF) (q : X 4) : Matrix k.Idx k.Idx ℝ :=
  let x := d.emb q
  let A := k.wave s g x
  let dv := ∑ i, ∑ j, A.p.ell i j * pds [i, j] d.phase x
  (d.bulk g q)⁻¹ •
    ((∑ i, d.cov x i • A.b i) - dv • (1 : Matrix k.Idx k.Idx ℝ))

/-- Flux in label coordinates. -/
def flux (g : TenF) (q : X 4) : ℝ :=
  d.det q * Action.flux (g (d.emb q)) (d.cov (d.emb q))

/-- Scalar gain for TT propagation. -/
def gain (g : TenF) (a b : ℝ) (y : X 3) : ℝ :=
  let q := X.cons a y
  let r := X.cons b y
  Real.exp (d.cyl r - d.cyl q) * Real.sqrt (d.flux g q / d.flux g r)

/-- Parallel transport between arbitrary clock sections. -/
def parallel (g : TenF) (a b : ℝ) (y : X 3) : Mat 4 :=
  (d.par (tensor g) (X.cons b y)).mm (d.par (tensor g) (X.cons a y)).inv

end

open Ep

/-- Costs per derivative in start clock, end clock, label respectively. -/
def rates [Cur] (t₁ t₂ y : ℝ) : Unit ⊕ Unit ⊕ Fin 3 → ℝ
  | .inl _ => K.val ^ t₁
  | .inr (.inl _) => K.val ^ t₂
  | .inr (.inr _) => K.val ^ y

/-- Size bound on propagator before paying for derivatives.
For the reduced equations this includes the scale factor, and allows
loss of two full clock derivatives (for two strict changes of layer).
For the subsidiary systems the damping turns growth into decay. -/
def size [Cur] (k : Shape) (t u v : ℝ) : ℝ :=
  match k with
  | .red => K.val ^ (2 * t) * Real.exp (v - u)
  | .x | .c => Real.exp (-99 * (v - u))

/-- Conditions for propagation on an interior duct. Start with a
`Clear` duct at coarse costs (`K^z`); exact identities (including ODEs)
need only this quality of clearance. Sharper estimates assume
`Clear` or `Sound` at the desired precision as well.

Length and radius bounded above to subpowers. `damping` includes
ordinary control on the metric and Lyapunov norms (including inverses).
`scale` is the physical-scale prescription. `bounded` includes ordinary
control on tension `s.C` (higher derivative estimates then by
interpolation). `smooth` controls derivatives of auxiliary coefficients.
-/
structure Delivery [Epoch] (d : ℋ Duct) (s : ℋ Frozen) (g : ℋ TenF) : Prop where
  clear : Clear d (tensor g) z z
  length : K.Bd 0 (d.stop - d.birth)
  radius : K.Bd 0 d.radius
  damping : ∃ n : ℋ Action.NormsF, ∀ q : ℋ (X 4), Here d q →
    Ev (s.Damped g n (d.emb q) ∧ CAt 1 n (d.emb q)) ∧
    ordinary.Dom (Action.conditioning (g (d.emb q)) (n (d.emb q))) 1
  scale {q : ℋ (X 4)} : Here d q → Ev (Raw.z (s.a (d.emb q)) = -dtCov)
  bounded {q : ℋ (X 4)} : Here d q → ordinary.Dom (s.a (d.emb q), s.C g (d.emb q)) 1
  smooth {q : ℋ (X 4)} : Here d q →
    K.g.Sym ⊤ s.a (d.emb q) (fun _ => K.val ^ (0.81 * a)) 1 ∧
    K.g.Sym ⊤ s.f (d.emb q) (fun _ => K.val ^ (0.81 * a)) 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct
