module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Order
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic

/-!
# Dark fields on phase space ([V], Chapter J)

We use **aligned** interior coordinates. The metric `g` here and its
variation `w` are *rescaled* fields, i.e., before multiplying by
`exp (2 * logScale)`. The transform `y` is defined over future momenta:
the covector with spatial part `p` is future oriented. This flips the
signs of both the background covector and its eikonal variation relative
to [V].
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak

open ER

/-- An extended phase point (event, spatial momentum). -/
abbrev Z := X 4 × X 3

namespace Z

abbrev time (z : Z) := z.1 0

def ofPhase (t : ℝ) (p : Ray.Phase 3) : Z := (Ray.event t p, p.2)

abbrev phase (z : Z) : Ray.Phase 3 := (X.tail z.1, z.2)

variable (G : X 4 → Mat 4)

/-- Follow the Hamilton flow (used under suitable flowability hypotheses). -/
def atTime (z : Z) (t : ℝ) : Z :=
  ofPhase t (Ray.flow G 0 z.time t z.phase)

/-- Future-directed null covector. -/
def q (z : Z) := Ray.cov (G z.1) 0 z.2

/-- Dual vector, not normalized by coordinate time. -/
def l (z : Z) := Ray.vel (G z.1) 0 z.2

/-- Ray generating vector. -/
def ray (z : Z) : Z := ofPhase 1 (Ray.rhs G 0 z.time z.phase)

end Z

abbrev logScale (x : X 4) : ℝ := -x 0

/-- Linear phase from a spacetime vector field. -/
def qX (g : TenF) (v : VecF) (z : Z) : ℝ := z.q (tensor g) ⬝ᵥ v z.1

/-- Ray derivative; D in [V] J2. -/
def D (g : TenF) (f : Z → ℝ) (z : Z) : ℝ :=
  fderiv ℝ f z (z.ray (tensor g))

/-- Reduced Hamiltonian variation at fixed spatial momentum. -/
def varH (g w : TenF) (z : Z) : ℝ :=
  let l := z.l (tensor g);
  -(tensor w z.1).bil l l / (2 * l 0)

/-- Euler vector field in the momentum slots applied to f. -/
def euler (f : Z → ℝ) (z : Z) : ℝ := fderiv ℝ f z (0, z.2)

/-- The station metric, a dark metric variation, and its transform. -/
structure Dark where
  g : TenF
  w : 𝒲 TenF
  y : 𝒲 (Z → ℝ)

namespace Dark

variable (u : Dark)

abbrev G := tensor u.g

/-- The basic transport equation in distributions near z. -/
structure Reads (z : Z) : Prop where
  temporal : ∀ᶠ x in 𝓝 z.1, TemporalAt ⊤ u.G x
  nonzero : z.2 ≠ 0
  field : WAt u.w z.1
  transform : WAt u.y z
  eqn : WEq (D u.g u.y) (-varH u.g u.w) z

/-- Information on the transform needed at order zero. `WF` is on the representatives. -/
structure Valid (z : Z) : Prop extends u.Reads z where
  homogeneous : WEq (euler u.y) u.y z
  horizontal : ∀ ξ, WF u.y z ξ → ξ.2 = 0

/-- Distributionally equal to a smooth function locally. -/
def Smooth (z : Z) : Prop :=
  ∃ y : Z → ℝ, WEq u.y y z

/-- The darkness condition at ordinary ports (in its integrated
form: zero angular Hessian test means linear in the null covector). -/
def Linear (z : Z) : Prop :=
  ∃ v : VecF, (∀ᶠ x in 𝓝 z.1, CAt ⊤ v x) ∧ WEq u.y (qX u.g v) z

/-- Vacuum and linearized vacuum. -/
structure Vac (x : X 4) : Prop where
  value : einPhys logScale u.g =ᶠ[𝓝 x] 0
  variation : WEq (linEinPhys logScale u.g u.w) 0 x

end Dark

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
