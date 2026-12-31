module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.API

/-!
# The screen equation

This second API in the geodesic toolkit concerns the exact screen Jacobi
equation and the torque test for chirps (confer ADS rgeo). We use explicit coordinates and Hamiltonian mechanics to
get the screen equation without developing an abstract screen bundle formalism.

Assembly contract: `Geod.ScreenTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc DSL
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

/-! ## Chirp algebra -/

section Algebra
variable {A : Type} [Field A]

/-- Matrix with columns x, y. -/
def cols (x y : Vec2 A) : Mat2 A :=
  !![x 0, y 0; x 1, y 1]

/-- Extract a column. -/
def column (m : Mat2 A) (j : Fin 2) : Vec2 A := fun i => m i j

/-- Oriented area. -/
def det2 (x y : Vec2 A) : A := (cols x y).det

/-- Gram matrix under change of columns. -/
def mix (D g : Mat2 A) : Mat2 A := Dᵀ * g * D

namespace Chirp

/-- Matrix pairing. -/
def pair (m n : Mat2 A) : A := ∑ i, ∑ j, m i j * n i j

/-- Calibration q matrix. Q is an overall scale, D the change of columns. -/
def q (D : Mat2 A) (Q : A) : Mat2 A :=
  mix D⁻¹ !![0, 0; 0, Q]

/-- Calibration p matrix. P controls slope size and orientation. -/
def p (D : Mat2 A) (Q P : A) : Mat2 A :=
  mix D⁻¹ !![0, -Q*P/2; -Q*P/2, 0]

/-- Ratio in the Gram matrix F of a chosen pair of columns. -/
def shear (F : Mat2 A) : A := F 0 1 / F 0 0

/-- Numerator for shear derivative. -/
def numerator (F F' : Mat2 A) : A := F 0 0 * F' 0 1 - F 0 1 * F' 0 0

end Chirp
end Algebra

namespace Chirp
variable [Zoom]

structure Numbers (D g : Mat2 K) (Q P : K) : Prop where
  det : (mix D g).det = D.det ^ 2 * g.det
  q_symm : (q D Q).IsSymm
  p_symm : (p D Q P).IsSymm
  q_pair : pair g⁻¹ (q D Q) = Q * (mix D g) 0 0 / (mix D g).det
  p_pair : pair g⁻¹ (p D Q P) = Q * P * (mix D g) 0 1 / (mix D g).det
  ratio : Q ≠ 0 →
    pair g⁻¹ (p D Q P) / pair g⁻¹ (q D Q) = P * shear (mix D g)

end Chirp

open Chirp (numerator shear)

class ChirpAPI : Prop where
  numbers :
    ∀ [Zoom] {D g : Mat2 K}, g.IsSymm → g.det ≠ 0 → D.det ≠ 0 →
      ∀ Q P, Chirp.Numbers D g Q P
  dif_shear :
    ∀ [Zoom] {F : K → Mat2 K} {t : K}, HolAt F t → F t 0 0 ≠ 0 →
      difZ (fun s => shear (F s)) t 1 = numerator (F t) (difZ F t 1) / F t 0 0 ^ 2
  /-- Two-column torque test, in elementary algebraic form. Think of
  `X` as a Jacobi frame and `P` the corresponding momenta. The RHS needs
  nonconjugacy (the determinant) and turning of just the first column. -/
  torque :
    ∀ [Zoom] {g X P : Mat2 K}, g.IsSymm → (Xᵀ * P).IsSymm →
      numerator (mix X g) ((2 : K) • (Xᵀ * P)) =
        2 * X.det * det2 (g *ᵥ column X 0) (column P 0)

namespace Chirp
export ChirpAPI (numbers dif_shear torque)
end Chirp

/-! ## Screen tubes -/

section
variable [Zoom]

/-- A tube for expressing the screen equations along a shaft.

`time t` is affine time; `embed (t,z)` is a position, giving the central
trajectory when z=0 and two orthogonal-to-velocity directions there as
z varies. We allow a conformal weight making t itself an affine clock.
You can just work with unit weight and identity time. -/
structure Screen extends Shaft where
  time : K → K
  embed : K × Vec2 K → K4
  weight : K × Vec2 K → K
  /-- `weight (t,0)` times affine clock rate; constant. -/
  factor : K

abbrev State := Vec2 K × Vec2 K

/-- Screen symplectic pairing. -/
def bracket (x y : State) : K := x.1 ⬝ᵥ y.2 - y.1 ⬝ᵥ x.2

/-- Right-hand side of the Jacobi equation. -/
def jacField (A D R : Mat2 K) (x : State) : State :=
  let x' := A⁻¹ *ᵥ (x.2 - D *ᵥ x.1)
  (x', Dᵀ *ᵥ x' + R *ᵥ x.1)

namespace Screen
variable (o : Screen)

/-- Weighted metric pulled back to tube variations (not assumed
nondegenerate). -/
def pull (x u v : K × Vec2 K) : K :=
  o.weight x * bil (o.d.g (o.embed x)) (difZ o.embed x u) (difZ o.embed x v)

def axis (i : Fin 2) : K × Vec2 K := (0, Pi.single i 1)

def nullForm (x : K × Vec2 K) : K := o.pull x (1,0) (1,0)

def crossForm (i : Fin 2) (x : K × Vec2 K) : K := o.pull x (axis i) (1,0)

/-- Gram matrix of the screen axes. -/
def A (t : K) : Mat2 K :=
  Matrix.of fun i j => o.pull (t,0) (axis i) (axis j)

def D (t : K) : Mat2 K :=
  Matrix.of fun i j => difZ (o.crossForm i) (t,0) (axis j)

def R (t : K) : Mat2 K :=
  Matrix.of fun i j =>
    difZ (fun x => difZ o.nullForm x (axis i)) (t,0) (axis j) / 2

def jacField (t : K) : State → State :=
  Geod.jacField (o.A t) (o.D t) (o.R t)

/-- Project to screen coordinates. -/
def project (t : K) (v : K4) : Vec2 K :=
  (o.A t)⁻¹ *ᵥ
    (fun i => o.weight (t,0) * bil (o.g (o.time t)) (difZ o.embed (t,0) (axis i)) v)

/-- Screen coordinates for column U. -/
def xu (t : K) : Vec2 K :=
  o.project t (o.U (o.time t)).1

def xn (t : K) : Vec2 K :=
  o.project t (o.N (o.time t)).1

def xv (t : K) : Vec2 K :=
  o.project t (o.V (o.time t)).1

/-- Momentum variable `Y = A X' + D X`. -/
def y (x : K → Vec2 K) (t : K) : Vec2 K :=
  o.A t *ᵥ difZ x t 1 + o.D t *ᵥ x t

def state (x : K → Vec2 K) (t : K) : State :=
  (x t, o.y x t)

/-- Covariant momentum, differing by a symmetric adjustment. -/
def cov (x : K → Vec2 K) (t : K) : Vec2 K :=
  o.y x t + (2⁻¹ : K) • ((difZ o.A t 1 - o.D t - (o.D t)ᵀ) *ᵥ x t)

def pace (t : K) := difZ o.time t 1

def central (t : K) : Mat2 K := cols (o.xu t) (o.xn t)

def leaf (t : K) : Mat2 K := cols (o.xu t) (o.xv t)

/-- Placement along the trajectory. The cross coefficients vanish
on axis; i.e., the transverse coordinate vectors lie in the orthogonal
hyperplane to the velocity. -/
def centered (t : K) : Prop :=
  o.embed (t,0) = o.d.Z (o.ℓ,o.time t) ∧
  o.weight (t,0) * o.pace t = o.factor ∧
  ∀ i, o.crossForm i (t,0) = 0

structure Placed (t : K) : Prop where
  hol_time : HolAt o.time t
  hol_embed : HolAt o.embed (t,0)
  hol_weight : HolAt o.weight (t,0)
  germ : NearZ t {u | o.centered u}
  factor : o.factor ≠ 0
  det : (o.A t).det ≠ 0

/-- For through-solutions we ask also for lifting. -/
def probe (x : K × Vec2 K) := (o.embed x, o.weight x, o.d.g (o.embed x))

def carries (I : Set K) : Prop :=
  (∀ t ∈ I, o.Placed t) ∧
  LiftsOn o.time I ∧
  ∃ h : ℝ,
    LiftsOn o.probe {x | ∃ t ∈ I, x ∈ disc h (t,0)} ∧
    ∀ t ∈ I, Hol o.probe (disc h (t,0))

/-- The first-order Jacobi system at t. Equivalently, writing
Y = A X' + D X, we have Y' = Dᵀ X' + R X. -/
structure Column (t : K) (x : K → Vec2 K) : Prop where
  hol_x : HolAt x t
  hol_y : HolAt (o.y x) t
  ode : difZ (o.state x) t 1 = o.jacField t (o.state x t)

structure Facts (t : K) : Prop where
  zero : o.nullForm (t,0) = 0
  critical (v) : difZ o.nullForm (t,0) v = 0
  hol_a : HolAt o.A t
  hol_d : HolAt o.D t
  hol_r : HolAt o.R t
  symm_a : (o.A t).IsSymm
  symm_r : (o.R t).IsSymm
  pace : o.pace t ≠ 0
  weight : o.weight (t,0) ≠ 0
  decompose (v : K4) (hv : bil (o.g (o.time t)) (o.L (o.time t)) v = 0) :
    ∃ c : K,
      v = difZ o.embed (t,0) (0, o.project t v) + c • o.L (o.time t)
  u : o.Column t o.xu
  n : o.Column t o.xn
  v : o.Column t o.xv
  wr_un : bracket (o.state o.xu t) (o.state o.xn t) = o.factor * o.twist
  wr_uv : bracket (o.state o.xu t) (o.state o.xv t) = 0
  wr_nv : bracket (o.state o.xn t) (o.state o.xv t) = -(o.factor * o.kappa)
  central_gram : mix (o.central t) (o.A t) = o.weight (t,0) • o.C (o.time t)
  leaf_gram : mix (o.leaf t) (o.A t) = o.weight (t,0) • o.G (o.time t)
  det_iff : (o.jac (o.time t)).det ≠ 0 ↔ (o.central t).det ≠ 0
  at_launch : o.time t = 0 → o.xv t = o.xn t

/-- Identities requiring the central columns independent. -/
structure Mismatch (t : K) : Prop where
  leaf : o.leaf t = o.central t * o.change (o.time t)
  det : (o.leaf t).det = (o.central t).det * o.b (o.time t)
  vector :
    (o.tv * o.pace t) • o.project t (o.M (o.time t)) =
      difZ o.xv t 1 - o.a (o.time t) • difZ o.xu t 1 - o.b (o.time t) • difZ o.xn t 1

/-- Leaf momenta, covariant. -/
def momenta (t : K) : Mat2 K := cols (o.cov o.xu t) (o.cov o.xv t)

def weightedGram (t : K) := o.weight (t,0) • o.G (o.time t)

/-- Torque computation on the leaf columns in screen coordinates. -/
structure Torque (t : K) : Prop where
  symmetric : ((o.leaf t)ᵀ * o.momenta t).IsSymm
  dif : difZ o.weightedGram t 1 = (2 : K) • ((o.leaf t)ᵀ * o.momenta t)
  /-- Numerator for shear derivative *in affine time*. Allows
  a further change H of columns. -/
  num (H : Mat2 K) :
    let X := o.leaf t * H
    let P := o.momenta t * H
    let s := o.time t
    o.weight (t,0) ^ 2 * o.pace t *
        numerator (mix H (o.G s)) (mix H (difZ o.G s 1)) =
      2 * X.det * det2 (o.A t *ᵥ column X 0) (column P 0)

structure Solved (I : Set K) : Prop where
  lifts_a : LiftsOn o.A I
  lifts_d : LiftsOn o.D I
  lifts_r : LiftsOn o.R I
  u : SolvesZ o.jacField (o.state o.xu) I
  n : SolvesZ o.jacField (o.state o.xn) I
  v : SolvesZ o.jacField (o.state o.xv) I

end Screen
end

class ScreenAPI : Prop where
  facts :
    ∀ [Zoom] {h : ℝ} {w : Scale} {o : Screen} {t},
    o.Placed t → o.Ready h w (o.time t) → o.Facts t
  mismatch :
    ∀ [Zoom] {h : ℝ} {w : Scale} {o : Screen} {t},
    o.Placed t → o.Ready h w (o.time t) → (o.jac (o.time t)).det ≠ 0 →
      o.Mismatch t
  torque :
    ∀ [Zoom] {h : ℝ} {w : Scale} {o : Screen} {t},
    o.Placed t → o.Ready h w (o.time t) → o.Torque t
  solved :
    ∀ [Zoom] {h : ℝ} {w : Scale} {o : Screen} {I : Set K} {s},
    o.carries I → o.Ready h w s → MapsTo o.time I (uIcc 0 s) → o.Solved I

namespace Screen.Placed
export ScreenAPI (facts mismatch torque)
end Screen.Placed
namespace Screen.carries
export ScreenAPI (solved)
end Screen.carries

/-! ## Coordinate changes for geodesics

Here is a tool also for work in product coordinates. In a chart we
use a weight times the metric. Then energy zero is preserved by going
from chart to Cartesian coordinates; pushing forward the chart geodesic
field there gives the Cartesian field divided by the weight.
-/

section
variable [Zoom]

def jac4 (f : K4 → K4) (x : K4) : Mat4 K :=
  Matrix.of fun i j => difZ f x (Pi.single j 1) i

def cotangent (f : K4 → K4) (z : Phase K) : Phase K :=
  (f z.1, ((jac4 f z.1)⁻¹)ᵀ *ᵥ z.2)

structure Conformal (f : K4 → K4) (w : K4 → K) (g h : Background K) (x : K4) :
    Prop where
  hol_f : HolAt f x
  hol_w : HolAt w x
  hol_g : HolAt g (f x)
  det : (jac4 f x).det ≠ 0
  weight : w x ≠ 0
  regular : (g (f x)).det ≠ 0
  symm : NearZ (f x) {y | (g y).IsSymm}
  pull : NearZ x {y | h y = w y • ((jac4 f y)ᵀ * g (f y) * jac4 f y)}

structure Conformal.Law (f : K4 → K4) (w : K4 → K)
    (g h : Background K) (z : Phase K) : Prop where
  det : (h z.1).det ≠ 0
  hol : HolAt h z.1
  symm : (h z.1).IsSymm
  energy_eq : energy g (cotangent f z) = w z.1 * energy h z
  /-- Velocity comparison. -/
  velocity : vel g (cotangent f z) = w z.1 • difZ f z.1 (vel h z)
  /-- The geodesic fields agree up to controlled parametrization. -/
  field : energy h z = 0 →
    ham g (cotangent f z) = w z.1 • difZ (cotangent f) z (ham h z)
  hol_cotangent : HolAt (cotangent f) z
  symplectic (v v') :
    wr (difZ (cotangent f) z v) (difZ (cotangent f) z v') = wr v v'

end

class ConformalAPI : Prop where
  law :
    ∀ [Zoom] {f : K4 → K4} {w : K4 → K} {g h : Background K} {z : Phase K},
    Conformal f w g h z.1 → Conformal.Law f w g h z

namespace Conformal
export ConformalAPI (law)
end Conformal

class ScreenTheory : Prop where
  chirp : ChirpAPI
  screen : ScreenAPI
  conformal : ConformalAPI

attribute [instance] ScreenTheory.chirp ScreenTheory.screen ScreenTheory.conformal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod
