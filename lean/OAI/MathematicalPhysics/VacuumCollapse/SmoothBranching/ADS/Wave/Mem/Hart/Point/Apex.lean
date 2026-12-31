module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapForce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartTrapGal

/-!
# Further point-trap results

Reflecting proof. Interface for more of the point calculation, for use in
solving the stationary problem in a chamber (ADS §§hmem, hcell).

* The Cartesian state of the limiting trap, including its transverse
  response. The response contributes a stress of **opposite sign** to
  that from the ground state.
* The quadratic limiting trap for a narrow tester. The squeeze as in
  `Mem.Squeeze` serves to diagonalize this trap. We bound the relaxation
  saving (a dipole interaction) on removing matched displacements.
* Curvature for the primary pair.

Throughout `0` is horizontal, `1` vertical.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom]

/-- Coordinate reflection signs and reality, for central states. -/
structure Mirror (odd : Bool) (u : Orbital) : Prop where
  horiz (y : Y) : u (arr2 (-y 0) (y 1)) = u y
  vert (y : Y) : u (arr2 (y 0) (-y 1)) = if odd then -u y else u y
  real (y) : (u y).im = 0

def Vertical (u : Orbital) : Prop := ∀ y : Y, u (arr2 (y 0) (-y 1)) = -u y

/-- The Cartesian state, vertical. The sign is immaterial. -/
def cart : Orbital :=
  Classical.epsilon fun u => SoftZ u ∧ kip2 u u = 1 ∧ Mirror true u ∧
    ∀ v, SoftZ v → Vertical v → energy u * knorm2 v ^ 2 ≤ energy v

def horiz : Orbital := fun y => cart (arr2 (y 1) (y 0))

/-- State for either radial or Cartesian outer species. -/
def seed (odd : Bool) : Orbital := if odd then cart else ground

/-- Horizontal–vertical splitting for interaction with a vertical source. -/
def split (s t θ : K) : K :=
  (kip2 horiz (logTrap s t θ cart cart horiz) -
    kip2 cart (logTrap s t θ cart cart cart)).re

/-! ## Transverse response -/

/-- Real response to a vertical source coordinate. -/
def W (odd : Bool) : Orbital :=
  Classical.epsilon fun u => SoftZ u ∧ Mirror (!odd) u ∧
    H u - energy (seed odd) • u = yOp 1 (seed odd)

/-- Response for the corresponding derivative source. -/
def T (odd : Bool) : Orbital :=
  Classical.epsilon fun u => SoftZ u ∧ Mirror (!odd) u ∧
    H u - energy (seed odd) • u = (-KC.I) • pOp 1 (seed odd)

/-- Smoothed half-sign. -/
def step (x : K) : K := x / (2 * K.sqrt (x ^ 2 + mu ^ 2))

/-- Stress coefficient. The commutator contribution has been integrated
by parts (differentiation off the sign). -/
def chi (odd : Bool) : K :=
  let u := seed odd
  ∫ᶻ y, step (y 1) *
    (conj (u y) * W odd y + conj (kNumber u y) * T odd y - conj (u y) * kNumber (T odd) y).re

/-! ## Quadratic limit -/

/-- Hessian of the broad potential at zero. -/
def focus (θ : K) : K := K.pi * (qRot (-θ) ground 0).abs ^ 2

def quad (θ : K) : Orbital :=
  fun y => (focus θ * pairZ y y / 2) • (1 : KC)

/-- Limiting quadratic operator of the narrow trap divided by squared width ratio. -/
def Q (u : Orbital) : Orbital :=
  fun y => ∫ᶻ x, (1-K.cos x) • qAct (x/2) (quad (x/2)) u y ∂circleZ

/-- Its oscillator frequency. -/
def gap : K := (kip2 squeezed (Q squeezed)).re

/-! ## Dipole interactions -/

section
abbrev Vec := Fin 2 → KC

def yMean (a b : Orbital) : Vec := fun j => LinkedPair.moment (yOp j squeezed) a b
def pMean (a b : Orbital) : Vec := fun j => LinkedPair.moment (pOp j squeezed) a b

/-- Narrow displacement as seen by the broad state (`x` twice the angle). -/
def displace (k : K) (y p : Vec) (x : K) : Vec :=
  fun j => KC.phase (k * x) * (K.cos (x/2) • y j - K.sin (x/2) • p j)

def direct (R : K → Vec) : K :=
  ∫ᶻ x, (1-K.cos x) * focus (x/2) * (∑ j, (R x j).abs ^ 2) ∂circleZ

def interaction (R : K → Vec) (v : Orbital) : KC :=
  ∫ᶻ x, (1-K.cos x) • (∑ j, R x j * qDip (x/2) j ground v) ∂circleZ

/-- No projection onto the matched harmonics, for `k≥0`. -/
structure Unmatched (k : K) (y p : Vec) : Prop where
  zero : k = 0 → y = 0 ∧ p = 0
  one : k = 1 → ∀ j, y j - KC.I * p j = 0

end

/-- Universal conclusions for the point calculation in one zoom. -/
structure Peak : Prop where
  /- Coercivity -/
  tight (C : ℝ) : ∃ B : ℝ, ∃ n : ℕ, ∀ u, SoftZ u →
    K.real C * knorm2 u ^ 2 ≤ energy u + K.real B * knorm2 (kProj n u) ^ 2
  ellipse {u M e} : Gal M u → e ≲ₖ 1 → ∀ j,
    sob j u ≲ₖ knorm2 u + sob j (kProj M (H u - e • u))

  /- Cartesian states -/
  tame (odd) : SchwartzCap Ultra.Budget.base 1 (seed odd)
  unit (odd) : kip2 (seed odd) (seed odd) = 1
  mirror (odd) : Mirror odd (seed odd)
  eigen (odd) : H (seed odd) = energy (seed odd) • seed odd
  bound (odd) : energy (seed odd) ≲ₖ 1
  horiz_tame : SchwartzCap Ultra.Budget.base 1 horiz
  horiz_unit : kip2 horiz horiz = 1
  horiz_orth : kip2 cart horiz = 0
  horiz_eigen : H horiz = energy cart • horiz

  vertical {u} : SoftZ u → Vertical u → kip2 cart u = 0 →
    (energy cart + 0.1) * knorm2 u ^ 2 ≤ energy u

  cart_off {M u} : mon (-1) ≤ M → Gal M u → kip2 cart u = 0 → kip2 horiz u = 0 →
    knorm2 u ≲ₖ knorm2 (kProj M (H u - energy cart • u))

  split_pos {s t} : 0 < s → 0 < t → s ≐ₖ t → ∀ θ, 0 < split s t θ
  split_bound {s t} : 0 < s → 0 < t → s ≐ₖ t → ∀ θ, split s t θ ≐ₖ 1
  mix {s t} : 0 < s → 0 < t → ∀ θ,
    kip2 horiz (logTrap s t θ cart horiz cart) = (-split s t θ / 2) • (1 : KC) ∧
    kip2 horiz (logTrap s t θ horiz cart cart) = (-split s t θ / 2) • (1 : KC)

  /- Stress response -/
  W_tame (odd) : SchwartzCap Ultra.Budget.base 1 (W odd)
  T_tame (odd) : SchwartzCap Ultra.Budget.base 1 (T odd)
  W_mirror (odd) : Mirror (!odd) (W odd)
  T_mirror (odd) : Mirror (!odd) (T odd)
  W_solve (odd) : H (W odd) - energy (seed odd) • W odd = yOp 1 (seed odd)
  T_solve (odd) : H (T odd) - energy (seed odd) • T odd = (-KC.I) • pOp 1 (seed odd)
  chi_pos : 0 < chi false
  chi_neg : chi true < 0
  chi_bound (odd) : chi odd ≐ₖ 1

  /- Quadratic -/
  origin (θ) : (qRot θ ground 0).abs ≐ₖ 1
  taylor {s t} : s ≠ 0 → t ≠ 0 → ∀ θ y,
    qTaylor 4 (qPot s t θ ground ground) y =
      qPot s t θ ground ground 0 + ((s/t)^2) • quad θ y
  squeeze_tame : SchwartzCap Ultra.Budget.base 1 squeezed
  squeeze_unit : kip2 squeezed squeezed = 1
  squeeze_mirror : Mirror false squeezed
  squeeze_y (j k) : kip2 (yOp j squeezed) (yOp k squeezed) =
    if j = k then (1 / (2*K.real squeeze)) • (1:KC) else 0
  squeeze_p (j) : pOp j squeezed = KC.I • K.real squeeze • yOp j squeezed
  squeeze_eigen : Q squeezed = gap • squeezed
  gap_pos : 0 < gap
  gap_bound : gap ≐ₖ 1
  gap_Q {u} : SoftZ u → 2 * gap * knorm2 u ^ 2 ≤
    (kip2 u (Q u)).re + gap * (kip2 squeezed u).abs ^ 2

  /- Relaxation bound -/
  direct_le {a b} : SoftZ a → SoftZ b → ∀ k,
    direct (displace k (yMean a b) (pMean a b)) ≤ gap * (knorm2 a ^ 2 + knorm2 b ^ 2)
  relax {k y p v} : IntK k → 0 ≤ k → Unmatched k y p → SoftZ v →
    let R := displace k y p
    interaction (fun x j => conj (R x j)) v = 0 ∧
    (interaction R v).abs ^ 2 ≤ 0.45 * direct R * knorm2 v ^ 2

  /- Curvature -/
  bend {r δ u v} : 0 < r → r ≺ₖ 1 → δ ≺ₖ 1 →
    SchwartzCap Ultra.Budget.base δ (u - squeezed) →
    SchwartzCap Ultra.Budget.base δ (v - ground) →
    (∀ y, v (-y) = v y) →
    0 < LinkedPair.curvature r 1 u v ∧ LinkedPair.curvature r 1 u v ≐ₖ r ^ 4 ∧
    0 < LinkedPair.curvature 1 r v u ∧ LinkedPair.curvature 1 r v u ≐ₖ 1

end

class Apex : Prop where
  peak : ∀ [Zoom], Peak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Point
