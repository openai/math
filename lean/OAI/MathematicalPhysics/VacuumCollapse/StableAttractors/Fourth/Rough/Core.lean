module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialCoef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef

/-!
# Quantitative geometry for the corridor estimate

See ERough. We state the geometry assumptions
on a normalized large scale `k`. In applications this is a suitably large
power of H. Coarse bounds are arbitrary-polynomial with linear derivative
slope; both can be put in a fixed normal form by increasing `k`. A separate
low geometry constant `A` controls possible exponential growth over the
whole corridor. We require the resulting cost to fit the scale as well,
allowing station-dependent A even in regime X (where all durations are
small compared with log H).

We express low bounds on selected tagged coefficients ('probes').
Only finitely many probes, fixed once universally, are ever needed from
optical geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false

@[expose] public section
noncomputable section

open Axial ER Set

/-- Auxiliary transverse scale and center for a screen Hardy weight. -/
structure Radius where
  ℓ : ℝ
  center : X 2
  T : ℝ → X 2
  deriving Inhabited

def Radius.r2 (r : Radius) (x : X 4) : ℝ :=
  r.ℓ^2 + ∑ i, ((x (screen i) - r.center i) / r.T (x 1) i)^2

/-- Singularities dominated by this power are controlled by one screen derivative. -/
def Radius.W (r : Radius) (x : X 4) : ℝ :=
  1 + r.r2 x ^ (-1/3 : ℝ)

/-- Low-order coefficient to sample. Allows ten further derivatives/probe levels. -/
structure Probe where
  level : Flag
  f : CF
  ok : Tagged 10 level f

def major (W : ℝ) : Flag → ℝ
  | .d | .b => 1
  | .B | .s => W
  | .S => W^2

def density (B : Box) (x : X 4) : ℝ :=
  |(B.frame x).det|⁻¹

/-- Low bounds in geometric units; no corridor domain required. In the
screen inverse comparison we bound the coefficients expressing Tᵢ ∂Yi
in the frame (automatically purely screen). -/
structure LowAt (ps : List Probe) (B : Box) (r : Radius) (A : ℝ) (x : X 4) : Prop where
  L : A⁻¹ ≤ B.L x 0
  inv00 : CF.u 0 0 B x ≤ -A⁻¹
  ℓ : 0 < r.ℓ
  smooth : CAt ⊤ r.T (x 1)
  T (i) : 0 < r.T (x 1) i
  screen_inv (i j) : |r.T (x 1) i * (B.frame x).inv (screen i) j| ≤ A
  volume : density B x * ∏ i, r.T (x 1) i ∈ Icc A⁻¹ A
  drift : |B.der 0 r.W x| ≤ A * r.W x
  bounds : ∀ p ∈ ps, |p.f B x| ≤ A * major (r.W x) p.level

/-- Coarse bound at one word. All derivative costs are intentionally
normalized by a common exponent. -/
structure CoarseAt (B : Box) (x : X 4) (w : List (Fin 4)) (R : ℝ) : Prop where
  g : ‖pds w (B.g ∘ B.y) x‖ ≤ R
  inv : ‖pds w (fun z => (tensor B.g (B.y z)).inv) x‖ ≤ R
  inv00 : ‖pds w (CF.u 0 0 B)⁻¹ x‖ ≤ R
  aux : ‖pds w (B.a ∘ B.y) x‖ ≤ R
  scale : ‖pds w B.σ x‖ ≤ R
  scale_inv : ‖pds w B.σ⁻¹ x‖ ≤ R

  depth : ‖pds w B.depth x‖ ≤ R
  depth_inv : ‖pds w B.depth⁻¹ x‖ ≤ R
  J : ‖pds w B.J x‖ ≤ R
  J_inv : ‖pds w (fun z => (B.J z).inv) x‖ ≤ R
  fr : ‖pds w B.frame x‖ ≤ R
  fr_inv : ‖pds w (fun z => (B.frame z).inv) x‖ ≤ R

/-- One corridor. Optical coordinates always have U first and t second. -/
structure Corridor where
  B : Box
  lo : X 4
  hi : X 4
  r : Radius
  A : ℝ
  deriving Inhabited

namespace Corridor

variable (c : Corridor)

/-- Closed rectangle in optical coordinates. -/
def rect := Icc c.lo c.hi

/-- Points in regular coordinates. -/
def pts := c.B.y '' c.rect

def trim (k : ℝ) : Set (X 4) :=
  c.rect ∩ {x | x 0 ≤ c.hi 0 - k⁻¹}

/-- Points except for a clearance of 1/k in U. -/
def output (k : ℝ) := c.B.y '' c.trim k

def enlarge (k : ℝ) : Set (X 4) :=
  Icc (fun i => c.lo i - k⁻¹) (fun i => c.hi i + k⁻¹)

def width (i : Fin 4) : ℝ :=
  c.hi i - c.lo i

/-- Fixed-scale assumptions. -/
structure Valid (ps : List Probe) (N : ℕ) (k : ℝ) : Prop where
  box : c.B.Valid
  size (i) : c.width i ∈ Icc (2/k) k
  sub : c.enlarge k ⊆ c.B.dom
  temporal : ∀ x ∈ c.enlarge k, k⁻¹ ≤ c.B.L x 1
  A : 2 ≤ c.A

  time : c.A^N * (1 + c.width 0 + c.width 1) ≤ Real.log k
  low : ∀ x ∈ c.enlarge k, LowAt ps c.B c.r c.A x

def Coarse (k : ℝ) (w : List (Fin 4)) : Prop :=
  ∀ x ∈ c.enlarge k, CoarseAt c.B x w (k^(w.length + 1))

/-- Admissible closed support. Avoids incoming faces; stable under
future causal propagation (within corridor). -/
structure Admissible (k : ℝ) (Z : Set (X 4)) : Prop where
  closed : IsClosed Z
  lower : ∀ x ∈ c.rect, c.B.y x ∈ Z → c.lo 0 + k⁻¹ ≤ x 0
  lateral : ∀ x ∈ c.rect, c.B.y x ∈ Z → ∀ i,
    x (screen i) ∈ Icc (c.lo (screen i) + k⁻¹) (c.hi (screen i) - k⁻¹)
  initial : ∀ x ∈ c.rect, c.B.y x ∈ Z → c.lo 1 < x 1
  causal : ∀ p q : X 4, p ∈ Z →
    (ST.coord c.B.patch (tensor c.B.g)).LeIn c.pts p q → q ∈ Z

end Corridor

/-- Asymptotic geometry hypotheses. -/
structure Good (ps : List Probe) (N : ℕ) (k : Scale) (c : ℋ Corridor) : Prop where
  valid : Ev (c.Valid ps N k.val)
  coarse (w) : Ev (c.Coarse k.val w)
  regular : ∃ C, Ev (∀ x ∈ c.enlarge k.val, temporalSize (tensor c.B.g (c.B.y x)) ≤ C)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
