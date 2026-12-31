module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Pillow
public import OAI.Analysis.AsymptoticField.DirectionalJets


open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField Meridian Long Set

variable [Scale]

/-- Geometric schedule and data. Nodes numbered 0 through N. -/
structure Route where
  N : 𝓡
  /-- Total cat time thus far -/
  time : 𝓡 → 𝓡
  /-- Total expansion thus far -/
  q : 𝓡 → 𝓡
  /-- Outer hole radius -/
  eo : 𝓡 → 𝓡
  /-- Inner hole radius -/
  ei : 𝓡
  /-- Relative area density outside holes -/
  lam : 𝓡 → 𝓡
  /-- Absolute area normalization -/
  J : 𝓡
  /-- Dynamic fold maps on auxiliary torus (lifts) -/
  G : 𝓡 → Plane → Plane
  /-- Placement at nodes -/
  Y : 𝓡 → Plane → Plane
  /-- Physical meridian maps realizing the folds -/
  walk : 𝓡 → Plane → Plane
  /-- Torus reparametrization at entry -/
  S : Plane → Plane
  /-- Smoothed hole clearance as scalar test. -/
  score : 𝓡 → Plane → 𝓡

namespace Route

variable (r : Route)

def nodes := irange 0 r.N
def steps := irange 0 (r.N - 1)

def dt (j : 𝓡) := r.time (j + 1) - r.time j

def B (j : 𝓡) := r.q (j + 1) / r.q j
def c (j : 𝓡) := r.lam j / r.lam (j + 1)

def Gi (j : 𝓡) := Function.invFun (r.G j)
def back (j : 𝓡) := Function.invFun (r.walk j)

open Classical in
/-- Clearance scale at a branch center. -/
def eps (j : 𝓡) (p : Plane) := if Deck p then r.eo j else r.ei

/-- Exterior of branch holes, with margin multiplier. -/
def clear (j b : 𝓡) (x : Plane) : Prop :=
  ∀ p, Center p → b * r.eps j p ≤ rad (x - p)

/-- Basic bounds on quantities attached to a node. -/
structure At (j : 𝓡) : Prop where
  time_int : r.time j ∈ cInt
  time_bound : r.time j ≼ₐ clogN
  q_eq : r.q j = advance (r.time j)
  q_lb : 1 ≤ r.q j
  eo_poly : 1 ≼ₚ r.eo j
  eo_lb : r.ei ≤ r.eo j
  eo_ub : r.eo j ≤ 10 ^ (-5 : ℤ)
  lam_bounds : r.lam j ∈ Icc (1 / 2) 2
  Y_regular : Regular (r.Y j)
  Y_jet (x) : JetBound {d | ‖d‖ ≤ 1} (r.Y j) x 1
  Y_even (x) : r.Y j (-x) = r.Y j x
  Y_deck (x) {k} (hk : Deck k) : r.Y j (x + k) = r.Y j x
  Y_inj {x y} (hx : r.clear j 1 x) (hy : r.clear j 1 y)
    (h : r.Y j x = r.Y j y) : Deck (x - y) ∨ Deck (x + y)
  Y_jac {x} (hx : r.clear j 1 x) : jac (r.Y j) x = r.J * r.lam j
  Y_small (x) : Limited (r.Y j x)
  Y_right (x) : 1 / 2 < (r.Y j x).1
  score_regular : Regular (r.score j)
  score_jet (x) : JetBound {d | ‖d‖ ≤ 1} (r.score j) x 1
  score_even (x) : r.score j (-x) = r.score j x
  score_deck (x) {k} (hk : Deck k) : r.score j (x + k) = r.score j x
  score_iff {b x} (hb : b ∈ Icc 1 100) : b ≤ r.score j x ↔ r.clear j b x

/-- The triangular folds and their physical realization. -/
structure Leg (j : 𝓡) : Prop where
  B_lb : 100 ≤ r.B j
  B_poly : r.B j ≼ₚ 1
  c_bounds : r.c j ∈ Icc (1 / 2) 1
  G_regular : Regular (r.G j)
  Gi_regular : Regular (r.Gi j)
  G_bij : Function.Bijective (r.G j)
  G_deck (x) {k} (hk : Deck k) :
    r.G j (x + k) = r.G j x + cat (r.dt j) k
  G_odd (x) : r.G j (-x) = -r.G j x
  G_jet (x) : PositiveOrderJetBound {d | ‖d‖ ≤ 1} (r.G j) x {d | ‖d‖ ≤ 1}
  Gi_jet (x) : PositiveOrderJetBound {d | ‖d‖ ≤ 1} (r.Gi j) x {d | ‖d‖ ≤ 1}
  G_lip (x y) : cmag (r.G j x - r.G j y) ≤ r.B j ^ 2 * cmag (x - y)
  Gi_lip (x y) : cmag (r.Gi j x - r.Gi j y) ≤ r.B j ^ 2 * cmag (x - y)
  G_tri (x) : u (r.G j x) = r.B j * u x
  G_jac_lb (x) : r.c j ≤ jac (r.G j) x
  G_jac_ub (x) : jac (r.G j) x ^ 2 ≤ r.B j ^ 3
  G_skew (x) : |v (fderiv 𝓡 (r.G j) x eu)| ≤ r.B j / 100
  G_jac {x} (hx : r.clear j 1 x) : jac (r.G j) x = r.c j
  G_clear {x} (hx : r.clear j 1 x) : r.clear (j + 1) 100 (r.G j x)
  walk_Y {x} (hx : r.clear j 1 x) :
    r.walk j (r.Y j x) = r.Y (j + 1) (r.G j x)
  walk_regular : Regular (r.walk j)
  back_regular : Regular (r.back j)
  walk_bij : Function.Bijective (r.walk j)
  walk_jac (x) : jac (r.walk j) x = 1
  walk_jet (x) : PositiveOrderJetBound {d | ‖d‖ ≤ 1} (r.walk j) x {d | ‖d‖ ≤ 1}
  back_jet (x) : PositiveOrderJetBound {d | ‖d‖ ≤ 1} (r.back j) x {d | ‖d‖ ≤ 1}
  walk_small {x} (hx : r.walk j x ≠ x) : Limited x ∧ 1 / 2 < x.1

/-- Properties required of a route. See also `Starts`, `Geo.Ends` and `Cheap`. -/
structure Good : Prop where
  N_pos : 0 < r.N
  N_int : r.N ∈ cInt
  N_size : r.N * clog clogN ≼ₐ clogN
  N_many : clogN ≼ₐ r.N * clog clogN
  time_ni : NearlyInternalOn r.time r.nodes
  q_ni : NearlyInternalOn r.q r.nodes
  eo_ni : NearlyInternalOn r.eo r.nodes
  lam_ni : NearlyInternalOn r.lam r.nodes
  G_ni : NearlyInternalOn (Function.uncurry r.G) (r.steps ×ˢ univ)
  Gi_ni : NearlyInternalOn (Function.uncurry r.Gi) (r.steps ×ˢ univ)
  Y_ni : NearlyInternalOn (Function.uncurry r.Y) (r.nodes ×ˢ univ)
  walk_ni : NearlyInternalOn (Function.uncurry r.walk) (r.steps ×ˢ univ)
  back_ni : NearlyInternalOn (Function.uncurry r.back) (r.steps ×ˢ univ)
  score_ni : NearlyInternalOn (Function.uncurry r.score) (r.nodes ×ˢ univ)
  time_zero : r.time 0 = 0
  q_zero : r.q 0 = 1
  ei_pos : 0 < r.ei
  ei_poly : 1 ≼ₚ r.ei
  J_pos : 0 < r.J
  J_small : r.J ≼ₐ 1
  J_fat : 1 ≼ₐ r.J
  node {j} (hj : j ∈ r.nodes) : r.At j
  step {j} (hj : j ∈ r.steps) : r.Leg j
  low (x) : (r.Y 0 x).2 ≤ 5

/-- At node zero we need the formula relating to the input chart after
a vertical reparametrization. Here gap is a chosen inverse-polylog lower
bound for the clearance of marked regions in that chart. -/
structure Starts (gap : 𝓡) (chart : Plane → Plane) : Prop where
  eo_initial : r.eo 0 ≺ₐ gap
  close (x) : cmag (r.S x - x) ≺ₐ gap
  triangle (x) : u (r.S x) = u x
  odd (x) : r.S (-x) = -r.S x
  deck (x) {k} (hk : Deck k) : r.S (x + k) = r.S x + k
  inv_regular : Regular (Function.invFun r.S)
  bij : Function.Bijective r.S
  inv_jet (x) : PositiveOrderJetBound {d | ‖d‖ ≤ 1} (Function.invFun r.S) x {d | ‖d‖ ≤ 1}
  eq {x} (hx : r.clear 0 1 x) : r.Y 0 x = chart (r.S x)

/-- An envelope controlling products of Lipschitz constants; includes even
the final (meander) step, where the ratio may be subpower. Reserve a log
factor at each step to absorb changes on passage to three dimensions. -/
def Cheap (D : ℝ) (K : ℕ) : Prop :=
  ∃ W : 𝓡 → 𝓡, NearlyInternalOn W r.nodes ∧ (∀ j ∈ r.nodes, 0 < W j) ∧ W 0 = 1 ∧
    ‖W r.N‖ ≤ D ^ K ∧ ∀ j ∈ r.steps,
    ∃ L : 𝓡, 1 ≤ L ∧ ‖L‖ ≤ 1 ∧
      clogN * L = W (j + 1) / W j ∧ ∀ x y,
        cmag (r.walk j x - r.walk j y) ≤ L * cmag (x - y) ∧
        cmag (r.back j x - r.back j y) ≤ L * cmag (x - y)

end Route

end HarmonicTransfer.FoldingLayer

/-!
## Existence statement for the folding geometry

The fold data do not depend on the dynamical variation parameters.
They can be constructed given the initial pillow, with its placement,
and a target total expansion. We allow composition
with a final compact area map (e.g., to go to a meander layout).
-/

namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField Meridian Long

namespace Geo

variable [Scale]

/-- Parameters needed for postcomposing by a change of layout. -/
structure Ready (d outer inner : 𝓡) : Prop where
  d_pos : 0 < d
  d_fat : 1 ≼ₐ d
  d_small : d ≤ 1 / 8
  outer_pos : 0 < outer
  outer_fat : 1 ≼ₐ outer
  outer_small : outer ≤ 1
  inner_pos : 0 < inner
  inner_poly : 1 ≼ₚ inner
  inner_small : inner ≺ₐ 1

/-- Suitable postcomposition. -/
structure Finish (M : Plane → Plane) : Prop where
  reg : Regular M
  jac_eq (x) : jac M x = 1
  jet (x) : PositiveOrderJetBound {h | ‖h‖ ≤ 1} M x {h | ‖h‖ ≤ 1}
  supp {x} (hx : M x ≠ x) : Limited x ∧ 1 / 2 < x.1

def finalMap (p : Pillow) (d : 𝓡) (M : Plane → Plane) (x : Plane) : Plane :=
  M ((1, 1) + d • p.proj x)

/-- Required terminal placement in relation to the pillow. -/
structure Ends (r : Route) (p : Pillow) (d outer inner : 𝓡) (M : Plane → Plane) : Prop where
  outer_eq : r.eo r.N = outer
  inner_eq : r.ei = inner
  eq {x} (hx : r.clear r.N 1 x) : r.Y r.N x = finalMap p d M x

end Geo

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
