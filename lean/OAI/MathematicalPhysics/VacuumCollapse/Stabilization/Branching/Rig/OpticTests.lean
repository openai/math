module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBicharCut
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Optical tests on placements

These are finite-order *conclusions* about placed metrics. Two regimes:
`Optic.Power` for the strong array (many pulse sites; near outer ray comparison
and leg BVP); `Optic.LensOps` for the weak array (few pulse sites; angular kick).
Both include comparisons on fake metrics for use in transferring geometry.
See Ms, Mt, Mu, Xl.1.

Everything here is in Cartesian puncture coordinates; ray flows are in physical
time `z 0`. Estimates are tested on large compact windows with some margin,
with a little room for compared rays to leave the window.
The momentum sign is as in `Bichar`, raising the wave covector to a past
vector.
-/

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
set_option autoImplicit false

sb_fix_matrix

open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Bichar Set
open SmoothBranching.Cyl (met Fabric)
open scoped Matrix Matrix.Norms.Elementwise

/-- Flat vertex-plane coordinate of an offset. -/
def Vertex.plane (v : Vertex) (y : V 3) : V 4 :=
  v.L⁻¹ • (v.E⁻¹ *ᵥ tx 0 y)

/-- Spatial wave covector corresponding to unit frequency in flat coordinates. -/
def Vertex.pitch (v : Vertex) (n : V 3) : V 3 :=
  v.L⁻¹ • sp (v.k n)

namespace Optic

/-- Testing window. -/
def window (d : Kit) (B : ℝ) : Set (V 4) :=
  {z ∈ Flight.work (d.cap - B⁻¹) | rad z ∈ Icc B⁻¹ B}

def clear (d : Kit) (δ : ℝ) (z : V 4) : Prop :=
  ∀ i : Lift, d.big i → δ ≤ ‖z - (d.vertex i).x‖

/-! ## Legs -/

abbrev Phases := ℕ → Half → V 3 → V 4 → ℝ

/-- One end of a leg germ. A cut centered at `x`, with coordinates consisting
of the half phase (flat part `u`) divided by a common scale, and two linear
transverse coordinates `T`. We use position offsets in units of r. -/
structure Tip where
  x : V 4
  cut : Cut
  u : V 3
  T : V 3 →L[ℝ] V 2
  site : Option Lift

def Tip.linear (a : Tip) (L : ℝ) (y : V 3) : ℝ × V 2 :=
  (a.u ⬝ᵥ y / L, a.T y)

structure Tip.Good (B r : ℝ) (d : Kit) (H : Phases) (L : ℝ) (h : Half)
    (a : Tip) : Prop where
  u : ‖a.u‖ ≤ B
  T : ‖a.T‖ ≤ B
  spans (y) : ‖y‖ ≤ B * ‖a.linear L y‖
  chart : a.cut.Global
  gate : a.site = none → ∀ y, a.cut.coord (sp a.x + r • y) = a.linear L y
  vertex (i) : a.site = some i → d.big i ∧ a.x = (d.vertex i).x ∧
    ∃ n, rad n = 1 ∧ a.u = (d.vertex i).pitch n ∧
      ∀ y, a.cut.coord (sp a.x + r • y) = (H i.1 h n ((d.vertex i).plane y) / L, a.T y)

/-- Data for testing a leg along a short or nonconjugate model ray.
The initial and final model momenta are to agree to high precision
with the respective wave covectors `u` and `u/gain`. -/
structure Leg where
  row : Tip
  col : Tip
  e : Phase
  L : ℝ
  gain : ℝ

namespace Leg

variable (l : Leg)

def s : ℝ := l.row.x 0
def t : ℝ := l.col.x 0

def model (g : Met) : ℝ → Phase := ray g l.s l.e

/-- Leg test hypotheses. -/
structure Test (B b r : ℝ) (d : Kit) (H : Phases) (l : Leg) : Prop where
  length : b ^ 500 ≤ l.t - l.s
  scale : l.L ∈ Icc B⁻¹ B
  gain : l.gain ∈ Icc B⁻¹ B
  row : l.row.Good B r d H l.L .future
  col : l.col.Good B r d H l.L .past
  through : Through (met d.g) (window d B) l.s l.e l.t
  initial : dist l.e (sp l.row.x, l.row.u) ≤ r / b ^ 5000
  final :
    dist (l.model (met d.g) l.t) (sp l.col.x, l.gain⁻¹ • l.col.u) ≤ r / b ^ 5000
  clear (u) : u ∈ Icc l.s l.t →
    ∀ i, d.big i → l.row.site ≠ some i → l.col.site ≠ some i →
      b ^ 500 ≤ ‖tx u (l.model (met d.g) u).1 - (d.vertex i).x‖
  lens (v) : l.e.2 ⬝ᵥ v = 0 →
    (l.t - l.s) * ‖v‖ ≤ B * ‖(phaseD (ray (met d.g)) l.s l.e l.t (0,v)).1‖

/-- Linearized end variables. -/
def tangent (g : Met) (v : Phase) : Hb.Ends :=
  (l.row.linear l.L v.1, l.col.T (phaseD (ray g) l.s l.e l.t v).1)

/-- Interior times. -/
def middle (B : ℝ) : Set ℝ :=
  Icc (l.s + (l.t - l.s) / B) (l.t - (l.t - l.s) / B)

/-- Predicted affine offset in phase propagation, up to metric delay. -/
def offset (g : Met) (r : ℝ) : ℝ :=
  ((l.col.linear l.L ((l.model g l.t).1 - sp l.col.x)).1 -
    l.gain * (l.row.linear l.L (l.e.1 - sp l.row.x)).1) / r

/-- Projective state on the actual leg. -/
def state (G : Met) (E : Hb.Ends → ℝ) (u : ℝ) (q : Hb.Ends) : Phase :=
  pRay G l.s (l.row.cut.ofChart (Hb.launch E q)) u

structure SolAt (J : ℕ) (B b r : ℝ) (g G : Met) (l : Leg)
    (E : Hb.Ends → ℝ) (q : Hb.Ends) : Prop where
  data : Hb.LegAt (Cut.flight G l.s l.t l.row.cut l.col.cut) E q
  flies : Cut.Flies G l.s l.t l.row.cut l.col.cut (Hb.launch E q)
  through : Through G Cyl.X l.s (l.row.cut.ofChart (Hb.launch E q)) l.t
  cd : ContDiffAt ℝ J E q
  jet : jnorm J (fun w => E w - E 0 - l.gain * w.1.1) q ≤ b ^ 1000000
  pos (u) : u ∈ Icc l.s l.t → dist (l.state G E u q).1 (l.model g u).1 ≤ b ^ 1000000
  near (u) : u ∈ Icc l.s l.t →
    dist (l.state G E u q) (normed (l.model g u)) ≤ b ^ (0.1 : ℝ)
  close (u) : u ∈ l.middle B ∨ (u = l.s ∧ l.row.site = none) ∨
    (u = l.t ∧ l.col.site = none) →
    dist (l.state G E u q) (normed (l.model g u)) ≤ b ^ 1000000
  diff (u) : u ∈ Icc l.s l.t → ∀ v : Phase,
    let w := l.tangent g v
    let dz := r⁻¹ • fderiv ℝ (l.state G E u) q w
    let dz₀ := phaseD (pRay g) l.s l.e u v
    dist dz.1 dz₀.1 ≤ b ^ (0.1 : ℝ) * ‖w‖ ∧
      (u ∈ l.middle B → dz.1 = 0 → (l.t - l.s) * dist dz.2 dz₀.2 ≤ b ^ (0.1 : ℝ) * ‖w‖)
  unique (e) :
    Lives G l.s e l.t →
    l.row.cut.coord e.1 = q.1 →
    (l.col.cut.coord (ray G l.s e l.t).1).2 = q.2 →
    ∀ u ∈ l.middle B, dist (pRay G l.s e u) (normed (l.model g u)) ≤ b ^ 10000 →
      normed e = normed (l.row.cut.ofChart (Hb.launch E q))

/-- Output edge germ (value at zero, jets, and uniqueness through a large range). -/
structure Sol (J : ℕ) (B b r : ℝ) (g G : Met) (l : Leg) (E : Hb.Ends → ℝ) : Prop where
  delay : |E 0 - l.offset g r| ≤ 1 / b ^ 2
  point (q) : ‖q‖ < 1 / b ^ 100000000 → SolAt J B b r g G l E q

end Leg

/-! ## Weak lenses -/

abbrev Potentials := ℕ → V 3 → V 4 → ℝ

/-- Test a crossing through a time slice q, going from s to t.
The incoming segment and outgoing segment are in the reference metric g. -/
def cross (g G : Met) (q s t : ℝ) (e : Phase) : Phase :=
  ray g t (ray G s (ray g q e s) t) q

structure Crosses (g G : Met) (q s t : ℝ) (e : Phase) : Prop where
  first : Through g Cyl.X q e s
  middle : Through G Cyl.X s (ray g q e s) t
  last : Through g Cyl.X t (ray G s (ray g q e s) t) q

/-- Kick coefficient (multiply this by `r`). The momentum has frequency `a`
in scaled flat vertex units. The potential on the time slice has argument y,
a spatial offset in units of r. Forward sign is h=future. -/
def kick (P : Potentials) (d : Kit) (i : Lift) (h : Half) (a : ℝ) (n y : V 3) : V 3 :=
  let φ := P i.1 n ∘ (d.vertex i).plane
  (-h.sign * a * d.amp i.1 ^ 2) • grad φ y

structure KickTest (B : ℝ) (d : Kit) (i : Lift) (h : Half) (a : ℝ) (n : V 3)
    (q s t : ℝ) (e : Phase) : Prop where
  vertex : d.big i
  at_time : q = (d.vertex i).x 0
  site : (d.vertex i).x ∈ window d B
  frequency : a ∈ Icc B⁻¹ B
  unit : rad n = 1
  pitch : e.2 = a • (d.vertex i).pitch n
  left : B⁻¹ ≤ h.sign * (q - s)
  right : B⁻¹ ≤ h.sign * (t - q)
  before : Through (met d.g) (window d B) q e s
  after : Through (met d.g) (window d B) q e t
  clear (u) : u ∈ uIcc s t → ∀ j, d.big j → i ≠ j →
    B⁻¹ ≤ ‖tx u (ray (met d.g) q e u).1 - (d.vertex j).x‖

/-! ## Array conclusions -/

/-- First-order comparison. One can use all time as well as phase variables. -/
structure First (δ : ℝ) (f g : ℝ → Phase → ℝ → Phase) (s : ℝ) (e : Phase)
    (t : ℝ) : Prop where
  value : dist (f s e t) (g s e t) ≤ δ
  differential :
    dist (fderiv ℝ (inputs f) (s,e,t)) (fderiv ℝ (inputs g) (s,e,t)) ≤ δ

/-- Conclusions for weak placement. -/
structure LensOps (J : ℕ) (B b r : ℝ) (d : Kit) (G F : Fabric)
    (P : Potentials) : Prop where
  fake_metric (z) : z ∈ Cyl.X →
    dist (met F z) (met d.f z) ≤ b ∧
    rad z * dist (fderiv ℝ (met F) z) (fderiv ℝ (met d.f) z) ≤ b
  fake_ray (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met d.f) (window d B) s e t →
    Through (met F) Cyl.X s e t ∧ First b (ray (met F)) (ray (met d.f)) s e t
  metric (z) : z ∈ Cyl.X → dist (met G z) (met d.g z) ≤ b
  motion (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met d.g) (window d B) s e t →
    Through (met G) Cyl.X s e t ∧ dist (ray (met G) s e t) (ray (met d.g) s e t) ≤ b
  away_metric (z) : z ∈ window d B → clear d B⁻¹ z →
    jnorm J (fun w => (met G - met d.g) (z + r • w)) 0 ≤ r * b
  away_ray (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met d.g) (window d B) s e t →
    (∀ u ∈ uIcc s t, clear d B⁻¹ (tx u (ray (met d.g) s e u).1)) →
    jnorm J (fun w => ray (met G) s (e + r • w) t - ray (met d.g) s (e + r • w) t) 0 ≤ r * b
  kick_ray (i h a n q s t e) : KickTest B d i h a n q s t e →
    Crosses (met d.g) (met G) q s t e ∧
    jnorm J (fun w =>
      cross (met d.g) (met G) q s t (e + r • w) - (e + r • w) -
        (0, r • kick P d i h a n (r⁻¹ • (e.1 - sp (d.vertex i).x) + w.1))) 0 ≤ r * b

/-- Outside holes, a strong fake agrees with the placed metric. -/
def unpunctured (Ph : ℕ) (b : ℝ) (d : Kit) : Set (V 4) :=
  {z ∈ Cyl.X | ∀ i, d.big i → b ^ Ph * rad (d.vertex i).x ≤ ‖z - (d.vertex i).x‖}

/-- Tests with a fiber coordinate correction. Projective first derivatives
have very high accuracy. We also need some accuracy of full derivatives
for flights macroscopically away from the vertices (pin analysis). -/
structure Corrected (J : ℕ) (B b : ℝ) (d : Kit) (F : Fabric) (c : Corr) : Prop where
  echo : Cyl.Echo d.period c.fwd ∧ Cyl.Echo d.period c.bwd
  regular (z) : z ∈ Flight.work (d.cap - B⁻¹) → c.Regular J z
  near (z) : z ∈ Flight.work (d.cap - B⁻¹) → ∀ p, p ≠ 0 →
    dist (c.fwd z p) p ≤ b ^ 1000000 * ‖p‖ ∧
    dist (fderiv ℝ (c.fwd z) p) (.id ℝ _) ≤ b ^ 1000000
  through (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met d.g) (window d B) s e t →
    CLives (met F) c s e t ∧
    dist (cRay (met F) c s e t) (ray (met d.g) s e t) ≤ b ^ 1000000 ∧
    First (b ^ 1000000) (pcRay (met F) c) (pRay (met d.g)) s e t ∧
    ((∀ u ∈ uIcc s t, clear d B⁻¹ (tx u (ray (met d.g) s e u).1)) →
      First (b ^ (0.1 : ℝ)) (cRay (met F) c) (ray (met d.g)) s e t)

/-- Parallel along a ray, tested pointwise on an interval. -/
def carried (g : Met) (s : ℝ) (e : Phase) (t : ℝ) (v : ℝ → V 4) : Prop :=
  ∀ u ∈ uIcc s t,
    let p := ray g s e u
    let z := tx u p.1
    HasDerivAt v (-Coord.christApply g z (tang (g z) p.2) (v u)) u

/-- Conclusions for strong placement. -/
structure Power (J Ph : ℕ) (B b r : ℝ) (d : Kit) (G F : Fabric)
    (H : Phases) : Prop where
  eq : EqOn F G (unpunctured Ph b d)
  fake_metric (z) : z ∈ Cyl.X → dist (met F z) (met d.g z) ≤ b ^ 1000000
  fake_ray (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met d.g) (window d B) s e t →
    Through (met F) Cyl.X s e t ∧ dist (ray (met F) s e t) (ray (met d.g) s e t) ≤ b ^ 1000000
  parallel (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met d.g) (window d B) s e t →
    ∀ v w, carried (met F) s e t v → carried (met d.g) s e t w →
      v s = w s → dist (v t) (w t) ≤ b ^ 1000000 * ‖v s‖
  corrected : ∃ c, Corrected J B b d F c
  outer (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met G) (window d B) s e t →
    (∀ u ∈ uIcc s t, clear d (r / b ^ 90000000) (tx u (ray (met G) s e u).1)) →
    Through (met d.g) Cyl.X s e t ∧
      dist (ray (met G) s e t) (ray (met d.g) s e t) ≤ b ^ 100000
  local_flight (s : ℝ) (e : Phase) (t : ℝ) :
    rad e.2 ∈ Icc B⁻¹ B → Through (met G) (window d B) s e t →
    |t - s| ≤ r / b ^ 100000000 → dist (ray (met G) s e t) e ≤ b ^ (0.1 : ℝ)
  edge (l) : Leg.Test B b r d H l → ∃ E, Leg.Sol J B b r (met d.g) (met G) l E

end Optic

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
