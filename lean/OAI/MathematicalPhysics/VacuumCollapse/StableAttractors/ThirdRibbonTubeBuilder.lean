module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Frame

-- internal

/-!
# Retarded tube builder

Used on planner trajectories and with fixed seed under subsequent variations.

* `Seed`: steering the rulings and frame; `SeedOK` / `Loaded`:
  estimates required on the input seed (the latter for a plot).
* `Rig`: embedding formulas.
* `Rail.build` / `Reed.draw`: result (`Tube`). The formula
  for `loomParts` is hidden from clients; compare
  `Deck.tape` (`Stakes`) for a convenient expansion.
* `Workshop` for estimates, `CalibrationAPI` for prefix locality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

@[expose] section

namespace Ribbon

/-- Seed data: comoving labels at launch, reparametrization at the waist,
and how to adjust a screen basis by null lifts in the macro region. -/
structure Seed where
  z : ℝ
  y : X 2
  P : ℝ → X 2
  /-- Waist ray parameter. -/
  offset : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  lift : ℝ → X 2
deriving Inhabited

/-- Comoving phase at the initial section. Longitudinal momentum normalized. -/
def Seed.label (σ : Seed) (u : ℝ) : Ray.Phase 3 :=
  (X.cons (σ.z + u) σ.y, -X.cons 1 (σ.P u))

/-- Linear in (−1,1); flattens out in both directions. -/
def Seed.clip (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, Real.smoothTransition (2 - y ^ 2)

/-- Tube time to mixed-clock parameter. The 2-jet at
the waist is (offset, a, b), and the change is restricted to a shrinking
interval to simplify parameter cost comparisons.
-/
def Seed.slide (σ : Seed) (s : Span) (u t : ℝ) : ℝ :=
  let ν := s.r
  t + Real.smoothTransition (2 - t ^ 2 / s.r) *
    (σ.offset u + (σ.a u - 1) * ν * clip (t / ν) + σ.b u * (t ^ 2 / 2))

/-- Seed entries expected uniformly Lipschitz. -/
def Seed.arc (σ : Seed) (u : ℝ) :=
  (σ.label u, σ.offset u, σ.a u, σ.b u)

def Seed.coords (σ : Seed) (u : ℝ) :=
  (σ.arc u, σ.lift u)

/-- A seed at a test rate `R`; independent of the host. -/
structure SeedOK [Epoch] (A : ℋ Ep.Rail) (R : ℋ ℝ) (σ : ℋ Seed) : Prop where
  compact (u : ℋ ℝ) (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    ordinary.Sym 1 σ.arc u (fun _ => 1) 1 ∧
    ordinary.Dom (σ.lift u) 1 ∧
    ordinary.Dom (σ.offset u) A.c.s.r ∧ Ev (0 < σ.a u) ∧
    ordinary.Dom (1 : ℋ ℝ) (σ.a u)
  key (u : ℋ ℝ) (hu : Ev (|u| ≤ 16 * A.c.s.r)) : Ep.Fleck (σ.label u) A.key
  high (u : ℋ ℝ) (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    Ep.K.g.Sym ⊤ σ.coords u (fun _ => R) 1
  low (u : ℋ ℝ) (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    Ep.K.g.Sym 140 σ.coords u (fun _ => A.c.s.r⁻¹) 1

end Ribbon

namespace Ep

open Ribbon
variable [Epoch]

/-- From comoving to master (input and output times centered). -/
def Rail.map (A : Rail) (L : Loom) : X 4 → X 4 :=
  (L.center A.c.center).chart ∘ Wedge.com Cyl.focus rates 0

/-- Centered host data and clocks to compute ruling trajectories. -/
def Rail.launch (A : Rail) (L : Loom) : Launch where
  G := (L.center A.c.center).ambient.metric
  T := mix .inner
  C := A.map L
  lo := A.c.s.lo
  mid := A.mast

/-- Comoving position according to one phase, on the plane
orthogonal to the momentum. -/
def plane (w : Ray.Phase 3) (x : X 2) :=
  w.1 + X.cons (-(X.tail w.2 ⬝ᵥ x) / w.2 0) x

end Ep

namespace Ep.Rig
open Ribbon Set

open Ray (Phase)

/-- Input to the rig, already centered.
`A.launch L` is definitionally `runway A.c.s A.mast (L.center A.c.center)`
(its separate expansion is for rewriting in terms of `A.map L`). -/
def runway [Epoch] (s : Span) (mast : ℝ) (L : Loom) : Launch where
  G := L.ambient.metric
  T := mix .inner
  C := L.chart ∘ Wedge.com Cyl.focus rates 0
  lo := s.lo
  mid := mast

variable (L : Launch)

/-- Simple affine fronts in comoving coordinates, mapped into centered master. -/
def deepWall (s : ℝ) (w : Phase 3) (x : X 2) :=
  L.C (X.cons s (plane (L.Z s w) x))

/-- Fraction of macro formula. -/
def weight (s : ℝ) := Real.smoothTransition (4 * (s - L.mid) - 1)

/-- Until deep-front blending is over, latch at the time itself;
then settle to the mast. -/
def latch (s : ℝ) := L.mid + (s - L.mid) * Real.smoothTransition (4 - 4 * (s - L.mid))

/-- Physical generator (affine normalization). -/
def null (s : ℝ) (w : Phase 3) :=
  (L.g (L.E s w)).inv.mv (L.N s w)

/-- Gram–Schmidt in reverse column order (Cholesky lower triangular). -/
def orth (g : Mat 4) (e : Mat 4 2) : Mat 4 2 :=
  e.mm (g.pull e).chol.inv

/-- Gram–Schmidt tangent to the deep front, pulled to the mast. -/
def basis (s : ℝ) (w : Phase 3) : Mat 4 2 :=
  let e := orth (L.g (L.E s w)) (jac (deepWall L s w) 0)
  Mat.tp fun i => (L.B s w).inverse (e.tp i)

/-- Push the latched basis to the target event. -/
def spindle (s : ℝ) (w : Phase 3) : Mat 4 2 :=
  Mat.tp fun i => L.B s w ((basis L (latch L s) w).tp i)

/-- Add a null lift.
After latching at the mast, this screen is parallel along the ruling. -/
def screen (s : ℝ) (w : Phase 3) (lift : X 2) : Mat 4 2 :=
  Mat.tp fun i => (spindle L s w).tp i + lift i • null L s w

/-- Quadratic truncation of geodesic exponential. -/
def quadStep (g : X 4 → Mat 4) (y v : X 4) : X 4 :=
  y + v - (2 : ℝ)⁻¹ • (conn g y v).mv v

/-- Transverse exponential map to second order, based at the ruling event. -/
def wall (s : ℝ) (w : Phase 3) (lift x : X 2) :=
  quadStep L.g (L.E s w) ((screen L s w lift).mv x)

/-- Interpolate while the transverse basis change (modulo the null direction)
is triangular with positive diagonal. -/
def sail (s : ℝ) (w : Phase 3) (lift x : X 2) :=
  weight L s • wall L s w lift x + (1 - weight L s) • deepWall L s w x

/-- Trace the `Seed`-family of rulings and fronts, with ray parameter
`t` converted to mixed-clock parameter `s` via `Seed.slide`. -/
def embedding (s : Span) (σ : Seed) (x : X 4) :=
  sail L (σ.slide s (x 0) (x 3)) (σ.label (x 0)) (σ.lift (x 0)) (xx x)

/-- Enlarged domain to define the inverse. -/
def box (s : Span) (hi : ℝ) : Set (X 4) :=
  {x | |x 0| ≤ 10 * s.r ∧ ‖xx x‖ ≤ 2 * s.width ∧
       x 3 ∈ Icc (s.lo - s.width) (hi + s.width)}

def back (s : Span) (hi : ℝ) (F : X 4 → X 4) (y : X 4) :=
  Classical.epsilon fun x => x ∈ box s hi ∧ F x = y

end Ep.Rig
end

namespace Ep

open Ribbon

/-- Chart and frame formulas. `_L` must already be centered. -/
def loomParts [Epoch] (_s : Span) (_mast _hi : ℝ) (_L : Loom) (_σ : Seed) :
    (X 4 → X 4) × (X 4 → X 4) × (X 4 → Mat 4) := /-impl-/
  let F := Rig.embedding (Rig.runway _s _mast _L) _s _σ
  (F, Rig.back _s _hi F, ScaleGeom.frame _s _L.ambient F)

@[expose] section

variable [Epoch]

/-- Draw one tape. Depends on the rail only through span, time
constants and the recentered host. -/
def Rail.build (A : Rail) (L : Loom) (σ : Seed) : Tube :=
  let p := loomParts A.c.s A.mast A.c.hi (L.center A.c.center) σ
  ⟨(L.center A.c.center).ambient, p.1, p.2.1, p.2.2⟩

namespace Reed
variable {n : ℕ} (D : Reed n)

/-- Test for ribbon estimates. -/
def test (A : ℋ Rail) : Test (Fin n) where
  K := K
  s := A.c.s
  R := D.R
  hi := A.c.hi
  taper := Shutter.T A.c.s.r A.c.s.ℓ
  w := fun t => D.pc (t + A.c.center)

/-- Plotted construction. -/
def draw (A : ℋ Rail) (σ : ℋ (X n → Seed)) : ℋ (X n → Tube) :=
  fun q => A.build (D.L q) (σ q)

variable (A : ℋ Rail)

/-- Reserve (cost discount) for loaded seeds; less discount
than the host reserve. -/
def escrow : Reed n :=
  { D with pc := fun t => (salt ^ (0.00001 : ℝ)) • D.pc t }

/--
Seed quality through a plot. The transverse label motion is especially slow:
current leg dependence, not host dependence.
-/
structure Loaded (σ : ℋ (X n → Seed)) : Prop where
  base : SeedOK A D.R (σ D.p)
  plotted (t u : ℋ ℝ) (hu : Ev (|u| ≤ 16 * A.c.s.r)) :
    (D.escrow.test A).J D.p (fun q => (σ q).coords) u t (fun _ => D.R) 1
  freeze (t : ℋ ℝ) :
    K.g.Drift ⊤ (fun q => (σ q).y) D.p ((D.escrow.test A).w t) A.c.s.ℓ Mask.simple

end Reed
end
end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
