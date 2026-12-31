module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairRadius
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.IVPairSwitch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cuff
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public

open Stabilization

/-!
# IV: chambers, evolution and splitting
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

/-!
# Spectral statements for Cauchy evolution (IV): semantics

Regular torus representatives, including in low-norm estimates. This suffices also for
the full spectral assertions, by the formulation on a dense core: bounded operators,
projections, commutation relations, exponential power bounds etc. carry over to completions.
We specify the multiplier statements by the usual invariant splitting formulation (a
finite block plus exponentially decaying complement).

For equation sets smaller than the whole torus there are two different conventions for
Cauchy pairs:

1. arbitrary torus extension; read modulo equality on the equation set. `r P` gives an
   extension of the terminal pair. Boundedness plus uniqueness on the disk is how
   it induces the continuous operator on the quotient.
2. perturbations supported in a fixed region, even vanishing on a collar of the edge
   of the equation set, and read in the full torus norm.

The equation set includes the indicated closed disk; derivatives there and on the closed
time slab are computed via extensions.
-/

section
open Stabilization.Branching

section Spectra

open Set SmoothBranching.Ground Stabilization.Branching.Ground

/-- Cauchy solver on the regular core and one-period return. The totalized linear maps
aren't of interest on irregular data. -/
abbrev Step (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ → Module.End ℝ (Phase E)

/-- Spatial geometry of one of the evolution problems (see concrete assignments). -/
structure Domain where
  disk : Set (V 3)
  full : Set (V 3) := disk
  blank : Set (V 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def coreLevel : ℝ := 32

namespace Domain

def Same (D : Domain) (p q : Phase E) : Prop :=
  EqOn p.1 q.1 D.disk ∧ EqOn p.2 q.2 D.disk

def Core (D : Domain) (p : Phase E) : Prop :=
  (Phase.gauge coreLevel).mem p ∧ EqOn p.1 0 D.blank ∧ EqOn p.2 0 D.blank

structure Evolution (D : Domain) (P : ℝ) (residual : Ground E → Ground E) (v : Ground E) :
    Prop where
  regular : v.Class 3 (Icc 0 P)
  slices : ∀ t ∈ Icc 0 P, D.Core (v.pair t)
  solves : ∀ t ∈ Icc 0 P, ∀ x ∈ D.disk, residual v t x = 0

end Domain

/-- Parameter `J`: highest order in spectral statements (> core level). -/
structure Step.Laws (r : Step E) (D : Domain) (P J : ℝ)
    (residual : Ground E → Ground E) : Prop where
  equation p (hp : D.Core p) :
    ∃ v, D.Evolution P residual v ∧ ∀ t ∈ Icc 0 P, v.pair t = r t p
  initial p (hp : D.Core p) : D.Same (r 0 p) p
  unique (v w : Ground E) (hv : D.Evolution P residual v) (hw : D.Evolution P residual w)
      (eq : D.Same (v.pair 0) (w.pair 0)) : ∀ t ∈ Icc 0 P, D.Same (v.pair t) (w.pair t)
  price : ∀ j ∈ Icc 1 (J + 1), ∃ C, ∀ p A, D.Core p → Phase.gauge j p A →
    ∀ t ∈ Icc 0 P, Phase.gauge j (r t p) (C * A)

/-- Exponential power bound on all the indicated spaces. -/
def Step.Powers (r : Step E) (D : Domain) (P J γ : ℝ) : Prop :=
  ∀ j ∈ Icc 1 J, ∃ C, ∀ p A, D.Core p → Phase.gauge j p A → ∀ n : ℕ,
    Phase.gauge j ((r P ^ n) p) (C * Real.exp (-γ * n) * A)

def Step.Stable (r : Step E) (D : Domain) (P J : ℝ) : Prop :=
  ∃ γ > 0, r.Powers D P J γ

/-- Coordinates for an invariant finite block. -/
structure Block (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) where
  emb : V d →ₗ[ℝ] Phase E
  get : Phase E →ₗ[ℝ] V d
  M : V d →L[ℝ] V d

/-- `γ` is the complement decay rate, per period, positive in applications. -/
structure Block.Laws {d : ℕ} (b : Block E d) (r : Step E) (D : Domain) (P J γ : ℝ) :
    Prop where
  regular y : D.Core (b.emb y) ∧ (Phase.gauge J).mem (b.emb y)
  left_inverse y : b.get (b.emb y) = y
  emb_commutes y : r P (b.emb y) = b.emb (b.M y)
  get_commutes p (hp : D.Core p) : b.get (r P p) = b.M (b.get p)
  projection : ∀ j ∈ Icc 1 J, ∃ C, ∀ p A, D.Core p → Phase.gauge j p A →
    Phase.gauge j (b.emb (b.get p)) (C * A)
  complement : ∀ j ∈ Icc 1 J, ∃ C, ∀ p A, D.Core p → b.get p = 0 → Phase.gauge j p A →
    ∀ n : ℕ, Phase.gauge j ((r P ^ n) p) (C * Real.exp (-γ * n) * A)

end Spectra

/-!
## Chambers (IV): basic data

The angular identification is standard; radii on the overlap are exchanged by
`rflip`. The overlap is the annulus 0.123–0.133 in interior radii. `DI` uses a quotient
norm for spectral statements (`.blank = ∅`); `DE` uses supported data, with a spacelike
inflow boundary at radius 0.130 in this convention (`Domain.blank` gives a vanishing
condition in the closed representative cube). The slices are closed three-balls.
`disk` is the evolution equation set; `full` (by default the same as `disk`)
is the full chamber slice (including overlap).
-/

open SmoothBranching.EAlg Stabilization.Branching.EAlg

def DI : Domain where
  disk := {x | rad x ≤ 0.130}
  full := {x | rad x ≤ 0.133}
  blank := ∅

def DE : Domain where
  disk := {x | 0.123 ≤ radF x}
  blank := {x | x ∈ Ha.cube ∧ radF x < 0.130}

/-- The two rescaled fields giving the same physical metric, and the choices
of reduction. -/
structure Cylinder where
  west : Ha.Setup
  east : Ha.Setup
  u : Ground (Ten ℝ)
  v : Ground (Ten ℝ)
  deriving Inhabited

namespace Cylinder

abbrev iScene (p : Cylinder) := p.west.shrink
abbrev eScene (p : Cylinder) := p.east.expand 0

end Cylinder

end

/-!
# Nonlinear evolution in E (IV): public semantics

We evolve in expanding time starting at the seam `t=0`, holding the inflow
fixed. Thus Cauchy pairs at regularity `j` are supported pairs (in rescaled
state variables) in `Hʲ × Hʲ⁻¹`. We always use high `j` here, so these can
be represented uniquely by ordinary functions. This is
`Ground.Phase.gauge j` with support imposed in the definition.

As elsewhere, fields including solutions use extensions across the endpoints
and ordinary derivatives up to those endpoints. Equations imposed on
`DE.disk` include its boundary. The delay windows mean that these equations
are independent of the extension in time outside the solved strip.

`NLSol` only asks classical regularity, though we get much more here.
`Attracts` includes uniqueness (also on shorter strips), and existence,
exponential estimate and strong continuity at the *same*, not lower, order.
The nonlinear equation is exactly for the reduced evolution; compatible
data imply vacuum evolution by the propagation result.
-/

section
open Stabilization.Branching

open SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha Set
open scoped Topology

/-- `u` is the reference solution and `w` the perturbation. -/
structure NLSol (s : Setup) (u : Ground (Ten ℝ)) (T : Set ℝ)
    (w : Ground (Ten ℝ)) : Prop where
  smooth : w.Class 2 T
  per : w.Per T
  blank : ∀ t ∈ T, EqOn (w t) 0 DE.blank
  good : ∀ t ∈ T, ∀ x ∈ DE.disk, Reduced.Good ((u+w) t x)
  solves : ∀ t ∈ T, ∀ x ∈ DE.disk, (s.expand 0).F (u+w) t x = 0

def NLUnique (s : Setup) (u : Ground (Ten ℝ)) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ w z : Ground (Ten ℝ),
    NLSol s u (Icc 0 a) w → NLSol s u (Icc 0 a) z →
    w.pair 0 = z.pair 0 → EqOn w z (Icc 0 a)

/-- Attraction in E at order `j`. -/
def Attracts (s : Setup) (u : Ground (Ten ℝ)) (j : ℕ) : Prop :=
  NLUnique s u ∧ ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ γ > (0 : ℝ),
    ∀ (p : Phase (Ten ℝ)) (A : ℝ), A < δ →
      EqOn p.1 0 DE.blank → EqOn p.2 0 DE.blank → Phase.gauge j p A →
      ∃ w, NLSol s u (Ici 0) w ∧ w.Class 3 (Ici 0) ∧ w.pair 0 = p ∧
        ∀ t ≥ 0,
          Phase.gauge j (w.pair t) (C * Real.exp (-γ * t) * A) ∧
          (Phase.gauge j).Tendsto w.pair (𝓝[Ici 0] t) (w.pair t)

end

/-!
# Echoing geometry and the reduction (IV): semantics

* `Station`: wave-reduced and physical equations, including gauge condition,
  on either chamber. Delay equipment (in the fiber trivializations of
  this formalization), strict auxiliary stability and propagation property.
* `Cylinder.Sound`: all this, plus overlap geometry, etc.
* `Cylinder.Replies`: a sound pair with a particular return and splitting in E.

The field equations use packed (Einstein-density) and rescaled variables;
all with vanishing cosmological constant. Physical geometry uses `Ha.gland`;
echo length factor for `(+P,-P)` is `exp(-P)`.
Here chamber parameters are sign labels, using `.e` as standard tag
for expansion (see `Ch`): not an annular-chart specification.
-/

open Stabilization.Branching

open Set SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

local notation "G" => Ten ℝ

/-- Radius in interior coordinates is temporal here (positive derivative
along every future causal tangent; both clock times increase to future). -/
def Temporal (u : Ground G) (r : V 3 → ℝ) (a b : ℝ) : Prop :=
  ∀ z, r (sp z) ∈ Icc a b →
    (Cone.ofSlice (met u z)).temporal (grad (fun w => r (sp w)) z)

/-- Geometry of the horizon needed here. Read with respect to
shrinking time in either chamber. In particular this spells out
the causal outflow property (Ha1). -/
structure Horizon (P R : ℝ) (g : V 4 → Mat 4 4) (S : Set (V 4)) (h : RadGraph) :
    Prop where
  graph : ∀ t x, rad x = 1 →
    ContDiffAt ℝ 2 h.r (t, x) ∧ h.r (t, x) ∈ Ioo 0.0995 0.104 ∧
      h.r (t + P, x) = h.r (t, x)
  null : ∀ z, h.gap z = 0 → Bichar.Wav (g z) (grad h.gap z)
  barrier : ∀ z y, (Lor.ofSlice g).Causal {q | rad (sp q) ≤ R} z y →
    h.gap y ≤ 0 → h.gap z ≤ 0
  lifetime : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ z y,
    (Lor.ofSlice g).Causal {q | rad (sp q) ≤ R} z y →
    ε ≤ h.gap z → y 0 - z 0 ≤ T
  inside : ∀ z ∈ S, h.gap z < 0

/-- The indicated set is strictly inside the horizon. -/
def Inside (P R : ℝ) (c : Cyl.Ch) (u : Ground G) (S : Set (V 4)) : Prop :=
  match c with
  | .i => ∃ h, Horizon P R (met u) S h
  | .expanding _ => ∃ h, Horizon P R (Cyl.revMet (met u)) (Cyl.revT '' S) h
  | .d => False

/-- Propagation for solutions of the unforced linearized problem. Compatible
means the constraint and its first time derivative vanish on initial slice:
this only uses seam data since acceleration there is determined without delay.
Use classical solutions (as needed even for the attraction conclusion). -/
def Propagates (D : Domain) (c : Cyl.Ch) (s : Scene) (u : Ground G) : Prop :=
  ∀ T : ℝ, 0 < T →
  ∀ v : Ground G, v.Class 3 (Icc 0 T) →
    (∀ t ∈ Icc 0 T, EqOn (v t) 0 D.blank) →
    (∀ t ∈ Icc 0 T, ∀ x ∈ D.disk, s.dF u v t x = 0) →
    D.Same ((s.dC u v).pair 0) 0 →
    ∀ t ∈ Icc 0 T, ∀ x ∈ D.disk,
      s.dC u v t x = 0 ∧ dWeft c u v (tx t x) = 0

/-- Nonlinear counterpart on expanding chamber. -/
def NLPropagates (e : Setup) (u : Ground G) : Prop :=
  ∀ T : ℝ, 0 < T →
  ∀ v, NLSol e u (Icc 0 T) v → v.Class 3 (Icc 0 T) →
    DE.Same (((e.expand 0).C (u + v)).pair 0) 0 →
    ∀ t ∈ Icc 0 T, ∀ x ∈ DE.disk,
      (e.expand 0).C (u + v) t x = 0 ∧ weft .e (u + v) (tx t x) = 0

structure Station (P S R : ℝ) (D : Domain) (c : Cyl.Ch)
    (s : Scene) (u : Ground G) : Prop where
  regular : Profile ⌈0.02 * S⌉₊ u
  periodic : Function.Periodic u P
  good : ∀ t, ∀ x ∈ D.full, Reduced.Good (u t x)
  vacuum : ∀ z, sp z ∈ D.full → weft c u z = 0
  solves : ∀ t, ∀ x ∈ D.full, s.C u t x = 0 ∧ s.F u t x = 0
  timelike : ∀ z, sp z ∈ D.full → (Cone.ofSlice (met u z)).time ((s.setup.localS.uncurry z).2.1)
  inside : Inside P R c u s.setup.locus
  frequency : Gear.Mild D.full (met u) (1.1 / S)
  damping (a : Aux) : Gear.Thermal D.full (s.auxLC a u) (-39)
  aux (a : Aux) : ∃ r : Step (Vec ℝ),
    r.Laws D P (0.01 * S) (s.aux a u) ∧ r.Powers D P (0.01 * S) (4 * P)
  propagation : Propagates D c s u

namespace Cylinder

/-- Local settings match throughout the overlap. -/
def Consistent (p : Cylinder) : Prop :=
  ∀ z, radF (sp z) ∈ Icc 0.123 0.133 →
    p.east.localS.uncurry z =
      pullS (jacmat World.switchF z) (WJ.hess World.switchF z)
        (p.west.localS.uncurry (World.switchF z))

structure Sound (p : Cylinder) (P S : ℝ) : Prop where
  west : Station P S 0.133 DI .i p.iScene p.u
  east : Station P S (rflip 0.123) DE .e p.eScene p.v
  cuff : Cuff p.u p.v
  temporal_i : Temporal p.u rad 0.123 0.133
  temporal_e : Temporal p.v radF 0.123 0.133
  i_setup : p.west.RightI ⌈0.02 * S⌉₊ P
  e_setup : p.east.RightE ⌈0.02 * S⌉₊ P
  e_no_alloc : p.east.na = 0
  consistent : Consistent p
  nl_propagation : NLPropagates p.east p.v

structure Replies {d : ℕ} (p : Cylinder) (P S γ : ℝ)
    (r : Step G) (b : Block G d) : Prop where
  sound : p.Sound P S
  step : r.Laws DE P (0.01 * S) (p.eScene.dF p.v)
  block : b.Laws r DE P (0.01 * S) γ

end Cylinder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public
