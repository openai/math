module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales

/-!
# Host inputs to the ribbon construction

Fields in the absolute **master** chart (inner chart, extended through
the exterior when necessary). A separate input per ribbon is fine.
Only query within a halo along the nominal ruling.

A `Loom` describes the ambient geometry in which to weave; a `Reed`
lets us also estimate variations; `Reed.Inner` / `Outer` are the
eligibility tests for interior / extended constructions. See `Workshop`
for the estimates and `Builder` for the algorithm.

Note the two charts for queries. Warm points: `d` not power-small;
query in master coordinates near the nominal line. Cold points: `d`
power-small (`Frost`); query in comoving coordinates near the key label.
Also two costs. Parameter derivatives (where taken) are squarefree and
charged at `pc` (or cheaper!) at the time in question. For `pc` see
`Valid.step`: supports retarded estimates. Spatial derivatives at cap
`R` (or `twoCap` on one highly decaying tail term).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Ribbon Wedge
open Cyl
open Function Filter Topology Set

/-- Master geometry together with aligning pose. Compare `Ambient` (no
pose but includes clock). -/
structure Loom [Epoch] where
  /-- Lab host, cylinder units. -/
  G : TenF
  /-- Local settings. -/
  a : AuxF
  pose : ℝ → Source.Pose cfg

variable [Epoch]

namespace Loom
variable (L : Loom)

def chart := Source.chart L.pose
def back := Source.unchart L.pose
/-- Cylinder components read in aligned coordinates (no conjugation). -/
def aligned := L.G ∘ L.chart

/-- Recenter on an album case. -/
def center (c : ℝ) : Loom where
  G x := L.G (x + X.cons c 0)
  a x := L.a (x + X.cons c 0)
  pose t := L.pose (t + c)

def ambient : Ambient where
  G := L.G
  a := L.a
  clock := mix .inner

/-- Regular aligned components as a metric (for skew). -/
def reg (B : TenF) : GField :=
  pullMetric L.chart (ER.tensor (B ∘ L.back))

end Loom

/-- Reference for host comparisons in the interior. -/
def baseLoom : ℋ Loom where
  G := station.g .inner
  a := (station.par .inner).base.a
  pose := fun t => (station.frame t).1

/-- Reference metric extended across the switch. -/
def baseMaster : ℋ TenF :=
  fun x => if rad x ≤ 0.75 then station.g .inner x else
    ER.pack (pullMetric (cross .inner) (station.G .outer) x)

/-- Nominal ruling path, parametrized by `mix`, time centered,
output in the absolute master chart. Starting key is the comoving
phase at `lo`, spatial momentum normalized by longitudinal component −1.
`mast` is a cut between deep and macroscopic construction. -/
structure Rail where
  c : Case
  key : Ray.Phase 3
  line : ℝ → X 4
  mast : ℝ

/-- Distance small by a power. -/
def Fleck {E : Type} [NormedAddCommGroup E] (x y : ℋ E) : Prop :=
  ¬ K.g.Dom (1 : ℋ ℝ) ‖x - y‖

/-- Criterion for querying in cold coordinates. -/
def Frost (A : ℋ Rail) (t : ℋ ℝ) :=
  ¬ K.g.Dom (1 : ℋ ℝ) (A.c.s.d t)

/-- Transfer comoving coordinates (with absolute timestamp) into aligned. -/
def Rail.toAligned (A : Rail) : X 4 → X 4 :=
  com focus rates A.c.center

/-- Safety power for buying parameter derivatives. -/
def salt : ℋ ℝ := H.val ^ (-Epoch.tiny 16400000)

/-- A host plot; `pc` are the parameter costs charged in ribbon
estimates (argument: absolute master time). Frozen data are allowed to
vary, e.g. in virtual charts. -/
structure Reed (n : ℕ) where
  L : ℋ (X n → Loom)
  p : ℋ (X n)
  R : ℋ ℝ
  pc : ℋ (ℝ → X n)

namespace Reed
variable {n : ℕ} (D : Reed n)

/-- Settings are locally gradients in scale slots. -/
def PotentialAt (a : AuxF) (x : X 4) :=
  ∃ l, CAt 4 l x ∧
    (fun y => Raw.z (a y)) =ᶠ[𝓝 x] grad4 l

def LocalPotential (x : ℋ (X 4)) :=
  Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x), PotentialAt (D.L z.1).a z.2)

/-- Cheap pose estimate includes parameters. -/
def Pose (t : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry fun q => (D.L q).pose - baseLoom.pose)
    (D.p, t) (Sum.elim (D.pc t) (fun _ => D.R)) salt Mask.simple.left

/-- Estimate shorthand. -/
def J {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℋ (X n → X 4 → F)) (x : ℋ (X 4)) (s : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry f) (D.p, x)
    (Sum.elim (D.pc (x 0)) (fun _ => D.R)) s Mask.simple.left

/-- Local settings in interior. Actual base germ stationary in this slot. -/
structure Fixed (x : ℋ (X 4)) : Prop where
  small : D.J (fun q => (D.L q).a - baseLoom.a) x salt
  base : Ev ((D.L D.p).a =ᶠ[𝓝 x] baseLoom.a)
  pot : D.LocalPotential x

/-- At a deep comoving event, aligned metric splits against station.
Regular witness on the segment back to the axis. -/
def Seam (A : ℋ Rail) (x : ℋ (X 4)) :=
  ∃ B : ℋ (X n → TenF),
    Ev (∀ᶠ z : X n × ℝ in 𝓝 (D.p, x 0),
      skew cfg rates (fun b => (D.L z.1).reg (B z.1) (X.cons z.2 b)) = 0) ∧
    (∀ y : ℋ (X 4), Ev (y ∈ segment ℝ (X.cons (x 0) focus) (A.toAligned x)) →
      D.J (fun q => B q - stillPart) y salt) ∧
    K.g.Sym ⊤ (uncurry fun q =>
        ((D.L q).aligned - baseLoom.aligned - (B q - stillPart)) ∘ A.toAligned)
      (D.p, x)
      (Sum.elim (D.pc (x 0)) (twoCap rates (depth rates A.c.center (x 0)) D.R A.c.s.ℓ))
      (salt * depth rates A.c.center (x 0) ^ (10000 : ℝ))
      Mask.simple.left

structure Cold (A : ℋ Rail) (x : ℋ (X 4)) : Prop where
  pose : D.Pose (x 0)
  fixed : D.Fixed ((D.L D.p).chart (A.toAligned x))
  seam : D.Seam A x

structure Warm (x : ℋ (X 4)) : Prop where
  pose : D.Pose (x 0)
  fixed : D.Fixed x
  metric : D.J (fun q => (D.L q).aligned - baseLoom.aligned)
    ((D.L D.p).back x) salt

/-- Smaller parameter cost (for variables not measured by
their difference from a baseline). -/
def reserve : Reed n :=
  { D with pc := fun t => (salt ^ (0.01 : ℝ)) • D.pc t }

/-- Sail: high and low estimates for exterior parts. -/
structure Sail (x : ℋ (X 4)) : Prop where
  low : K.g.Sym 300 ((D.L D.p).G - baseMaster) x (fun _ => 1) (salt ^ (0.01 : ℝ))
  high : D.reserve.J (fun q => (D.L q).G) x 1
  coarse : ordinary.Sym 60 (D.L D.p).a x (fun _ => 1) 1
  aux : D.reserve.J (fun q => (D.L q).a) x 1
  pot : D.LocalPotential x

/-- Global properties of a plot (even before choosing a ribbon). -/
structure Valid : Prop where
  count : n ≤ 2
  cap : Ev (RI ≤ D.R ∧ D.R ≤ RX)
  step (i : Fin n) : K.g.StepEnv (fun t => D.pc t i)

def Uniform : Prop :=
  Ev (∀ t, D.pc t = D.pc 0)

/-- Cold and warm tests along a timestamp on the nominal rail. -/
def Reads (A : ℋ Rail) (t : ℋ ℝ) :=
  (Frost A t → ∀ x : ℋ (X 4), Fleck x (X.cons (t + A.c.center) A.key.1) →
    D.Cold A x) ∧
  (¬ Frost A t → ∀ x : ℋ (X 4), Fleck x (A.line t) → D.Warm x)

/-- Interior host: cold and warm conditions through terminal time. -/
structure Inner (A : ℋ Rail) : Prop extends D.Valid where
  reads (t : ℋ ℝ) (ht : Ev (t ∈ Icc A.c.s.lo A.c.hi)) : D.Reads A t

/-- Extended host: cold and warm conditions through time zero as for `Inner`,
then `Sail` tests near the line through the new terminal time. -/
structure Outer (A : ℋ Rail) : Prop extends D.Valid where
  uniform : D.Uniform
  reads (t : ℋ ℝ) (ht : Ev (t ∈ Icc A.c.s.lo 0)) : D.Reads A t
  sail (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 A.c.hi))
    (x : ℋ (X 4)) (hx : Fleck x (A.line t)) : D.Sail x

end Reed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
