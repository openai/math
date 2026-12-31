module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.MeasureVariants
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.ExactArcAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.Sol
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.OpticsDelayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.LawContact

/-!
# Features on a measuring line (including geometric context)

* The late exterior of each experiment has a concrete cylindrical
  description, attached according to `Deck` with a settling backdrop.
  Its time is the optical reception time here; depth is given by the
  calibration integral.
* The common interior is part of the chamber chart; across the rim
  one can switch coordinates and use the E annulus out to its null
  boundary. This is in the auxiliary spacetime. Its metric in these
  coordinates uses the repaired field: same value and first derivative
  as the E field used to price signals.
* AtContact pins down the address.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Physical
open SmoothBranching.ADS.Star (Core)
open Set Filter SmoothBranching.World
open scoped Topology Matrix.Norms.Elementwise

abbrev trim (c : Core) : Panel.Trim := ⟨c.h.toRadGraph⟩

/-- The chamber panel includes both I and E coordinates (related
by `switch`) and extends through the rounding. -/
structure Placement (c : Core) {S : Scene}
    (panel : OpenPartialHomeomorph (V 4) S.N) : Prop where
  chart : IsChart S.N 41 panel.symm
  iso : (Panel.fabric c.gi c.repaired).IsoEmb S.g 40 panel.source univ panel
  core {q} : q ∈ Panel.core (trim c).ann →
    q ∈ panel.source ∧ panel q ∈ S.E ∩ S.W ∧
    (panel q ∈ S.R ↔ q ∈ Panel.core (trim c).phys)

structure Stage (c : Core) (z : V 3) (h L : ℝ) {S : Scene}
    (D : Deck S) (p : Place S.N) (d : Backdrop)
    (panel : OpenPartialHomeomorph (V 4) S.N) : Prop where
  ok : D.Ok
  vacuum : S.g.RicciFlat 40 S.W
  separated (x : p.M) (y) : y ∈ S.A \ S.R →
    ∃ U ∈ 𝓝 x, ∀ᶠ q in 𝓝[S.R] y, p.e q ∉ U
  placement : Placement c panel
  relates : D.m = d.cyl.g
  valid : d.Valid 40 0.00000001
  horizon : ∃ C, d.h.Good d.g d.m C
  delay : d.Delay L
  seen : 0 ≤ h → ∀ x ∈ S.L ∩ S.W, (x ∈ (D.sky p).seen ↔ 0 < d.h.gap (D.c x))
  contact : h = 0 → D.AtContact d (fun q => panel (switch (c.h.cyl q))) z

/-- Initial part of the late cylinder. Along a fixed angle, retention
holds back along the auxiliary horizon as far as the edge time. -/
def zone {S : Scene} (D : Deck S) (p : Place S.N) (d : Backdrop) : Set p.M :=
  {x | ∃ y ∈ D.half, p.e (D.c.symm y) = x ∧ D.c.symm y ∈ S.R ∧ y 0 ∈ Ioo 0 1 ∧
    ∀ t ∈ Icc 0 (y 0), D.c.symm (d.h.pt t (Kerr.ang y)) ∈ S.R}

/-- Stage realizes the solution, embedding and depth and surface-gravity data. -/
inductive Realized (c : Core) (z : V 3) (h L : ℝ) :
    ℝ → (s : Solution) → (V 4 → s.M) → (sph 2 → ℝ → ℝ) → ℝ → Set s.M → Prop
  | mk {S} (D : Deck S) p d panel σ (stage : Stage c z h L D p d panel) :
      Realized c z h L D.R (D.sol p σ) (p.e ∘ panel)
        (fun n u => d.K (D.tau n u)) (Kerr.Model.kappa d.m.final / D.R) (zone D p d)

variable (l : Line)

structure Context (lower width : ℝ) (p : l.Patch) : Prop where
  agrees (q) : q ∈ eCoords → l.c.h.gap q ≤ 0 →
    ContDiffAt ℝ 1 l.c.repaired q ∧ l.c.repaired q = l.c.ge q ∧
    fderiv ℝ l.c.repaired q = fderiv ℝ l.c.ge q
  wear : Panel.Wear l.c.gi l.c.repaired (trim l.c)
  sound : Soundings l.c
  stages : ∃ L R, ∃ Z : ∀ h, Set (l.s h).M, (∀ h ∈ Ioo lower width,
    l.Embedded h ∧
    Realized l.c l.z h L R (l.s h) (l.place h) (l.depth h) (l.kappa h) (Z h)) ∧
      ∀ x ∈ p.set, (l.s 0).g.pos (l.s 0).R x.val (p.τ x) ∈ Z 0

/-- The features in §§20, 30, on a line at the contact and at
all sufficiently small positive gaps (below `width`). -/
structure Features (lower width : ℝ) : Prop where
  regular : l.Regular
  results : ∃ h₀ T threshold, ∃ p : l.Patch,
    h₀ < width ∧ l.Context lower width p ∧
    l.Exact h₀ T threshold ∧ p.Valid ∧ l.Arises h₀ T threshold p ∧ l.Variants p

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line
