module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCatalog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

/-!
# Catalog clearance

The inner rail goes through the past tail and stops at rim 98.
The extended rail goes through the full chamber. Clearance estimates
refer only to the nominal ruling line; actual drawings lie within these
halos. See `Workshop`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Wedge Kit
open Cyl Set

variable [Epoch]

/-- The halo containing all drawings. -/
structure Footprint (A : ℋ Rail) (L : ℋ Loom) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  range : Ev (t ∈ Icc A.c.s.lo A.c.hi)
  near : Fleck x (A.line t)
  ice (h : Frost A t) :
    Fleck ((uncom focus rates A.c.center) (L.back x))
      (X.cons (t + A.c.center) A.key.1)

/-- A pose sufficiently close for clearance. -/
def Nimble (L : ℋ Loom) (t : ℋ ℝ) :=
  Fleck (L.pose t) (baseLoom.pose t)

/-- Common placement properties in master and aligned coordinates. -/
structure FitsCase (A : ℋ Rail) (t : ℋ ℝ) (x z : ℋ (X 4)) : Prop where
  near : Fleck x (A.line t)
  master : Ev (x ∈ work 99)
  aligned : Ev (z ∈ interior ((drum 100).wedge ∩ (drum 100).punct))
  warm (h : ¬ Frost A t) : K.Lo 0 ((drum 100).rel z)
  endpt (h : Fleck t A.c.hi) :
    Ev (x ∉ work 97 ∧ z ∉ (drum 97).full)
  /-- Near the axis the halo is in the casing between the barriers. -/
  cuff (h : Cv ((drum 100).rel z) 0) :
    ordinary.Dom ((drum 100).v z) ((drum 100).ρ z)
  not_under : Ev (z ∉ Spool.plain.slow.under)

/-- Additional properties deep in the tail. `y` comoving point,
absolute time. -/
structure Ices (A : ℋ Rail) (y z : ℋ (X 4)) : Prop where
  deep : ¬ K.Lo 0 ((drum 100).rel z)
  shell : ordinary.Dom (depth rates A.c.center (y 0)) ((drum 100).ρ z)
  shell' : ordinary.Dom ((drum 100).ρ z) (depth rates A.c.center (y 0))
  active : Ev (z ∈ Spool.plain.slow.active)
  zone : Ev (segment ℝ (X.cons (y 0) focus) z ⊆ Spool.plain.slow.zone)
  stripe : Ev (stripe (z 0) ((drum 100).θ z) = A.c.s.ℓ)

structure HaloSafe (A : ℋ Rail) : Prop where
  warm {t : ℋ ℝ} (ht : Ev (t ∈ Icc A.c.s.lo A.c.hi)) (hw : ¬ Frost A t)
      {x : ℋ (X 4)} (hx : Fleck x (A.line t))
      {L : ℋ Loom} (h : Nimble L (x 0)) :
    FitsCase A t x (L.back x)
  cold {t : ℋ ℝ} (ht : Ev (t ∈ Icc A.c.s.lo A.c.hi)) (hc : Frost A t)
      {y : ℋ (X 4)} (hy : Fleck y (X.cons (t + A.c.center) A.key.1))
      {L : ℋ Loom} (h : Nimble L (y 0)) :
    FitsCase A t (L.chart (A.toAligned y)) (A.toAligned y) ∧ Ices A y (A.toAligned y)

structure Labelled (l : ℋ Kit.Lens) : Prop where
  halo : HaloSafe (rail l)
  /-- The inner catalog follows the nominal ruling. -/
  line (t : ℋ ℝ) (ht : Ev (t ∈ Icc (album l).s.lo (album l).hi)) :
    (Cast.Here (.rule l) (t + l.t)) ∧ Ev ((rail l).line t = (Cast.rule l).pt (t + l.t))
  terminal : Ev ((album l).hi = (Cast.rule l).stop 98 - l.t ∧ 0 < (album l).hi)
  buffer : ordinary.Dom (1 : ℋ ℝ) (album l).hi
  longer : ∃ c : ℝ, 0 < c ∧ Ev ((album l).hi + c ≤ (xAlbum l).hi)
  mast : ∃ c : ℝ, Ev ((rail l).mast ∈ Icc c (-3))
  bounded : ordinary.Dom (xAlbum l).hi 1
  magnitude (t : ℋ ℝ) (ht : Ev (t ∈ Icc (album l).s.lo (album l).hi))
      (hw : ¬ Frost (rail l) t) :
    Cast.Live (.rule l) (t + l.t)
  key : ordinary.Dom (rail l).key 1 ∧ Ev ((rail l).key.2 0 = -1)
  label : ordinary.Dom (1 : ℋ ℝ) ‖X.tail (rail l).key.1‖ ∧
    Fleck (X.tail (rail l).key.1) (Cast.rule l).y
  sample (t : ℋ ℝ) (ht : Ev (t ∈ Icc (album l).s.lo (album l).hi))
      (hc : Frost (rail l) t) :
    Fleck ((Cast.rule l).sample (t + l.t)).1 (rail l).key.1

/-- Rails (even their footprints) are disjoint, and close warm events must
come from close stamps on the same rail. -/
structure Segregated (rails : ℋ (Kit.Lens → Rail)) : Prop where
  apart {l j : ℋ Kit.Lens} (hl : Ev l.Ok) (hj : Ev j.Ok) {t s : ℋ ℝ}
      {L M : ℋ Loom} {x : ℋ (X 4)}
      (hx : Footprint (rails l) L t x) (hx' : Footprint (rails j) M s x)
      (h : Ev (L.pose = M.pose)) :
    Ev (l = j)
  fan {l j : ℋ Kit.Lens} (hl : Ev l.Ok) (hj : Ev j.Ok) {t s : ℋ ℝ}
      {L M : ℋ Loom} {x y : ℋ (X 4)}
      (hx : Footprint (rails l) L t x) (hy : Footprint (rails j) M s y)
      (hw : ¬ Frost (rails l) t) (h : Fleck x y) :
    Ev (l = j) ∧ Fleck t s

/-- Basic properties of the catalog, including clearance along inner rails. -/
structure Catalogued : Prop where
  per {l : ℋ Kit.Lens} (h : Ev l.Ok) : Labelled l
  striped {R : ℋ ℝ} (h : Ev (1 ≤ R ∧ R ≤ RSolver)) :
    Spool.Ok ⟨R, stripe⟩
  bounds : Ev (∀ t θ, stripe t θ ∈ Icc (waist 0.98) (waist 0.80))
  period : Ev (Function.Periodic stripe Δ)
  legit : Ev album.Legit
  xLegit : Ev xAlbum.Legit
  segregated : Segregated rail
  xSegregated : Segregated xRail
  echo : Ev (∀ l : Kit.Lens, l.Ok → ∀ j : ℤ,
    (survey (l.shift j)).mast = (survey l).mast ∧
    (survey (l.shift j)).key = (survey l).key ∧
    (survey (l.shift j)).hi = (survey l).hi ∧
    (survey (l.shift j)).xHi = (survey l).xHi)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
