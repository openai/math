module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Light beam geometry

In Xf–Ho a key resource is a supply of lights (null generators)
from vertices in a small tube. Both a direction and the vertex itself
can be varied in open sets. The geometry developed here supports probes
on both the main and fake metric in a header. Cf. Xc, Xn2.

We distinguish:

* `Sight`: a direction clear of dirt, in the open sector.
* `Beam`: additionally nonpolar (at label and crossing).
* `ClearI`, `ClearX`: no self meetings modulo nonzero periods.

Vertex in I, closed tube allowed (`Port` uses open tube). See also
`Cal.Site.Face` for definitions.

The whole ray through I on each sight is common between fake
and actual metrics. The label and its rank test then work on the actual
metric too, using the gentle dynamics near the sheet. Incidence is
compatible between I and X, and properties such as exit and
nonconjugacy on the forward ray to stage boundary also hold in actuality.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Cyl
open scoped Topology

/-- Ray incidence through a region, both sides of the vertex included.
No momentum normalization. -/
structure RayOn (g : Met) (U : Set (V 4)) (z : V 4) (p : V 3) (y : V 4) : Prop where
  through : Through g U (z 0) (sp z, p) (y 0)
  pos : (ray g (z 0) (sp z, p) (y 0)).1 = sp y

section

variable (r : ℝ) (s : Shell) (z : V 4) (p : V 3)

/-- Through the I shell from chamber vertex. -/
abbrev ReachI (y : V 4) := RayOn s.i (shell 0 Sector.R) z p y

/-- Through stage from chamber vertex (X event). -/
abbrev ReachX (x : V 4) := RayOn (met s.g) (Sector.stage r) (ofI z) p x

abbrev FakeI (y : V 4) := RayOn s.fi (shell 0 Sector.R) z p y
abbrev FakeX (x : V 4) := RayOn (met s.f) (Sector.stage r) (ofI z) p x

/-- Self-clearance mod echoes in chamber I. -/
def ClearI : Prop :=
  ∀ ⦃k : ℤ⦄ ⦃y : V 4⦄, ReachI s z p y →
    ReachI s z p (y + tx (k * s.P) 0) → k = 0

/-- Self-clearance mod echoes through the stage. -/
def ClearX : Prop :=
  ∀ ⦃k : ℤ⦄ ⦃x : V 4⦄, ReachX r s z p x →
    ReachX r s z p (Real.exp (-(k * s.P)) • x) → k = 0

@[simp] lemma reachI_rep (n : ℕ) (y : V 4) :
    ReachI (s.rep n) z p y ↔ ReachI s z p y := .rfl

@[simp] lemma reachX_rep (n : ℕ) (x : V 4) :
    ReachX r (s.rep n) z p x ↔ ReachX r s z p x := .rfl

end

namespace RayOn

variable {g : Met} {U : Set (V 4)} {z y : V 4} {p : V 3}

lemma of_through {t : ℝ} (ht : Through g U (z 0) (sp z, p) t) :
    RayOn g U z p (tx t (ray g (z 0) (sp z, p) t).1) where
  through := by rwa [tx_zero]
  pos := by rw [tx_zero, sp_tx]

lemma mem (h : RayOn g U z p y) : y ∈ U := by
  simpa only [h.pos, tx_sp] using h.through.mem _ right_mem_uIcc

lemma unique {y' : V 4} (h : RayOn g U z p y) (h' : RayOn g U z p y') (ht : y 0 = y' 0) :
    y = y' := by
  rw [← tx_sp y, ← h.pos, ht, h'.pos, tx_sp]

lemma incidence_iff {R d : ℝ} :
    Incidence g R d z p y ↔ rad p = 1 ∧ 0 ≤ d * (y 0 - z 0) ∧ RayOn g (shell 0 R) z p y :=
  ⟨fun h => ⟨h.unit, h.sign, h.through, h.pos⟩, fun ⟨u, d, h⟩ => ⟨u, d, h.through, h.pos⟩⟩

lemma of_incidence {R d : ℝ} (h : Incidence g R d z p y) : RayOn g (shell 0 R) z p y :=
  (incidence_iff.mp h).2.2

end RayOn

/-- An excursion cost for the through-rays, not depending on period directly. -/
def sightCost (φ : Farm) (r : ℝ) (s : Shell) : ℝ :=
  2 + sSup {c | ∃ z p x, Sight φ s z p ∧ ReachX r s z p x ∧ ofI z 0 ≤ x 0 ∧
    c = 2 * |toI x 0 - z 0|}

@[simp] lemma sightCost_rep (φ : Farm) (r : ℝ) (s : Shell) (n : ℕ) :
    sightCost φ r (s.rep n) = sightCost φ r s := by simp only [sightCost, sight_rep, reachX_rep]

/-- Package for sight rays in a header, I coordinates. -/
structure VisionI (φ : Farm) (s : Shell) (z : V 4) (p : V 3) : Prop where
  vertex : s.sheet.Vertex s.fi Sector.R z
  start : ReachI s z p z
  past {t : ℝ} : t ≤ z 0 → Through s.i (shell 0 Sector.R) (z 0) (sp z, p) t
  clean {y} : ReachI s z p y → y ∉ s.dirty
  fake {y} : ReachI s z p y ↔ FakeI s z p y
  agree {y} : ReachI s z p y →
    ray s.i (z 0) (sp z, p) (y 0) = ray s.fi (z 0) (sp z, p) (y 0)
  lens {t} : Through s.i (shell 0 Sector.R) (z 0) (sp z, p) t →
    t ≠ z 0 → Lens s.i (z 0) (sp z, p) t
  unique {y} : ReachI s z p y → y ≠ z → ∀ {q}, Sight φ s z q →
    ReachI s z q y → dir q = dir p
  approaches : s.sheet.Approaches s.i (z 0) (sp z, p)
  rank : s.sheet.SkyRank s.i (z 0) (sp z, p)
  label : s.sheet.label s.i (z 0) (sp z, p) = s.sheet.label s.fi (z 0) (sp z, dir p)
  nonpolar : Incoming s z p →
    s.sheet.label s.i (z 0) (sp z, p) ≠ s.src (z 0) ∧
    s.sheet.label s.i (z 0) (sp z, p) ≠ s.sink (z 0)
  hit : ∃! y, ReachI s z p y ∧ s.sheet.gap y = 0
  hit_future {y} : ReachI s z p y → s.sheet.gap y = 0 → z 0 < y 0
  hit_rank {y} : ReachI s z p y → s.sheet.gap y = 0 →
    s.sheet.SkyRank s.i (y 0) (pRay s.i (z 0) (sp z, p) (y 0))
  misses {y} : ReachI s z p y → Outgoing s z p →
    sp y ≠ (s.red (y 0)).1

/-- Package for sight rays through the stage. -/
structure VisionX (φ : Farm) (r : ℝ) (s : Shell) (z : V 4) (p : V 3) : Prop where
  start : ReachX r s z p (ofI z)
  past {t : ℝ} : t ≤ ofI z 0 →
    Through (met s.g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t
  exit : Sector.Exit s.g r (ofI z 0) (sp (ofI z), p)
  avoids {x} : ReachX r s z p x → x ∉ Sector.zone φ.locus
  clean {x} : ReachX r s z p x → toI x ∉ s.dirty
  fake {x} : ReachX r s z p x ↔ FakeX r s z p x
  agree {x} : ReachX r s z p x →
    ray (met s.g) (ofI z 0) (sp (ofI z), p) (x 0) =
    ray (met s.f) (ofI z 0) (sp (ofI z), p) (x 0)
  lens {t} : Through (met s.g) (Sector.stage r) (ofI z 0) (sp (ofI z), p) t →
    t ≠ ofI z 0 → Lens (met s.g) (ofI z 0) (sp (ofI z), p) t
  unique {x} : ReachX r s z p x → x ≠ ofI z → ∀ {q}, Sight φ s z q →
    ReachX r s z q x → dir q = dir p
  chamber {y} : ReachI s z p y ↔ ReachX r s z p (ofI y) ∧ rad (sp y) ≤ Sector.R
  time {y y'} : ReachI s z p y → ReachI s z p y' →
    (ofI y 0 ≤ ofI y' 0 ↔ y 0 ≤ y' 0)
  past_chamber {x} : ReachX r s z p x → x 0 ≤ ofI z 0 → ReachI s z p (toI x)
  cost {x} : ReachX r s z p x → ofI z 0 ≤ x 0 → |toI x 0 - z 0| < sightCost φ r s / 2
  clear : ClearX r s z p → ClearI s z p
  clear_of : ClearI s z p → sightCost φ r s ≤ s.P → ClearX r s z p

structure BeamLaws (φ : Farm) (r : ℝ) (s : Shell) : Prop where
  score_in {z : V 4} {p : V 3} : rad (sp z) ≤ φ.rho → rad p = 1 →
    (rad (s.sheet.label s.fi (z 0) (sp z, p) - s.src (z 0)) < 0.5 ∨
      rad (s.sheet.label s.fi (z 0) (sp z, p) - s.sink (z 0)) < 0.5) →
    0 < φ.ok (sp z) (-p)
  score_out {z : V 4} {p : V 3} {y} : rad (sp z) ≤ φ.rho →
    Incidence s.fi Sector.R 1 z p y → s.sheet.gap y = 0 →
    (rad (angle (sp y) - s.src (y 0)) < 0.5 ∨ rad (angle (sp y) - s.sink (y 0)) < 0.5) →
    0 < φ.ok (sp z) (-p)
  visionI {z p} : Sight φ s z p → VisionI φ s z p
  visionX {z p} : Sight φ s z p → VisionX φ r s z p
  sight_shift {z p} (k : ℤ) : Sight φ s (z + tx (k * s.P) 0) p ↔ Sight φ s z p
  beam_shift {z p} (k : ℤ) : Beam φ s (z + tx (k * s.P) 0) p ↔ Beam φ s z p
  port_shift {z} (k : ℤ) : Port φ s (z + tx (k * s.P) 0) ↔ Port φ s z
  reachI_shift {z p y} (k : ℤ) :
    ReachI s (z + tx (k * s.P) 0) p (y + tx (k * s.P) 0) ↔ ReachI s z p y
  reachX_shift {z p x} (k : ℤ) :
    ReachX r s (z + tx (k * s.P) 0) p (Real.exp (-(k * s.P)) • x) ↔ ReachX r s z p x
  clearI_shift {z p} (k : ℤ) : ClearI s (z + tx (k * s.P) 0) p ↔ ClearI s z p
  clearX_shift {z p} (k : ℤ) : ClearX r s (z + tx (k * s.P) 0) p ↔ ClearX r s z p
  sight_nhds {z p} : Sight φ s z p →
    ∀ᶠ w in 𝓝 (z,p), rad (sp w.1) ≤ φ.rho → Sight φ s w.1 w.2
  beam_nhds {z p} : Beam φ s z p →
    ∀ᶠ w in 𝓝 (z,p), rad (sp w.1) ≤ φ.rho → Beam φ s w.1 w.2
  port_nhds {z} : Port φ s z → ∀ᶠ y in 𝓝 z, Port φ s y
  frequently_beam {z p} : Sight φ s z p → ∃ᶠ q in 𝓝 p, Beam φ s z q
  port_beam {z} : Port φ s z → ∃ p, Beam φ s z p

class BeamAPI [SiteCore] : Prop where
  laws {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s → BeamLaws φ r s
  rayOn_dir {g U z p y} : RayOn g U z (dir p) y ↔ RayOn g U z p y

namespace Header

variable [SiteCore] [BeamAPI] {φ : Farm} {r : ℝ} {s : Shell}
lemma beams (hs : Header φ r s) : BeamLaws φ r s := BeamAPI.laws hs
end Header

export BeamAPI (rayOn_dir)

variable {r : ℝ} {s : Shell} {z : V 4} {p : V 3} {n : ℕ}

lemma ClearI.rep (h : ClearI s z p) (hn : 0 < n) : ClearI (s.rep n) z p := by
  intro k y h1 h2
  have : k * n = 0 := h h1 (by
    simpa only [Shell.rep_P, ← mul_assoc, Int.cast_mul, Int.cast_natCast] using! h2)
  exact (mul_eq_zero.mp this).resolve_right (by positivity)

lemma ClearX.rep (h : ClearX r s z p) (hn : 0 < n) : ClearX r (s.rep n) z p := by
  intro k x h1 h2
  have : k * n = 0 := h h1 (by
    simpa only [Shell.rep_P, ← mul_assoc, Int.cast_mul, Int.cast_natCast] using! h2)
  exact (mul_eq_zero.mp this).resolve_right (by positivity)

section
variable [SiteCore] [BeamAPI]

lemma reachI_dir {y} : ReachI s z (dir p) y ↔ ReachI s z p y := rayOn_dir
lemma reachX_dir {x} : ReachX r s z (dir p) x ↔ ReachX r s z p x := rayOn_dir

lemma clearI_dir : ClearI s z (dir p) ↔ ClearI s z p := by
  simp only [ClearI, reachI_dir]

lemma clearX_dir : ClearX r s z (dir p) ↔ ClearX r s z p := by
  simp only [ClearX, reachX_dir]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
