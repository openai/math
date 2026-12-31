module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.IVPairSwitch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.East
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.Threat
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.OpticsReserve
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Jacket
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Safe ray systems and layout clearance

A fleet's diamonds (its interaction neighborhoods) lie strictly in
the I tube. The lane system has tangential approach to the source,
and we have clearance from dirt. See `Safe`.

For the campaign, in particular, we choose a whole fleet avoiding
prescribed protected sets (`Threat`). The bridge can be protected
in an open set (`ban`) where we don't even allow the closure of
the lanes.

These statements precede specifying the wedge (for full regularity
through wedges see the tail results).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Port.Control

def source (s : Cal.Shell) : Set (V 4) := {x | sp x = (s.red (x 0)).1}

namespace Fleet
open SmoothBranching.Stab.Laser.Ray.Fleet

variable {n : ℕ} {f : Fleet n} {x : V 4}

lemma mem_collision {i} (hx : x ∈ f.diamond i f.maxT) : x ∈ f.collision :=
  ⟨i, 0, by simpa⟩

lemma LocalOK.exterior_of (G : f.LocalOK) (hx : x ∉ f.collision) : x ∈ f.exterior :=
  fun i k h => hx ⟨i, k, f.diamond_mono i G.eight (G.hole_diamond i h)⟩

end Fleet

structure Safe {n : ℕ} (f : Fleet n) (φ : Cal.Farm) (s : Cal.Shell)
    (j : Next.Beam) (m : ℕ) : Prop where
  full : f.Full m (source s)
  jacket : Jacket f j m (source s)
  tube {x} : x ∈ closure f.collision → rad (sp x) < φ.rho
  clean : Disjoint (closure f.lanes) s.dirty
  clean_collision : Disjoint (closure f.collision) s.dirty
  tangent (c : ℝ) (hc : 0 < c) : ∃ δ > 0, ∀ t x,
    tx t x ∈ closure f.lanes → ‖x - (s.red t).1‖ < δ →
      |(s.red t).2 ⬝ᵥ (x - (s.red t).1)| ≤ c * ‖x - (s.red t).1‖

section Sky

open Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Filter
variable {θ : Turf}

/-- Continuing a fleet into the expanding chamber. -/
structure LitSky (s : Show θ) (w east : Beam) : Prop where
  compat (x : V 4) (h : radF (sp x) ∈ Ico 0.114 0.134) :
    east.ρ x = w.ρ (World.switchF x) ∧ east.φ x = w.φ (World.switchF x)
  road {q : ℕ} (lo : 10^9 ≤ q) (hi : q ≤ θ.L^2)
      {A B : Set Sp} {a : Bichar.Met} :
    (∀ x ∈ closure A, 0.114 ≤ radF (sp x)) →
    B ⊆ A → (∀ x ∈ closure B, radF (sp x) < 0.134) →
    EqOn a (beamSymbol s.site.e) (closure A) →
    east.Road A B a s.P q (Tiny q)
  gap {q : ℕ} (lo : 10^9 ≤ q) (hi : q ≤ θ.L^2) :
    ∀ᶠ K : ℝ in atTop, ∀ x : V 4, 0.114 ≤ radF (sp x) →
      east.ρ x ≤ 1 → east.age x ≤ Long q * Real.log K →
      K ^ (-0.125 : ℝ) ≤ s.site.shell.rev.sheet.gap (Cyl.revT x)

def eastSky (s : Show θ) (w : Beam) : Beam :=
  Classical.epsilon (LitSky s w)

abbrev LongSky (s : Show θ) (w : Beam) := LitSky s w (eastSky s w)

end Sky

namespace Layout

open Optics

class Suit where
  beam : Cal.Env → Next.Beam

variable [Base] [Layout]

structure Valid [Suit] [Threats] (e : Cal.Env) : Prop where
  safe : Safe (fleet e) e.farm (Base.show0 e).site.shell (Suit.beam e) (e.θ.S / 10^15)
  open_ban : IsOpen (ban e)
  per {x} : x ∈ ban e → ∀ k, x + (fleet e).step k ∈ ban e
  bridge : (Threats.threat e).bridge ⊆ ban e
  green : closure (fleet e).lanes ∩ (Threats.threat e).green ⊆ source (Base.show0 e).site.shell
  lanes_ban : Disjoint (closure (fleet e).lanes) (closure (ban e))
  collision_ban : Disjoint (closure (fleet e).collision) (closure (ban e))
  collision_green : Disjoint (closure (fleet e).collision) (Threats.threat e).green
  collision_port : Disjoint (closure (fleet e).collision) (Threats.threat e).port
  locus : Disjoint (closure (fleet e).collision) (Base.show0 e).scene.setup.locus
  sky : LongSky (Base.show0 e) (Suit.beam e)

class World [Requested] [Suit] [Threats] : Prop where
  valid {e} : Requested.valid e → Valid e

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
