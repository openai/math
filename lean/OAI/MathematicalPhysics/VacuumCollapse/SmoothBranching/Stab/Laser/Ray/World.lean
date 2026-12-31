module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Threat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Layout.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Jacket

/-!
# Safe ray systems and layout clearance

A fleet's diamonds (its interaction neighborhoods) lie strictly in
the I tube. The lane system has tangential approach to the source,
and we have clearance from dirt and through E. See `Safe`.

For the campaign, in particular, we choose a whole fleet avoiding
prescribed protected sets (`Threat`). The bridge can be protected
in an open set (`ban`) where we don't even allow the closure of
the lanes.

These statements precede specifying the wedge (for full regularity
through wedges see the tail results).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Port.Control

def source (s : Cal.Shell) : Set (V 4) := {x | sp x = (s.red (x 0)).1}

namespace Fleet

/-- Neighborhoods of interactions, including echoes. -/
def collision {n : ℕ} (f : Fleet n) : Set (V 4) :=
  {x | ∃ i k, x - f.step k ∈ f.diamond i f.maxT}

variable {n : ℕ} {f : Fleet n} {x : V 4}

lemma mem_collision {i} (hx : x ∈ f.diamond i f.maxT) : x ∈ f.collision :=
  ⟨i, 0, by simpa⟩

lemma LocalOK.exterior_of (G : f.LocalOK) (hx : x ∉ f.collision) : x ∈ f.exterior :=
  fun i k h => hx ⟨i, k, f.diamond_mono i G.eight (G.hole_diamond i h)⟩

end Fleet

structure Safe {n : ℕ} (f : Fleet n) (φ : Cal.Farm) (s : Cal.Shell)
    (j : Next.Beam) (m : ℕ) (R : ℝ) : Prop where
  full : f.Full m (source s)
  jacket : Jacket f j m (source s) s.e R
  tube {x} : x ∈ closure f.collision → rad (sp x) < φ.rho
  clean : Disjoint (closure f.lanes) s.dirty
  clean_collision : Disjoint (closure f.collision) s.dirty
  tangent (c : ℝ) (hc : 0 < c) : ∃ δ > 0, ∀ t x,
    tx t x ∈ closure f.lanes → ‖x - (s.red t).1‖ < δ →
      |(s.red t).2 ⬝ᵥ (x - (s.red t).1)| ≤ c * ‖x - (s.red t).1‖
  avoids {x : V 4} : rad (sp x) ∈ Icc 0.114 R →
    (swap j).ρ x < 14 → sp x ∉ φ.locus

namespace Layout

open Optics

class Suit where
  beam : Cal.Env → Next.Beam

variable [Base] [Layout]

structure Valid [Suit] [Threats] (e : Cal.Env) : Prop where
  safe : Safe (fleet e) e.farm (Base.show0 e).site.shell (Suit.beam e) (e.θ.S / 10^15) 0.196
  open_ban : IsOpen (ban e)
  per {x} : x ∈ ban e → ∀ k, x + (fleet e).step k ∈ ban e
  bridge : (Threats.threat e).bridge ⊆ ban e
  green : closure (fleet e).lanes ∩ (Threats.threat e).green ⊆ source (Base.show0 e).site.shell
  lanes_ban : Disjoint (closure (fleet e).lanes) (closure (ban e))
  collision_ban : Disjoint (closure (fleet e).collision) (closure (ban e))
  collision_green : Disjoint (closure (fleet e).collision) (Threats.threat e).green
  collision_port : Disjoint (closure (fleet e).collision) (Threats.threat e).port
  locus : Disjoint (closure (fleet e).collision) (Base.show0 e).scene.setup.locus

class World [Requested] [Suit] [Threats] : Prop where
  valid {e} : Requested.valid e → Valid e

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray
