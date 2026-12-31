module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.IVPoleKite
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Gold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserApertureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamVenue
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Exact bordered solves

At the corrected station and near the sought pole. Actuator columns
are available (but no control of the tape). This is before normalizing
by sensors.

* Ability to solve for arbitrary high seam faults modulo these columns.
* Given a laser approximate solution (on the wedge), we can correct
  to an exact solution (on the whole chamber), spending a negligible
  further amount in columns. We retain negligible error of values on
  a slightly smaller wedge. This applies to smooth targets.
* `Subsidy`: pay for negligible force defects at a lower regularity.

We include background comparison as well. See in particular Hm5.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Set
open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser Stabilization.Branching.Stab.Laser.Aperture Stabilization.Branching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Port.Control
open scoped FastInstances Weyl.Fast Cx

local notation "pp" => pulse.poly

/-- Comparing a response to laser fields on the hardened wedge. -/
structure Reflected {θ : Turf} (wedge : Hy (Set (V 4))) (a : Hy ℝ)
    (u : Hy (Ground (Ten ℝ))) (f : Hy (ℝ → Cusp.Slots θ)) (b : Hy (Laser.Band θ)) : Prop where
  field (M : ℝ) : u ≲g[pp, Ground.Iso θ.sound (Icc (-M) M)] 1
  slots (M : ℝ) : f ≲g[pp, Gauge.ofNorm.cube θ.pitch (Icc (-M) M)] 1
  value (x : Hy (V 4)) (hx : Ev (x ∈ wedge)) (ht : x 0 ≲ 1) :
    ‖a • u.uncurry x - b.u.uncurry x‖ ≺₀[pp] 1
  slot (t : Hy ℝ) (ht : t ≲ 1) : ‖a • f t - b.slots t‖ ≺₀[pp] 1

/-- Rough solve at lower regularity. -/
def Subsidy [Tracks] {θ : Turf} {d : ℕ} (P : ℝ) (t : Hy (Take θ))
    (z : Hy ℂ) (a : Hy (Emitter d)) : Prop :=
  ∀ {f : Hy (Cx (Ground (Ten ℝ)))}, Ev (Cx.Twist P z f) →
    f ≺₀g[pulse.poly, (DrumForce θ θ.tropical (wide P)).cx] 1 →
    ∃ (c : Hy (Cx (V d))) (v : Hy (Cx (Song θ))), ‖c‖ ≺₀[pulse.poly] 1 ∧
      Ev (t.Kite z (f + a.send P z c) v)

variable [Keys] [Base] [Album.Base] [Plan] [Aperture.Data] [Fill.Rim]
    [CutD] [FixM] [Cusp.Engine] [Tracks] [Lamp]
    (e : Cal.Env) (p : Hy (Cue e))

local notation "s₀" => Base.show0 e
local notation "τ" => FixM.now e p
set_option quotPrecheck false in
local notation "p₁" => (CutD.tilt e).fn p
local notation "a₁" => Lamp.source e

structure Rough : Prop where
  on : Ev (τ).On
  lt : Ev (‖p₁‖ < 6)
  power : Ev ((p₁).1 = p.1)
  background : Reflected ((Fill.rim e).D (Aperture.view e p₁) (-1) 0) 1
    (τ).u (τ).slots ((Aperture.band e).fn p₁)
  border {z : Hy ℂ} (hz : Ev ((s₀).Pinning (Album.Base.R e) p.1 z true)) : Ev ((τ).Border z a₁)
  subsidy {z : Hy ℂ} (hz : Ev ((s₀).Pinning (Album.Base.R e) p.1 z true)) :
    Subsidy (s₀).P τ z a₁
  decode {z : Hy ℂ} {q : Hy (Cx (Ground (Ten ℝ)))} {c : Hy (Cx (V e.n))}
      {d : Hy (Cx (Laser.Band e.θ))}
      (hz : Ev ((s₀).Pinning (Album.Base.R e) p.1 z true))
      (ht : Request.TargetOK s₀ z q 0)
      (hc : ‖c‖ ≲[pulse.sub] 1)
      (hd : Answer (((Aperture.band e).fn p₁).take (s₀).toTake)
        (Album.Base.venue e + 4) (zone e p₁) .pin z (q + (a₁).send (s₀).P z c) 0 d) :
    ∃ (c' : Hy (Cx (V e.n))) (v : Hy (Cx (Song e.θ))),
      ‖c' - c‖ ≺₀[pp] 1 ∧ Ev ((τ).Fly z (q + (a₁).send (s₀).P z c') v) ∧
      ∀ w : Hy ℂ, ‖w‖ ≲ 1 →
        Reflected ((Fill.rim e).D (Aperture.view e p₁) (-1) 0) (pulse.a ^ 4)
          (v w).u (v w).slots (d w)

class RoughAPI [Requested] : Prop where
  rough {e : Cal.Env} (he : Requested.valid e) {p : Hy (Cue e)}
    (hp : Ev (‖p‖ < 4.5)) : Rough e p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
