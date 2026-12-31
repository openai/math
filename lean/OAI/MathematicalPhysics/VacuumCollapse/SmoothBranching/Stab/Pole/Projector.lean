module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserApertureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.LaserGlobalKBouquet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open Stabilization

/-!
# Pinned responses

We use two levels of precision, depending on the target.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Response to smooth targets near the sought pole

A version of the pinned test in Hl using extra columns. Even at the
pole we can solve linearized modulo their span. This is still at
the stage of negligible forcing errors.

No information on the leading response is required here. See
`Pole.Projector` for the case of passive targets and readings.
-/

section
open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser Stabilization.Branching.Stab.Laser.Aperture SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Ultra
open scoped FastInstances Weyl.Fast Cx

variable [Keys] [Plan] [Aperture.Data] [Album.Base] [Base] [Cusp.Engine] [Lamp]

structure Dark (e : Cal.Env) : Prop where
  border {p : Hy (Cue e)} {z : Hy ℂ} {q : Hy (Cx (Ground (EAlg.Ten ℝ)))} {m}
      (hp : Ev (‖p‖ < 6))
      (hz : Ev ((Base.show0 e).Pinning (Album.Base.R e) p.1 z true))
      (ht : Request.TargetOK (Base.show0 e) z q m) :
    ∃ (c : Hy (Cx (V e.n))), ∃ d, ‖c‖ ≲[pulse.sub] 1 ∧
      Answer (((band e).fn p).take (Base.show0 e).toTake)
        (Album.Base.venue e + 4) (zone e p) .pin z
        (q + (Lamp.source e).send (Base.show0 e).P z c) m d

class DarkAPI [Requested] : Prop where
  dark {e : Cal.Env} : Requested.valid e → Dark e

end

/-!
## Leading flash response

Special case of the pinned bordered test: when the caller supplies
a macroscopic broadcast with smooth target *outside* the diamonds
(such as a combination of actuator columns and independent passive
probes), we recover the leading response with precision outside the
active lanes. Extra column coefficients paid by the focused problem
are small here.

`Screening` records slow fields (lilts) for the background. `Flash`
records first variations. We compare the latter to the macro song,
exposing estimates for the films (fields and shadows pulled through
the frame alignment, along with slot variables). The derivatives in
these estimates are joint spacetime derivatives off the tip and scaled
derivatives in the band.

See in particular IV.Hl3.3.
-/

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser Stabilization.Branching.Stab.Laser.Aperture SmoothBranching.Stab.Laser.GlobalK Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.Exterior Stabilization.Branching.Stab.Laser.Exterior SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Ultra
open scoped FastInstances Weyl.Fast Cx

variable [Keys] [Plan] [Aperture.Data] [Album.Base] [Base]
  [Ray.Layout] [Mount] [Wrap.Data]

variable (e : Cal.Env)

local notation "B" => board e
local notation "H" => (e.θ.prominence : ℝ)

/-- Passive comparison points at the reference geometry. -/
def passive :=
  ((board e).E ∩ (board e).fleet.clear) \ (board e).fleet.lanes

structure Screening (p : Hy (Cue e)) (l₀ : Lilt e.θ) (l : Hy (Lilt e.θ)) : Prop where
  root : (B).Root (Album.Base.zero e).band.page l₀
  alignment : Ev (Wrap.Y e p = l.Y)
  slots : Ev (Wrap.slots e p = l.slots)
  origin : (B).LiltProper l₀
  proper : Ev ((B).LiltProper l)
  coherent₀ (t) :
    deriv l₀.frame t = Frame.field (EAlg.Reduced.decode ∘ l₀.under) (B).tag.r t (l₀.frame t)
  coherent : Ev (∀ t, deriv l.frame t =
    Frame.field (EAlg.Reduced.decode ∘ l.under) (B).tag.r t (l.frame t))
  rate : (B).LiltGrade .base 1 1 Set.univ H (fun _ : ℝ => l₀.film)
  change : (B).LiltGrade pulse.sub pulse.a 1 Set.univ H
    (fun _ : ℝ => l.film - l₀.film)
  passive_eval (x : Hy (V 4)) (hx : Ev (x ∈ passive e)) :
    ‖(Wrap.u e p - l.g) (l.Y x)‖ ≺₀[pulse.poly] 1

structure Flash (l₀ : Lilt e.θ) (l : Hy (Lilt e.θ)) (z : Hy ℂ) (s : Hy (Cx (Song e.θ)))
    (d : Hy (Cx (Laser.Band e.θ))) (dl₀ dl : Hy (Duo (Lilt e.θ))) : Prop where
  origin : Ev ((B).LiltPair l₀ z dl₀)
  proper : Ev ((B).LiltPair l z dl)
  reads (i) :
    Ev ((B).Reads ((s (probe i)).u.uncurry, (s (probe i)).slots) (dl₀ i))
  slots (i) : Ev ((d (probe i)).slots = (dl i).slots)
  rate (i) : (B).LiltGrade pulse.sub 1 z Set.univ H
    (fun _ : ℝ => l₀.dfilm (dl₀ i))
  change (i) : (B).LiltGrade pulse.sub (pulse.a^5) z Set.univ H
    (fun _ : ℝ => l.dfilm (dl i) - pulse.a^4 • l₀.dfilm (dl₀ i))
  passive_eval (i) (x : Hy (V 4)) (hx : Ev (x ∈ passive e)) :
    ‖((d (probe i)).u.uncurry - (dl i).g) (l.Y x)‖ ≺₀[pulse.poly] (B).fee z x

variable [Cusp.Engine] [Tracks] [Lamp] [Bouquet]

local notation "k" => key e
local notation "s₀" => Base.show0 e

structure Projector (p : Hy (Cue e)) (l₀ : Lilt e.θ) (l : Hy (Lilt e.θ)) :
    Prop extends Screening e p l₀ l where
  flash {z : Hy ℂ} {q : Hy (Cx (Ground (EAlg.Ten ℝ)))} {s w Z}
      (hz : Ev ((s₀).Pinning (Album.Base.R e) p.1 z true))
      (ht : Request.TargetOK (s₀) z q 0)
      (hc : ∀ i, Ev (∀ t, Set.EqOn (q t).uncurry 0
        ((k).fleet.diamond i (15*(k).fleet.L))))
      (hb : (k).Broadcast (s₀) width width (Bouquet.dev e) z
        (fun i => Base.level e i p.1) q 0 s w Z) :
    ∃ (c : Hy (Cx (V e.n))), ∃ d, ‖c‖ ≲[pulse.sub] pulse.a ∧
      Answer (((band e).fn p).take (Base.show0 e).toTake)
        (Album.Base.venue e + 4) (zone e p) .pin z
        (q + (Lamp.source e).send (Base.show0 e).P z c) 0 d ∧
      ∃ dl₀ dl, Flash e l₀ l z s d dl₀ dl

class ProjectorAPI [Requested] : Prop where
  showtime {e : Cal.Env} (he : Requested.valid e)
    {p : Hy (Cue e)} (hp : Ev (‖p‖ < 6)) : ∃ l₀ l, Projector e p l₀ l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
