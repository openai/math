module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.PortControlPlayback
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PoleWeather
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open Stabilization

/-!
# Lamp support and cost

The emitter templates chosen in the laser construction may have fine
features on subpower scales. For purposes of the exterior expansion,
twisting those templates gives smooth forces, vanishing both near red
and on the interior diamonds.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Ultra
open scoped FastInstances Cx

variable {d : ℕ}

namespace Emitter
open scoped Ultra.Grow

/-- A source for macro playback. -/
structure Charged (σ : Scale) (P : ℝ) (a : Hy (Emitter d)) : Prop where
  good : Ev a.Good
  width : a.width ≲ 1
  jet (i : Fin d) (x : Hy (V 4)) : AllJetAt σ.sub 1 (a.emit i).uncurry x
  twist : Ev (∀ z : ℂ, z ≠ 0 → ∀ c, Cx.Twist P z (a.send P z c))
  profile : Ev (∀ z c w, Ha.Profile ⊤ (a.send P z c w))
  send_jet {z : Hy ℂ} (hz : ‖z‖ ≐ 1)
      {c : Hy (Cx (V d))} (hc : ‖c‖ ≲[σ.sub] 1)
      (w : Hy ℂ) (x : Hy (V 4)) :
    ‖w‖ ≲ 1 → x 0 ≲ 1 → AllJetAt σ.sub 1 (a.send P z c w).uncurry x

lemma Charged.twined {K : Key} {a : Hy (Emitter d)}
    (h : Charged K.ω K.fleet.P a) {z : Hy ℂ} (hz : ‖z‖ ≐ 1)
    {c : Hy (Cx (V d))} (hc : ‖c‖ ≲[K.ω.sub] 1) :
    K.Twined z (a.send K.fleet.P z c) where
  profile := h.profile.mono fun p => p _ _
  shift := by
    have ne : Ev (‖z‖ ≠ 0) := by ugrow [hz]
    filter_upwards [ne, h.twist] with _ hn ht
    exact ht _ (norm_ne_zero_iff.mp hn) c
  jets := h.send_jet hz hc

end Emitter

variable [Base] [Layout]

structure Emitter.Fueled (e : Cal.Env) (a : Hy (Emitter d)) : Prop
    extends Charged pulse (Base.show0 e).P a where
  clear : Ev (∀ z c w i, Set.EqOn (a.send (Base.show0 e).P z c w).uncurry 0
    ((Layout.fleet e).diamond i (15 * (Layout.fleet e).L)))
  away : ∃ δ : ℝ, 0 < δ ∧ Ev (∀ z c w y,
    ‖sp y - ((Base.show0 e).site.shell.red (y 0)).1‖ < δ →
    (a.send (Base.show0 e).P z c w).uncurry y = 0)

class Lamp.API [Requested] [Lamp] : Prop where
  good {e} (he : Requested.valid e) : Emitter.Fueled e (Lamp.source e)
  eps {e} (he : Requested.valid e) :
    Ev ((Lamp.source e).eps = 1 / (10^6 * ((e.n : ℝ) + 1)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
