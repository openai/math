module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Request
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Light
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Feeding a border correction to a target
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Laser
  Stabilization.Branching.Stab.Laser.GlobalK

open SmoothBranching.EAlg Stabilization.Branching.EAlg Ultra SmoothBranching.Stab.Pole Stabilization.Branching.Stab.Pole SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control
open scoped FastInstances

variable {z : Hy ℂ}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : ℝ} {a b : Hy (Cx (Ground E))}

private lemma profile_sum (h : Ev (∀ w, Ha.Profile ⊤ (a w)))
    (k : Ev (∀ w, Ha.Profile ⊤ (b w))) :
    Ev (∀ w, Ha.Profile ⊤ ((a + b : Cx (Ground E)) w)) := by
  filter_upwards [h,k] with _ h k w
  exact ⟨(h w).cd.add (k w).cd,
    fun t x i => congrArg₂ (· + ·) ((h w).per t x i) ((k w).per t x i)⟩

lemma Request.Spun.append (h : Request.Spun P z a) (k : Request.Spun P z b) :
    Request.Spun P z (a+b) where
  twist := by filter_upwards [h.twist, k.twist] using fun _ h k => h.add k
  profile := profile_sum h.profile k.profile
  jet w x f g := (h.jet w x f g).add (k.jet w x f g)

end

lemma Key.Twined.append {K : Key} {a b : Hy (Cx (Ground (Ten ℝ)))}
    (h : K.Twined z a) (k : K.Twined z b) :
    K.Twined z (a+b) where
  profile := profile_sum h.profile k.profile
  shift := by filter_upwards [h.shift, k.shift] using fun _ h k => Cx.Twist.add h k
  jets w x f g := (h.jets w x f g).add (k.jets w x f g)

namespace Request.TargetOK
open scoped Ultra.Grow
open Stabilization.Branching.Stab.Laser.GlobalK.Request
  Stabilization.Branching.Stab.Laser.GlobalK.Request.TargetOK

lemma append {θ : Turf} {v : Show θ} {a b : Hy (Cx (Ground (Ten ℝ)))} {m}
    (h : TargetOK v z a m) (k : TargetOK v z b 0) :
    TargetOK v z (a+b) m := by
  refine ⟨h.force.append k.force, h.act, ?_, h.locus⟩
  obtain ⟨r,hr,h⟩ := h.away
  obtain ⟨s,hs,k⟩ := k.away
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [h,k] with _ h k w y hy
  exact (congrArg₂ (· + ·) (h w y (lt_min_iff.mp hy).1)
    (k w y (lt_min_iff.mp hy).2)).trans (add_zero _)

variable [Base] [Ray.Layout]

open scoped Cx in
lemma of_fuel {e d} {a : Hy (Emitter d)} (h : Emitter.Fueled e a) (hz : ‖z‖ ≐ 1)
    {c : Hy (Cx (V d))} (hc : ‖c‖ ≲[pulse.sub] 1) :
    TargetOK (Base.show0 e) z (a.send (Base.show0 e).P z c) 0 := by
  have h0 : TargetOK (Base.show0 e) z 0 0 := zero
  refine ⟨⟨?_, h.profile.mono fun k => k z c, ?_⟩, h0.act, ?_, h0.locus⟩
  · have ne : Ev (‖z‖ ≠ 0) := by ugrow [hz]
    filter_upwards [h.twist, ne] with _ g hn using g z (norm_ne_zero_iff.mp hn) c
  · exact fun w x hw hx => h.send_jet hz hc w x hw
      (.trans (.of_abs_le (.of_forall ((norm_le_pi_norm x 0).trans (le_abs_self _)))) hx)
  · exact h.away.imp fun _ k => ⟨k.1,k.2.mono fun g => g z c⟩

variable [Requested] [Lamp] [Lamp.API]

open scoped Cx in
lemma send {e} (he : Requested.valid e) (hz : ‖z‖ ≐ 1)
    {c : Hy (Cx (V e.n))} (hc : ‖c‖ ≲[pulse.sub] 1) :
    TargetOK (Base.show0 e) z ((Lamp.source e).send (Base.show0 e).P z c) 0 :=
  of_fuel (Lamp.API.good he) hz hc

end Request.TargetOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK
