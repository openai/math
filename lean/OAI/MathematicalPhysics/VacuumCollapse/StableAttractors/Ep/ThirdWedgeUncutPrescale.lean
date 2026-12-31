module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutInner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.Kick -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutDay

-- internal

/-!
# Station tangent response around uncut (ECouple)

Specification of one step in the coupled solver. Input an interpolated
scale rate `s` and regular/tail force `f`, subject to a step
envelope `w`. Output:

* A draft direction and witness for use in slow variations.
  This draft direction has zero **message**; combine it with incoming
  messages and virtual frame corrections per ECouple.
* A witness for `f` adapted to these expansions.
* Estimates for the acceleration response and Eulerian metric reading in the
  **reference** variation: uncompensated (no geometry drive or law
  scale feedback), all message variations just scaling by local `s`.
  This local scale is frozen for the jet estimates, not in defining
  the direction of the raw configuration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge ER

section

variable [Epoch]

namespace Draft
variable [Cur]

/-- Regular-part derivative analogous to `dacc`. -/
def daccPart (x : Draft) (B : TenF) (dx : Draft) (dB : TenF) : TenF :=
  fun y => deriv (fun p : ℝ =>
    let m := x + p • dx
    m.trim.accPart (m.trimPart (B + p • dB)) y) 0

/-- Variation with message a multiple of the uncut message. -/
def scaled (dx : Draft) (k : Knob) (c : ℝ) : Draft :=
  (dx.conf, c • msgOn k)

end Draft

variable (S : Spool) (k : ℋ Knob) (w s : ℋ (ℝ → ℝ)) (f : ℋ TenF)

/-- An envelope, scaling coefficient with extra-small derivatives, and a slow
forcing with gain relative to the envelope. -/
structure PrescaleInput : Prop where
  step : K.g.StepEnv w
  val (t : ℋ ℝ) : K.g.Dom (s t) (w t)
  drift (t : ℋ ℝ) : K.g.Drift ⊤ s t (fun _ => S.R) (H.val ^ (-1 : ℝ) * w t)
  force : S.Force (fun t => H.val ^ (-0.02 : ℝ) * w t) f

/-- An approximate inverse response to this scaling and forcing, including
representatives `dB` and `fB`. Also predicts the host velocity in macro from the
station response for unit scaling. -/
structure PrescaleOutput (dx : ℋ Draft) (dB fB : ℋ TenF) : Prop where
  tiny : S.Tiny (fun t => H.val ^ (0.0006 : ℝ) * w t) dx dB
  msg : Ev (dx.msg = 0)
  splits : Splits K.g S.slow kAcc (nTail - 1) (fun t => H.val ^ (0.001 : ℝ) * w t) f fB
  residual (x : ℋ (X 4)) :
    SplitAt K.g S.slow kAcc (nTail - 1) (fun t => H.val ^ (-0.50 : ℝ) * w t)
      ((uDraftOn k).dacc (dx.scaled k (s (x 0))) - f)
      ((uDraftOn k).daccPart (uPartOn k) (dx.scaled k (s (x 0))) dB - fB) x
  reads {y : ℋ (Aug.Run cfg ℝ)} :
    Ev (station.orbit.LinOrbit (0, station.profile, 0) y) →
    ∀ {x : ℋ (X 4)}, EuMacro k x →
      K.g.Dom (y.g x) (H.val ^ (0.001 : ℝ)) ∧
      K.g.Dom ((uDraftOn k).dlab (dx.scaled k (s (x 0))) x - s (x 0) • y.g x)
        (H.val ^ (-0.015 : ℝ) * w (x 0))

end

/-- Slow tangent atom (via station inverse), allowing a larger slow rate.
Stated with the book assumptions of the consumer; `UncutBook`, `PartBook` redundant. -/
theorem prescale : Usually (
    ∀ S : Spool, ∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) →
    UncutBook k → PartBook k → S.Ok → InnerBook S k →
    ∀ w s : ℋ (ℝ → ℝ), ∀ f : ℋ TenF, PrescaleInput S w s f →
      ∃ dx : ℋ Draft, ∃ dB fB : ℋ TenF, PrescaleOutput S k w s f dx dB fB) := /-impl-/ by
  refine Studio.today.mono ?_
  rintro _ ⟨day, c, lad⟩ S k hk _ _ ok book w s f a
  have v : Studio.Kick.Variation S w s := ⟨a.step, a.val, a.drift⟩
  obtain ⟨d, g, h, reads⟩ := v.scale (x := Studio.duo k) (m := msgOn k)
    day.inv ⟨ok, book.close⟩ book.close.msg a.force
  refine ⟨(d.1.conf, 0), d.2, g.1, h.tiny, Ev.all rfl, h.splits, h.residual, ?_⟩
  intro y hy z hz
  have pass : Studio.Seal k := ⟨day, hk⟩
  exact reads hy ((pass.seat.clear.at_ _).sky hz.1 hz.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
