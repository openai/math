module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPlans
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeContract
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutFields -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutDay

-- internal

/-!
# Planner conclusions at the uncut host
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Ribbon ER

/-- Regular-axis dot as read on the designated regular part in lab coordinates. -/
@[expose] def uDot [Epoch] : ℋ (Knob → Kit.Lens → Stitch.Dot) :=
  fun k l =>
    let t := (album l).s.lo + l.t
    (gPartOn k (chartOn k (X.cons t Cyl.focus)), (uDraftOn k).slots t)

/-- Ribbon planning for the chosen uncut data. Extracts from `Delivery` at the
chosen draft; gives also the echoing regular-axis dots, the prescriptions from
the plan, focus, and a conditional sharp calibration at the waist.

This is planning, not yet certification of actual optical transmission. -/
structure PlanBook [Epoch] (k : ℋ Knob) (l : ℋ Kit.Lens) : Prop where
  sound : ordinary.Safe {d : Stitch.Dot | d.Solid} (uDot k l)
  spot : Ev (∀ j, uDot k (l.shift j) = uDot k l)
  lift : Ev (uLift k l = (uDot k l).lift)
  seed : Ev (uSeedOn k l = (uPlan k l).seed)
  inc : Ev (uIncOn k l = (uPlan k l).ann.incoming (album l).s (uTubeOn k l) (uLift k l))
  test : ((uReel k).test l).Shuttered
  fermi : ((uReel k).test l).Fermi (0 : ℋ (X 0)) (fun _ => uTubeOn k l)
  ann : ((uReel k).test l).AnnOK (0 : ℋ (X 0)) (fun _ => (uPlan k l).ann)
  rotation : Ev ((uPlan k l).focus.O = (uPlan k l).ann.O)
  focus : Lens.Focused (uPlan k l).focus (uTubeOn k l) (uFieldsOn k l)
    (l.txLeg k.1) ((l.txLeg k.1).before (tensor (gHostNiceOn k))) (lensPrice l.track)
  sharp {d : ℋ ℝ} :
    K.g.Dom d shutter →
    Leg.Stable ((txWire k.1 l.track).leg l.index) ((wire l.track).leg l.index) d →
    Sharp l (uSeedOn k l)

/-- Planning conclusions for every admissible knob and active lens. -/
theorem planBook : Usually (∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) →
    ∀ l : ℋ Kit.Lens, Ev l.Ok → PlanBook k l) := /-impl-/ by
  refine Studio.today.mono ?_
  rintro _ ⟨ok, c, lad⟩ k hk l hl
  have h : Studio.Seal k := ⟨ok, hk⟩
  have r : ((uReel k).reed l).Request l (fun _ => uBid k l) :=
    h.request h.knob h.seat h.solution.periodic hl
  have d := h.planner.works hl r
  have axis (i : ℋ Kit.Lens) : Ev (Studio.snapshot (uDraftOn k) i = uDot k i) :=
    (h.seat.on_axis _).mono fun e => Prod.ext e rfl
  refine
    { sound := (h.seat.button_safe _).congr (axis l)
      spot := ?_
      lift := (axis l).mono fun e => congrArg Stitch.Dot.lift e
      seed := Ev.all rfl
      inc := Ev.all rfl
      test := d.test
      fermi := d.fermi
      ann := d.ann
      rotation := d.rotation
      focus := d.focus (Q := fun _ => uFieldsOn k l) (Ev.all rfl) (h.full.graph hl)
      sharp := d.sharp h.knob.fst (h.basic h.knob hl h.seat h.solution.periodic).1 }
  refine Ev.forall_iff.mpr ?_
  intro j
  evt [h.recorded.echo, hl, axis l, axis (l.shift j)] with e hl a b
  rw [← a, ← b]
  exact (e l hl j).shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
