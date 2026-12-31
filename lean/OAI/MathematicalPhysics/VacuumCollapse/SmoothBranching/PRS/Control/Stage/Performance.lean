module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload.Ports
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Portray.LinkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot

/-!
# Producing the WKB game

First the setup, from the geometry estimates in `Rig` and bank compatibility.
We can afford the level-1 spreads and widths within the laser budgets.

Assembly: provide interior builders at all home slots using their zoom
geometry and lamps, and use the exterior builder. These prescriptions
are all ordinary algorithms (classical), preserving the ability to make
coherent choices of vertices.

For jobs use the corresponding responder on each side. Access relies
on the macro mediator for exactly the requested pinned problem; it can
respect the special border prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage

set_option autoImplicit false

public section

noncomputable section

open scoped Ultra.Grow

open Ultra

theorem makeSetup [Way.API] [Bank.SpotAPI] : Setup where
  core {w} hw {i} hi := by
    refine (hw.climate.rig.fare hi).harbor w.scale ?_
      (fun _ hx => (hw.seat hi).param hx)
      ((hw.climate.w i hi).2.2.2.mono w.level_le_slim)
    filter_upwards [hw.equipped, hi] with _ e hi using e.wet hi
  flux hw _ hi := by
    filter_upwards [hw.climate.rig.good, hw.equipped, hi] with _ g e hi
      using g.inlet_fluxOK hi (e.wet hi)
  ready {w} hw {i} hi := by
    obtain ⟨p, t, _⟩ := hw.climate.w i hi
    obtain ⟨q, thin, cost⟩ := hw.climate.width i hi
    refine ⟨⟨q, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩,
      (hw.climate.amplitude i hi).mono w.level_le_sub⟩
    · change w.site.width i ≺ 1
      ugrow [thin, t]
    · change (w.site.width i)⁻¹ ≲[w.scale.sub] 1
      ugrow [q, cost, w.level_le_sub]
    · change w.site.width i ≺ w.site.w i
      ugrow [thin, t]
    · filter_upwards [q, p] with _ q p using div_pos q (pow_pos p _)
    · change w.site.width i / w.site.w i ^ 2 ≺ 1
      ugrow [thin, p]
    · change (w.site.width i / w.site.w i ^ 2)⁻¹ ≲[w.scale.sub] 1
      ugrow [q, cost, t, p, w.level_le_sub]
  echo {w} hw := by
    filter_upwards [hw.climate.rig.good, hw.equipped, hw.climate.regular] with _ g e r
    intro i hi n
    have h : w.site.way.Repeat (n * w.site.ticks) := g.repeat_echo n
    constructor
    · unfold Site.inlet
      exact congr (h.inlet hi) (e.param_echo hi n)
    · unfold Site.lamp
      rw [r.width i hi n, r.amplitude i hi n, h.ζ hi]
      rfl
  copy hw hv _ h := by
    filter_upwards [h.inheritRows, h.reused hw hv, h.patches hw hv] with _ c e p
    intro i hi
    have g := (p i hi).1
    constructor
    · unfold Site.inlet
      exact congr g.inlet (e.param hi)
    · unfold Site.lamp
      rw [c.width i hi, c.amplitude i hi, g.ζ]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Stage.makeSetup

open Stab.Laser Stab.Laser.Polar Games

private theorem built [Setup] [Through.API] [Optic.API] :
    ∃ build : Settle → UnitID → IBuilder Shop.State,
    ∃ exterior : Settle → EBuilder UnitID Optic.Film,
      ∀ w : Theater, w.Online →
        (node w).Built (fun d => w.site.seed d) (build w.settle) (exterior w.settle) := by
  obtain ⟨builder, hb⟩ := Through.API.build
  obtain ⟨exterior, he⟩ := Optic.API.build
  refine ⟨fun s i => builder s.site.K (s.site.inlet i) (s.site.lamp i), exterior,
    fun w hw => ⟨Way.L_pos, fun _ hi => Setup.core hw ?_, ?_, he w hw⟩⟩
  · exact hi.mono fun h => h.1
  · intro i hi
    have active : Ev (w.site.has i) := hi.mono fun h => h.1
    exact hb _ _ (Setup.core hw active) (Setup.flux hw active) (Setup.ready hw active)

private theorem access [Setup] [Through.API] [Optic.API] [Portray.LinkAPI] [Payload.Ports]
    {w : Theater} {d : Hy Gain} {j : Job}
    (hw : w.Online) (hd : GlobalK.Limited d) (hj : j.Valid w d) :
    Nonempty ((brief w d j).Access (node w) d) := by
  obtain ⟨responder, hr⟩ := Through.API.respond
  obtain ⟨exterior, he⟩ := Optic.API.respond hw hd hj
  have p : Optic.Proper w (.reply j) d := ⟨hw, hd, by rintro _ ⟨⟩; exact hj⟩
  refine ⟨{
    k := (Optic.Ask.reply j).kind
    force := Optic.force w (.reply j)
    W := w.site.seed d
    special := j.Special
    receipt := fun q => Through.receipt (w.venue.harbor q.idx) (w.site.lamp q.idx) d
    exchange := fun n => Payload.exchange w j (j.Special ∧ n = 4)
    ii := fun slot => responder w.site.K (w.site.inlet slot.1) (w.site.lamp slot.1) d
      (Optic.Ask.reply j).kind (Optic.force w (.reply j) slot)
    e := exterior
    limited := hd
    subset := ?_
    mediates := ?_
    inside := ?_
    outside := he
  }⟩
  · intro i hi
    exact Portray.live_home (r := .reply j) (q := ⟨i, false⟩) hi
  · intro n _ _ hk
    apply Payload.Ports.mediates w j d _ p
    simpa [Optic.Ask.kind] using hk
  · intro q hq
    have active : Ev (w.site.has q.idx) :=
      (Portray.live_home (r := .reply j) (q := q) hq).mono fun h => h.1
    refine hr _ _ _ _ _ _ (Setup.core hw active) (Setup.flux hw active)
      (Setup.ready hw active) hd ?_ (Portray.force_tame p q hq) ?_
    · simp only [Optic.Ask.kind]
      split <;> simp
    · intro hs
      filter_upwards [Portray.force_special (w := w) hs] with _ h
      exact congrFun h q.val

theorem makeAPI [Setup] [Games.API] [Through.API] [Optic.API]
    [Portray.LinkAPI] [Payload.Ports] : API where
  writes := by
    obtain ⟨make, hm⟩ := Games.API.produce UnitID Shop.State Optic.Film
    obtain ⟨build, exterior, hb⟩ := built
    exact ⟨fun s => make Way.L s.site.home (build s) (exterior s),
      fun w hw => hm _ _ _ _ (hb w hw)⟩
  responds hw hd hj := by
    obtain ⟨_, _, hb⟩ := built
    obtain ⟨ha⟩ := access hw hd hj
    exact Games.API.respond (hb _ hw) ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Stage.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage
