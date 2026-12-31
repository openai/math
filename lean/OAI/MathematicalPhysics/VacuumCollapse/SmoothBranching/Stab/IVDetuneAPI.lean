module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.HaCure
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

open Stabilization

/-!
# Moving the parked poles

The final forward laser keeps a rank certificate. Now the calibrated
nonlinear solver lets us change the target readings of an east device.
It's a whole disk of vacuum pairs (Lipschitz in both chamber fields);
we retain forward stability and all the marks of the shrinking chamber.
Cf. final tuning step before splitting.

We need no rank certificate on the new disk. Thus `Headliner`, not
`Rendered`. Also, of course, east policy invariants are not required
once we're moving its readings.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab

open Stabilization.Branching.Cal Filter
open scoped Topology

section

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks]

structure Headliner (e : Env) (s : Show e.θ) : Prop where
  deck : Decking e true s
  ready : s.Ready
  stable : s.Stable
  golden : s.Golden
  built : Page.Built e.θ s.tape
  fort : Ha.Fort e.θ s.setup s.east s.xi s.cap s.u s.v (e.θ.S * 90 / 100 : ℕ) s.P
  clearI (t x) : x ∈ Ha.ki → s.setup.shrink.C s.u t x = 0
  clearE (t x) : x ∈ Ha.ke s.cap → (s.east.expand s.xi).C s.v t x = 0
  vac : Ha.VacPair s.cap s.u s.v

namespace Headliner

variable {e : Env} {s : Show e.θ} (h : Headliner e s)
include h

lemma story : Story e true s := h.deck.duet.story

lemma header : Header e.farm (Cal.cap true) s.site.shell := h.story.posture.header

lemma marks : SiteMarks e s.site := h.deck.cues.marks

lemma legit : Legit e := h.story.legit

lemma cap : s.cap = 0.196 := h.story.cap

lemma period : s.P = s.site.P := h.story.period

lemma mantle : Ha.Mantle s.cap s.site.g s.u s.v := h.story.mantle

end Headliner

structure Headliner.Sync (e : Env) (s t : Show e.θ) : Prop where
  headliner : Headliner e t
  period : t.P = s.P
  setup : t.setup = s.setup
  east : t.east = s.east
  cap : t.cap = s.cap
  rates : t.rates = s.rates
  damp : t.damp = s.damp
  cut : t.cut = s.cut

end

open scoped FastInstances in
def Headliner.Lip (e : Env) {X : Type*} [PseudoMetricSpace X] (s : X → Show e.θ)
    (U : Set X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ U →
    Ground.Iso e.θ.pitch Set.univ ((s x).u - (s y).u) (C * dist x y) ∧
    Ground.Iso e.θ.pitch Set.univ ((s x).v - (s y).v) (C * dist x y)

open Ultra

class KickDiskAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] : Prop where
  disk {e : Env} {s : Console e.θ} (h : Rendered e true s.toShow)
      (hk : Keyed e s.site s.cmd) (hs : s.Stable) :
    ∃ (t : (s.cmd.device.rows → ℝ) → Show e.θ) (U : Set (s.cmd.device.rows → ℝ)),
      U ∈ 𝓝 0 ∧ t 0 = s.toShow ∧ Headliner.Lip e t U ∧
      (∀ x : Hy (s.cmd.device.rows → ℝ), Near (𝓝 0) x →
        s.Limit (t x).toTake ∧ s.Near (t x).toTake) ∧
      ∀ x ∈ U, Headliner.Sync e s.toShow (t x) ∧
        ∃ z : Hb.Knob → ℝ, s.cmd.device.Live (t x).site.e z ∧
          ∀ i : s.cmd.device.rows, s.cmd.device.val (t x).site.e z i = x i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
