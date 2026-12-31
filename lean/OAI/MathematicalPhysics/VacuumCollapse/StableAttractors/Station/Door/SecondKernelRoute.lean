module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondClearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

/-!
# Routes

A route is a piece of a port ray in the clear set (either time
direction). Here we collect basic facts: along any such route,
the hit point and light vector are smooth in the time and port.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology Kernel Cyl

open Ray
variable {c : Source.Config} {s : Station c}
variable {p : Port} {t : ℝ}

@[expose] def wing (s : Station c) (p : Port) (t : ℝ) := flow s.glass 0 p.time t (s.aim p)

lemma event_aim : Ray.event p.time (s.aim p) = p.1 := by
  change X.cons (p.1 0) (X.tail p.1) = _
  simp

lemma hit_self : p.hit s.glass p.time = p.1 := by
  change Ray.event _ (wing s p _) = _
  rw [wing, flow_self, event_aim]

/-- Clear path along a port ray, from its origin to time `t`. -/
structure Route (s : Station c) (p : Port) (t : ℝ) : Prop where
  ne : p.2 ≠ 0
  leg : Segment s.glass p.time t (s.aim p) s.clear

namespace Route
variable (h : Route s p t)
include h

lemma start : p.1 ∈ s.clear := event_aim ▸ h.leg.start
lemma stop : p.hit s.glass t ∈ s.clear := h.leg.mem
lemma ok : Ray.Good s.glass 0 t (wing s p t) := h.leg.flows.good

lemma aim : CAt ⊤ s.aim p :=
  (Sky.phase_reg (temporal_clear h.start) _).comp (f := fun z => (z.1, ang z.2)) p
    (contDiffAt_fst.prodMk ((contDiffAt_ang h.ne).comp _ contDiffAt_snd))

lemma hitQ :
    CAt ⊤ (Function.uncurry (Port.hit s.glass)) (p, t) ∧
    CAt ⊤ (Function.uncurry (Port.q s.glass)) (p, t) := by
  have m : CAt ⊤ (fun z : Port × ℝ => (z.1.1, ang z.1.2, z.2)) (p, t) := by
    have hp := h.ne
    unfold CAt
    fun_prop
  have k : ∀ u ∈ uIcc p.time t, CAt (⊤+1) s.glass (p.hit s.glass u) :=
    fun _ hu => (temporal_clear (h.leg.stays _ hu)).smooth
  have a := (Sky.hit_reg h.leg.flows k).comp (p, t) m
  have b := (Sky.q_reg h.leg.flows k).comp (p, t) m
  exact ⟨a, b⟩

omit h in
lemma vel : p.l s.glass t = velocity s.glass 0 t (wing s p t) := by
  unfold Port.l Port.q Sky.q
  rw [Mat.mv_neg, neg_neg]; rfl

lemma deriv : HasDerivAt (p.hit s.glass) (Ray.event 1 (rhs s.glass 0 t (wing s p t))) t :=
  h.leg.flows.event_deriv

lemma near : ∀ᶠ z in 𝓝 (p, t), Route s z.1 z.2 := by
  have a : ContinuousAt (fun z : Port × ℝ => (z.1.time, z.2, s.aim z.1)) (p, t) :=
    (by unfold Port.time; fun_prop : ContinuousAt _ _).prodMk
      (continuousAt_snd.prodMk
        (h.aim.continuousAt.comp (f := Prod.fst) (x := (p, t)) continuousAt_fst))
  filter_upwards [continuousAt_fst.snd.eventually_ne h.ne,
    a.eventually (h.leg.eventually isOpen_clear)] with _ ne g
  exact ⟨ne, g⟩

lemma l_pos : 0 < p.l s.glass t 0 := by
  rw [vel]
  exact h.ok.velocity_pos

lemma deriv_l : HasDerivAt (p.hit s.glass) ((p.l s.glass t 0)⁻¹ • p.l s.glass t) t := by
  rw [vel, ← h.ok.tick_eq, ← h.ok.base]
  exact h.deriv

lemma glass_reg :
    CAt ⊤ (s.glass ∘ Function.uncurry (Port.hit s.glass)) (p, t) :=
  (temporal_clear h.stop).smooth.comp (f := Function.uncurry _) _ h.hitQ.1

lemma l_reg : CAt ⊤ (Function.uncurry (Port.l s.glass)) (p, t) :=
  ((h.glass_reg.matInv (temporal_clear h.stop).temporal.lorentz.det).mv h.hitQ.2).neg

end Route

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door
