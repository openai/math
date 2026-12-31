module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Pantry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Turn

/-!
# Restricting the workspace

Often the apron's workspace `w.W` is smaller than the working area, e.g.,
only the sectors with layers enabled. We give a way to set up a Pantry
from a larger Ledger and stars. Symbols sealed in the core can be padded
by zero and then charged at the larger Ledger, while angle-independent symbols
can be fed in by restriction.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SmoothRepresentative
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer
open scoped Matrix Matrix.Norms.Elementwise

open MovingDomain Set
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

namespace World

variable (w : World I)

/-- Inner ledger with angles. -/
def inner (L : MovingDomain.Ledger AsymptoticVector3) :=
  (Ledger.turn L w.da).restrict w.S

/-- Restrict a turned sky to labels in the workspace. -/
def cameo (s : Sky AsymptoticVector3) : Sky (AsymptoticVector3 × (I → 𝓡)) :=
  { s.turn I with dom := w.W ×ˢ univ }

/-- Outer ledger covers the workspace, which is stable through petite movements. -/
structure Theater (L : MovingDomain.Ledger AsymptoticVector3)
    (stars : Set (Sky AsymptoticVector3)) (stop : 𝓡) : Prop
    extends world : w.OK where
  epoch : Epoch L w.start stop stars
  dom : L.clock.dom = w.U
  sub : w.U ×ˢ w.W ⊆ L.dom
  op : OpenRep w.W
  rate : ∀ t ∈ w.U, Real.exp (-w.bt) ≤ L.clock.span t
  cap : ∀ t ∈ w.U, ∀ v, ‖w.dx * v‖ ≤ 1 → ‖L.cap t v‖ ≤ 1
  move {t x v} : t ∈ w.U → x ∈ w.W → v ∈ (Ledger.pet L) t → x + v ∈ w.W

/-- Pantry from an outer ledger and extra settings. -/
def pantry (L : MovingDomain.Ledger AsymptoticVector3)
    (stars : Set (Sky AsymptoticVector3)) (stop : 𝓡)
    (tame : w.Sym → Prop) (r : 𝓡 → ℝ) (q0 : ℝ) : Pantry w where
  ledger := w.inner L
  stars := w.cameo '' stars
  stop := stop
  tame := tame
  r := r
  q0 := q0

end World

variable {w : World I}

/-- Link to the larger ledger L. -/
structure Pantry.Patch (p : Pantry w) (L : MovingDomain.Ledger AsymptoticVector3)
    (stars : Set (Sky AsymptoticVector3)) : Prop where
  ok : p.OK
  theater : w.Theater L stars p.stop
  ledger : p.ledger = w.inner L
  stars_eq : p.stars = w.cameo '' stars

namespace World.Theater

variable {L : MovingDomain.Ledger AsymptoticVector3} {stars : Set (Sky AsymptoticVector3)} {stop : 𝓡}
variable (h : w.Theater L stars stop)
include h

section
omit [DecidableEq I]

omit [Fintype I] in
theorem turn_dom : w.S ⊆ (Ledger.turn L w.da).dom :=
  fun _ hp => h.sub ⟨hp.1, hp.2.1⟩

theorem turn_epoch :
    Epoch (Ledger.turn L w.da) w.start stop (Sky.turn I '' stars) :=
  h.epoch.turn fun i => (h.da i).ne'

theorem inner_ok : (w.inner L).OK := by
  refine { h.turn_epoch.ok with
    time := ?_
    mem := ?_ }
  · exact fun hp => h.turn_epoch.ok.time (h.turn_dom hp)
  · intro p q hp hpq
    have ht := h.turn_epoch.ok.time (h.turn_epoch.ok.mem (h.turn_dom hp) hpq)
    rw [show (Ledger.turn L w.da).clock.dom = w.U from h.dom] at ht
    have hd := h.move hp.1 hp.2.1 (Ledger.mem_pet_turn.mp
      (show q.2 - p.2 ∈ (Ledger.pet (Ledger.turn L w.da)) p.1 from hpq.2)).1
    rw [Prod.fst_sub, add_sub_cancel] at hd
    exact ⟨ht, hd, trivial⟩

theorem inner_epoch :
    Epoch (w.inner L) w.start stop (w.cameo '' stars) where
  ok := h.inner_ok
  start := h.epoch.start
  stop := h.epoch.stop
  le := h.epoch.le
  connected := h.epoch.connected
  product := by
    ext p
    change p ∈ w.S ↔ p.1 ∈ L.clock.dom ∧ (w.start, p.2) ∈ w.S
    simp [h.dom, h.start]
  mono := h.turn_epoch.mono
  dichotomy := h.turn_epoch.dichotomy
  dom := by
    rintro _ ⟨s, hs, rfl⟩
    ext
    simp [cameo, Ledger.slice, inner, Ledger.restrict, h.start]
  launch := by rintro _ ⟨s, hs, rfl⟩; exact h.epoch.launch hs
  gate := by rintro _ ⟨s, hs, rfl⟩; exact h.epoch.gate hs
  wide := by
    rintro _ ⟨s, hs, rfl⟩
    exact h.turn_epoch.wide (s := s.turn I) (mem_image_of_mem _ hs)
  width := by
    rintro _ ⟨s, hs, rfl⟩
    exact h.turn_epoch.width (s := s.turn I) (mem_image_of_mem _ hs)
  jump := by
    rcases h.turn_epoch.jump with e | ⟨_, ⟨s, hs, rfl⟩, e⟩
    · exact .inl e
    · exact .inr ⟨w.cameo s, mem_image_of_mem _ hs, e⟩

end

/-- Pantry setup. -/
theorem patch {tame : w.Sym → Prop} {r : 𝓡 → ℝ} {q0 : ℝ}
    (ht : Pantry.TameLaw tame) (hq : 0 ≤ q0) (hr : ∀ t ∈ w.U, 0 ≤ r t)
    (retarded : ∀ t ∈ w.U, ∀ s ∈ uIcc w.start t, r t ≤ r s) :
    (w.pantry L stars stop tame r q0).Patch L stars where
  theater := h
  ledger := rfl
  stars_eq := rfl
  ok := {
    world := h.world
    epoch := h.inner_epoch
    dom := rfl
    span := h.rate
    tame := ht
    q0 := hq
    nonneg := hr
    retarded := retarded
    cap := by
      intro t ht z hz
      change ‖(L.cap t z.1, w.da * z.2)‖ ≤ _
      rw [Prod.norm_def, max_le_iff] at hz ⊢
      exact ⟨h.cap t ht _ hz.1, hz.2⟩
  }

end World.Theater
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
