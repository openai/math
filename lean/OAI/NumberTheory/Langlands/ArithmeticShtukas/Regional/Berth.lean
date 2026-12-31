module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Berth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Restores

/-!
# Berth geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {U : UFrame I} {c : County g K I} {x : Ramp g.clock I}

private lemma port {v : LongVisit g K I} (h : Hosts c v) :
    ∃ b : c.Port, b.d = v.d ∧ b.stop = v.stop := by
  cases c with
  | long => exact ⟨.long v h, rfl, rfl⟩
  | absolute =>
    obtain ⟨k, hk, _, _, mem⟩ := h
    refine ⟨.absolute _ mem, rfl, ?_⟩
    funext i
    change Visit.high v.d k = Visit.high _ (v.k i)
    rw [hk]

variable {Pr : Price g K} {p : Pass g K I} {s : Sign} {fc : Col → g.clock.Color}

theorem Pass.Hot.berth (h : p.Hot Pr U c x s fc) : c.Berth U x p.v p.d where
  eligible := h.shot.eligible
  port := port h.shot.hosts
  restores := h.shot.hosts.restores h.shot.eligible.ok
  tendsto := h.shot.drift

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
