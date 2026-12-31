module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Alley

/-!
# Common ratio from the room gauge to either campaign
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot

open LatticeModifications Supply Gig Latitude Clearance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}


variable {U : UFrame I} {c : County g K I} {x : Ramp g.clock I}
variable {Pr : Price g K} {p : Pass g K I} {s : Sign} {fc : Col → g.clock.Color}

variable (h : p.Hot Pr U c x s fc)
include h

variable {δ : Nat.Primes} {l : g.setup.Scope δ} {J : Type}
variable {V : UFrame J} {b : U.Branch V} {T : J → AlleyTerrain l}
variable (z : Alley p.v x b.base T)
include z

lemma current :
    Current b x.shape (settlementSchedule c.r x) (fun j => (T j).sched) p.d := by
  apply Current.visit h.shot.drift
  intro a _
  refine Eventually.of_forall fun j => ?_
  change g.clock.shift (-0) ((T j).colors a) = _
  rw [neg_zero, ClockData.shift_zero, z.colors]
  try rfl

lemma briefing :
    Schedule.Briefing (settlementSchedule c.r x) b (fun j => (T j).sched)
      x.shape (g.clock.vol p.d) :=
  (h.current z).briefing

lemma quotients :
    Schedule.Quotients (settlementSchedule c.r x) b.reindex (fun j => (T j).sched)
      x.shape (fun _ => g.clock.vol p.d) :=
  (h.briefing z).quotients

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot
