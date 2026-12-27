module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Sums
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.LogRank

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TasksAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion

open _root_.CategoryTheory CategoryTheory P3.Vol P2

variable {P : Probe} [P.Saturated]

def archRank (W : Ban ℝ P) : EdgeKit.RankFunc W :=
  fun {_ _} M => Ban.evalMatRank (RingHom.id (End W)) M

lemma tasks_sums {R : Realization} [R.World] {A t G} (h : tasks R A t G) : G.Sums := by
  rw [tasks_eq] at h; obtain ⟨-,C,rfl⟩ := h; exact Web.Cast.sums _

lemma tasks_thorough {R : Realization} [R.World] {A t G} (h : tasks R A t G) :
    G.Thorough (archRank _) := by
  rw [tasks_eq] at h; obtain ⟨-,C,rfl⟩ := h; exact Web.Cast.thorough _ R.W.finite

end BSD.P6.Motion

namespace BSD.P4.Context
open _root_.CategoryTheory CategoryTheory P6.Motion P3.Vol

variable {C : Context} {t} {G : EdgeKit C.R.W.arch (Cab t)} {s z : Finset ℝ}

lemma Covers.sums (hs : C.Covers G s) : G.Sums := by
  obtain ⟨_,_,m⟩ := hs.active
  exact tasks_sums m

lemma Covers.thorough (hs : C.Covers G s) : G.Thorough (archRank _) := by
  obtain ⟨_,_,m⟩ := hs.active
  exact tasks_thorough m

end BSD.P4.Context

end OAI.NumberTheory.BirchSwinnertonDyer
