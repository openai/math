module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.MotionTasks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical

/-!
# Supported blocks and movement licenses

`C.Covers G s` means that `s` is an allowed zone of C and the active
names for the kit G can be taken to contain s. This hypothesis will
allow all the placement equivariance tests on that block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
open _root_.CategoryTheory CategoryTheory P6.Motion P3.Vol

/-- Real support zone. -/
def RS (C : Context) (s : Finset ℝ) : Subalgebra ℝ (End C.R.W.arch) :=
  C.R.realSupport (physical (C.model.spread s))

lemma RS_mono (C : Context) : Monotone C.RS :=
  fun _ _ h => C.R.realSupport_mono (physical_mono (C.model.spread_mono h))

lemma RS_closed (C : Context) (s) : IsClosed (C.RS s : Set (End C.R.W.arch)) :=
  C.R.realSupport_closed _

/-- License to test on a zone. -/
structure Covers (C : Context) {t} (G : EdgeKit C.R.W.arch (Cab t)) (s : Finset ℝ) : Prop where
  zone : C.Zone s
  active : ∃ A, s ⊆ A ∧ tasks C.R A t G

variable {C : Context} {t} {G : EdgeKit C.R.W.arch (Cab t)} {s z : Finset ℝ}

lemma Zone.RS_comm (hs : C.Zone s) (hz : C.Zone z) (h : Disjoint s z)
    {x y} (hx : x ∈ C.RS s) (hy : y ∈ C.RS z) : Commute x y :=
  C.R.realSupport_comm (physical_disjoint (hs.spread_disjoint hz h)) hx hy

lemma Zone.covers (hs : C.Zone s) (h : tasks C.R s t G) : C.Covers G s :=
  ⟨hs,s,le_rfl,h⟩

lemma Covers.mono (hz : C.Covers G z) (h : s ⊆ z) : C.Covers G s := by
  obtain ⟨A,i,m⟩ := hz.active
  exact ⟨hz.zone.mono h,A,h.trans i,m⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
