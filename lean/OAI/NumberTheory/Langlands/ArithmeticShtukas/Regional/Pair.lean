module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Fleet.Guild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Road
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot.Swing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.RArrival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Berth

/-!
# Two appointments on a single pass

Geographically the near and far missions in Dawnfold are both supported
on alleys. We derive this and the required fitting of mission logs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

section Arrival
variable {c : County g K I} {Pr : Price g K} {p : Pass g K I}
variable {s : Sign} {fc : Col → g.clock.Color}
variable (h : p.Hot Pr U c x s fc)
variable {l : g.setup.Scope p.v.d.p} (theta : l.theta = g.frob p.v.d.F)
include h theta

theorem Pass.Hot.arrival :
    ∃ port : c.Port, Tendsto port.offset U.f (𝓝 p.d) ∧
    port.Arrives p.v.d (.id U) x (p.v.hover x l).base :=
  h.berth.arrives theta rfl _

theorem Pass.Hot.fitting :
    Terrain.Fitting U x.shape (p.v.hover x l).base := by
  obtain ⟨_,_,a⟩ := h.arrival theta
  exact a.fitting theta

end Arrival

variable [GenericKit.{0}] {B : Backdrop} {X : WireSys B.N}

section Mission
variable {o : Outpost B} (l : g.setup.Scope o.p)
variable (v : LongVisit g K I) (x)
variable (e : X.Emb o.sys) (s : Dawnfold.Slip X o)

theorem near_works :
    ((v.hover x l).near e).Works U :=
  Eventually.of_forall fun _ => Mission.valid_stationary _ _

theorem near_alley :
    Alley v x Sigma.fst ((v.hover x l).near e).site :=
  (alley_near v x l).reindex _

theorem near_fitting
    (h : Terrain.Fitting U x.shape (v.hover x l).base) :
    Terrain.Fitting (((v.hover x l).near e).during U) x.shape
      ((v.hover x l).near e).site :=
  h.reindex (((v.hover x l).near e).down U)

theorem far_alley :
    Alley v x Sigma.fst (s.brig (v.hover x l)).far.site :=
  alley_far v x l

theorem far_fitting (h : v.Swing U x) (hp : o.p = v.d.p) :
    Terrain.Fitting ((s.brig (v.hover x l)).far.during U) x.shape
      (s.brig (v.hover x l)).far.site :=
  h.lifted_fitting l hp

end Mission

open Dawnfold Orchard FieldSetup

variable [VelocityKit.{0}]
variable {good : ∀ o : Outpost B, g.setup.Scope o.p → Prop} {t : Tuner}
variable {T : Tree g K B X} {W : WireSys B.N} {S : Fleet T W}
variable (h : S.Prepared good t)
variable {v : LongVisit g K I} (k : v.Swing U x)
include h k

/-- This logarithmic mission Works conclusion requires only the swings, prior to
government assays or any velocity conditions at this appointment. -/
theorem far_works :
    (S.voyage x v k.good).far.Works U := by
  obtain ⟨_,a⟩ := h.guild k
  exact Eventually.of_forall fun i => ((a k).floats i).valid

theorem seaworthy :
    (v.hover x (T.scope ⟨v.d,k.good⟩)).Seaworthy U x.shape := by
  obtain ⟨_,a⟩ := h.guild k
  exact (a k).toSeaworthy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
