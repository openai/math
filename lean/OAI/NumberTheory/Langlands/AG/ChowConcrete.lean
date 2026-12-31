module

public import OAI.NumberTheory.Langlands.AG.Homogeneous
public import OAI.NumberTheory.Langlands.AG.BivHomotopy
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.ChargeRRAPI.ChargeRR
public import OAI.NumberTheory.Langlands.AG.ChargeIsoAPI.ChargeIso
public import OAI.NumberTheory.Langlands.AG.ChargeScale
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.GComparison
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.LineCut
public import OAI.NumberTheory.Langlands.AG.LineCycle
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.PrePB
public import OAI.NumberTheory.Langlands.AG.ProjLine
public import OAI.NumberTheory.Langlands.AG.QPCycle
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.QPPush
public import OAI.NumberTheory.Langlands.AG.RR
public import OAI.NumberTheory.Langlands.AG.Relations
public import OAI.NumberTheory.Langlands.AG.SmoothModel
public import OAI.NumberTheory.Langlands.AG.StampChargeAPI.StampCharge
public import OAI.NumberTheory.Langlands.AG.Test
public import OAI.NumberTheory.Langlands.AG.WP.Chow
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.BuildModel

/-!
# Concrete choice of Chow data

Chooses Chow data over any field, satisfying full specs (see `Full`)
if there exists any system doing so; otherwise default, no claims.
Over perfect fields of positive characteristic the specifications will be
proved satisfiable (see `Concrete.Closure`).

Activate the data with `open scoped OAI.NumberTheory.Langlands.AG.Concrete`. Suitable for closures
and signatures involving the concrete instance choice. For proof files,
continue using abstract class assumptions and small API imports.

This file doesn't carry proofs of any of the specifications, minimizing
the dependency cone of the choice of data.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowBuild

variable (k : Type) [Field k]

class Full [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k] : Prop where
  [cycleAPI : CycleAPI k]
  [carrierAPI : CarrierAPI k]
  [chowTestAPI : ChowTestAPI k]
  [qpPushAPI : QPPushAPI k]
  [gComparison : GComparison k]
  [rrPushAPI : RRPushAPI k]
  [chowPointAPI : ChowPointAPI k]
  [homogeneousSeeds : HomogeneousSeeds (Space k)]
  [gradeLaw : GradeLaw (Space k)]
  [chargeAPI : ChargeAPI k]
  [chargeRRAPI : ChargeRRAPI k]
  [chargeIsoAPI : ChargeIsoAPI k]
  [chargeScale : ChargeScale k]
  [opDetectAPI : OpDetectAPI k]
  [flatAPI : FlatAPI k]
  [qpFlatAPI : QPFlatAPI k]
  [rrFlatAPI : RRFlatAPI k]
  [qpCycleAPI : QPCycleAPI k]
  [flatCyclesAPI : FlatCyclesAPI k]
  [smoothModelAPI : SmoothModelAPI k]
  [affineEtaleAPI : AffineEtaleAPI k]
  [prePB : PrePB k]
  [eulerAPI : EulerAPI k]
  [chernAPI : ChernAPI k]
  [projChowAPI : ProjChowAPI k]
  [affineHomotopyAPI : AffineHomotopyAPI k]
  [eulerOnAPI : EulerOnAPI k]
  [projLineAPI : ProjLineAPI k]
  [lineCutAPI : LineCutAPI k]
  [lineCycleAPI : LineCycleAPI k]
  [cycleRelAPI : CycleRelAPI k]
  [stampChargeAPI : StampChargeAPI k]
  [wpFlatAPI : WP.API → WP.WPFlatAPI k]


structure Kit where
  [bm : ChowBM k]
  [biv : Biv (Space k)]
  [ori : Orientation k]
  [ch : ChowCharge k]

def Valid (w : Kit k) : Prop :=
  letI := w.bm; letI := w.biv; letI := w.ori; letI := w.ch
  Full k

def Possible : Prop := ∃ w, Valid k w

instance : Nonempty (Kit k) := by
  let : ChowBM k := {
    good := fun _ => False
    bproper := fun _ => True
    CH := fun _ => ULift.{1} ℚ
    push := fun _ => 0
    grade := fun _ _ => ⊤
    germ := fun _ => 0
  }
  have no (X : Space k) [h : Good X] : False := h.out
  let : Biv (Space k) := {
    laws := {
      rep_good := fun {X} => (no X).elim
      proper_rep := by intro _ _ _ _ T _ _; exact (no T).elim
      proper_iso := by intros; trivial
      proper_comp := by intros; trivial
      proper_base := by intros; trivial
      push_id := by intro X _; exact (no X).elim
      push_comp := by intro X _ _ _; exact (no X).elim
      push_grade := by intro X _ _; exact (no X).elim
    }
    seed := fun _ => False
  }
  let : Orientation k := {
    isFlat := fun _ _ => False
    isSmooth := fun _ _ => False
    flat := fun _ => 0
    chern := fun _ _ => 0
  }
  let : ChowCharge k := ⟨fun _ _ => 0⟩
  exact ⟨{}⟩

opaque rootKit : {w : Kit k // Possible k → Valid k w} :=
  ⟨Classical.epsilon (Valid k), fun h => Classical.epsilon_spec h⟩

end ChowBuild

namespace Concrete

variable (k : Type) [Field k]

scoped instance (priority := 100) : ChowBM k := (ChowBuild.rootKit k).1.bm
scoped instance (priority := 100) : Biv (Space k) := (ChowBuild.rootKit k).1.biv
scoped instance (priority := 100) : Orientation k := (ChowBuild.rootKit k).1.ori
scoped instance (priority := 100) : ChowCharge k := (ChowBuild.rootKit k).1.ch

theorem fullIf (h : ChowBuild.Possible k) : ChowBuild.Full k :=
  (ChowBuild.rootKit k).property h

end Concrete
end OAI.NumberTheory.Langlands.AG
