module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.Kit.CastAPI
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaUR
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI

/-!
# Mechanical workshop outputs

Stage and replica theorems on ordinary tests, ledger and recovery.
Downstream: energy and *exceptional* prism.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

open _root_.Filter TimeGroup _root_.Topology

namespace Engine

/-- Replica facts carried from a prepared stage. -/
structure Iterated (E : Engine B) (d : PosReal) : Prop where
  rel : E.rel.RepLaw (kappa G) d
  axis (i p) : (E.axis i p).RepLaw (phaseMeasure G p) d
  ray {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : (E.ray p s).RepLaw (legMeasure G p) d
  works : (E.repl d).Works
  split : (E.repl d).SplitOK
  pays : E.Pays d
  cost {A} {P : Plan (E.remote.repl d) A} (h : P.Valid) {v} (hv : E.remote.RepRefs v P.rig) :
    Tendsto (fun n => repScale d n ^ 2 * E.cost (P.below n (v n)))
      UFrame.omega.f (𝓝 ((E.repl d).cost P))
  recovers [ReplicaAPI] {A} {P : Plan (E.remote.repl d) A} (h : P.Valid)
      {v} (hv : E.remote.RepRefs v P.rig) :
    (repUR d E.X A).RecoversPair ((E.repl d).obj P) (fun n => E.obj (P.below n (v n))) 0 0

end Engine

namespace Kit

structure Mechanical (K : Kit F) : Prop extends K.Invoice where
  castable : K.Castable
  swap : Swap K.X
  core : K.engine.CoreLaw
  eyes : K.Eyes
  isometry {A : Lab finiteKit} (w : Place A) : Isometry (K.draw w)
  iterated (d) : K.engine.Iterated d
  cost {A : Lab finiteKit} {w : Place A} {J : K.Job A} (h : J.Valid w)
      {P : Plan K.remote A} {L : P.Log} (hl : L.Good) :
    Tendsto (fun n => ((J n).slate L).chi) atTop (𝓝 (K.engine.cost P))
  recovers {A : Lab finiteKit} {w : Place A} {J : K.Job A} (h : J.Valid w)
      {P : Plan K.remote A} {L : P.Log} (hl : L.Good) :
    (K.run w (isometry w)).RecoversPair (K.engine.obj P) (fun n => ((J n).slate L).pair) 0 0

class MechanicalAPI : Prop where
  mechanical {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} (h : K.Valid) : K.Mechanical

lemma Valid.mechanical [SecondCountableTopology G] [T2Space G] [MechanicalAPI]
    {K : Kit F} (h : K.Valid) : K.Mechanical :=
  MechanicalAPI.mechanical h

end Kit
end OAI.NumberTheory.Langlands.BlochKato
