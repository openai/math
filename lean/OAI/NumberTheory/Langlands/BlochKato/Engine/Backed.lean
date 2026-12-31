module

public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica
public import OAI.NumberTheory.Langlands.BlochKato.Swap
import OAI.NumberTheory.Langlands.BlochKato.Eye.Law.Measurable
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-!
# Engine replication hypotheses
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}

open TimeGroup

/-- Inputs for ordinary iteration of the engine. -/
structure Backed (E : Engine B) (d : PosReal) : Prop extends E.CoreLaw where
  swap : Swap E.X
  swapRemote (i p) : Swap (E.remote.H i p)
  swapSite (i e) : Swap (E.H i e)
  pays : E.Pays d
  repRel : E.rel.RepLaw (kappa G) d
  repAxis (i p) : (E.axis i p).RepLaw (phaseMeasure G p) d
  repRay {p} (hp : p ∈ B.good) {s} (hs : 0 < s) : (E.ray p s).RepLaw (legMeasure G p) d

namespace Backed

variable {E : Engine B} {d : PosReal} [ReplicaAPI] (h : E.Backed d)
include h

lemma cone_repl : IsCone (E.repl d).X := by
  have := h.cone
  change IsCone (replica d E.X)
  infer_instance

lemma rel_repl : (E.repl d).rel.Basic (kappa G) :=
  letI : IsCone (replica d E.X) := h.cone_repl
  h.repRel.law.basic

lemma axis_repl (i p) : ((E.repl d).axis i p).Basic (phaseMeasure G p) :=
  letI : IsCone (replica d E.X) := h.cone_repl
  (h.repAxis i p).law.basic

lemma ray_repl {p} (hp : p ∈ B.good) {s} (hs : 0 < s) :
    ((E.repl d).ray p s).Basic (legMeasure G p) :=
  letI : IsCone (replica d E.X) := h.cone_repl
  (h.repRay hp hs).law.basic

end Backed
end OAI.NumberTheory.Langlands.BlochKato.Engine
