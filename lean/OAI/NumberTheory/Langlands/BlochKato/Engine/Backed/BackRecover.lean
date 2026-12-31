module

public import OAI.NumberTheory.Langlands.BlochKato.BackWorks
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaUR
public import OAI.NumberTheory.Langlands.BlochKato.Log
import OAI.NumberTheory.Langlands.BlochKato.Tone.Good.ToneReplica
import OAI.NumberTheory.Langlands.BlochKato.Below
import OAI.NumberTheory.Langlands.BlochKato.LogWorks

/-! # Recovery of objectives through engine iteration -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine.Backed


open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}
  {E : Engine B} {d : PosReal}
  
open Filter _root_.MeasureTheory Topology TimeGroup

variable {P : Plan (E.remote.repl d) A} (L : P.Log)

private noncomputable abbrev baseTest (i : Bool) : Test E.X := (L.below 0 0).test E i

private noncomputable def below (i n) (v : E.remote.Refs (rep n A)) : (baseTest L i).Refs (rep n A) :=
  (L.below n v).refs E i

private noncomputable def above (i) : ((baseTest L i).repl d).Refs A
  | .inl p => P.rig i p
  | .inr (.inl j) => (L.rel.t j).state _
  | .inr (.inr ⟨k,j⟩) => ((L.axis i k).t j).state _

private lemma above_value (i) :
    ((baseTest L i).repl d).value (above L i) =
      (L.test (E.repl d) i).value (L.refs (E.repl d) i) := by
  funext x
  unfold Test.value
  refine Finset.sum_congr rfl ?_
  rintro (p | j | ⟨k,j⟩) _ <;> rfl

variable [ReplicaAPI]

private lemma realizes (hl : L.Good) {v} (hv : E.remote.RepRefs v P.rig) (i) :
    (baseTest L i).RepRefs (fun n => below L i n (v n)) (above L i) := by
  rintro (p | j | ⟨k,j⟩)
  · exact hv i p
  · exact (hl.rel.1.tone j).repTo ..
  · exact ((hl.axis i k).1.tone j).repTo ..


variable [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI]

lemma recovers (h : E.Backed d) (hp : P.Valid) {v} (hv : E.remote.RepRefs v P.rig) :
    (repUR d E.X A).RecoversPair ((E.repl d).obj P)
      (fun n => E.obj (P.below n (v n))) 0 0 := by
  obtain ⟨L,hl⟩ := hp.exists_log
  have a : (E.repl d).obj P =
      (E.free.repl d).aug _ _ (above L false) (above L true) := by
    unfold obj
    rw [funext (h.works.extra L hl false), funext (h.works.extra L hl true),
      ← above_value L false, ← above_value L true]
    rfl
  have b n : E.obj (P.below n (v n)) =
      E.free.aug _ _ (below L false n (v n)) (below L true n (v n)) := by
    unfold obj
    rw [funext (h.extra _ (hl.below n (v n)) false), funext (h.extra _ (hl.below n (v n)) true)]
    rfl
  rw [a, funext b]
  have := h.cone
  exact ReplicaGradesAPI.recovers_augPair h.free
    (h.log_test _ (hl.below 0 0) false) (h.log_test _ (hl.below 0 0) true)
    (h.log_admits _ (hl.below 0 0) false) (h.log_admits _ (hl.below 0 0) true)
    (realizes L hl hv false) (realizes L hl hv true)

end OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
