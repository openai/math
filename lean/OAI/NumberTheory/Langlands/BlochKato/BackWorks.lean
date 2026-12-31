module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackValue
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
import OAI.NumberTheory.Langlands.BlochKato.Tone.Good.ToneReplica
import OAI.NumberTheory.Langlands.BlochKato.LogWorks
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic

/-! # Ordinary test laws for iteration -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Test

open EN

variable {K : LabelKit} {X : Geo K}

private lemma same {ι : Type} [Fintype ι] {L R : ι → Geo K}
    {j : ∀ i, Interaction X (L i)} {k : ∀ i, Interaction X (R i)} {w : ι → ℝ}
    (h : ∀ i, (⟨L i,j i⟩ : Σ Z, Interaction X Z) = ⟨R i,k i⟩) :
    (⟨ι,L,j,w⟩ : Test X) = ⟨ι,R,k,w⟩ := by
  obtain rfl : L = R := funext fun i => congrArg Sigma.fst (h i)
  obtain rfl : j = k := funext fun i => by simpa using h i
  rfl

lemma repl_append (T U : Test X) (d : PosReal) :
    (T.append U).repl d = (T.repl d).append (U.repl d) := by
  apply same
  rintro (i|i) <;> rfl

end OAI.NumberTheory.Langlands.BlochKato.Test

namespace OAI.NumberTheory.Langlands.BlochKato.Engine.Backed

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}
  {E : Engine B} {d : PosReal}
  
open Filter _root_.MeasureTheory Topology TimeGroup

variable (h : E.Backed d)
include h

section
variable [ReplicaAPI]

lemma pay_zero_repl (A) : (E.repl d).pay (0 : Act (E.repl d).remote A) = 0 := by
  have e : (0 : Act (E.repl d).remote A).Valid := Script.Valid.zero
  have v := h.pays _ e (v := fun _ => 0) (fun _ _ => repTo_zero ..)
  refine tendsto_nhds_unique v (tendsto_const_nhds.congr fun n => ?_)
  change 0 = _ * E.pay ⟨Script.copies n 0, 0⟩
  rw [Script.copies_zero]
  exact (by rw [h.zero, mul_zero] : 0 = repScale d n ^ 2 * E.pay (0 : Act _ (rep n A)))

variable [ReplicaInteractionAPI]

lemma single_repl (i : Bool) {a} (ha : B.Slot a)
    {t : Tone A} (ht : t.Good) (x) :
    (E.repl d).value i (Script.single a t) x =
      B.D.deg a i * (E.repl d).J i a x (t.state _) := by
  have := h.cone
  have j := ReplicaInteractionAPI.repl_tendsto (h.site i ha)
    (repTo_realizer (d := d) x) (ht.repTo d _)
  refine tendsto_nhds_unique (h.limit_value (repTo_realizer x)
    (Script.Valid.single ha ht) i) ((j.const_mul _).congr fun n => ?_)
  have e : (Script.single a t).copies n = Script.single a (t.copies n) := by
    have l := ((Script.Chart.one_presents ha ht).copies n).2
    exact l.symm.trans (Script.Chart.one_script ..)
  rw [e, h.single _ ha (ht.copies _), mul_left_comm]

end

variable [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI]

lemma testing (i) {T : Test E.X} (ht : T.Law) (ha : (E.free.side i).Admits T) :
    ((E.free.repl d).side i).Works (T.repl d) := by
  have := h.cone
  have rep : (E.free.side i).Replicates ((E.free.repl d).side i) := by
    cases i
    · exact ReplicaFamilyAPI.repl h.free.h
    · exact ReplicaFamilyAPI.repl h.free.v
  have ad := ReplicaFamilyAPI.admits rep ht ha
  refine ⟨rep.law, ?_, ⟨fun j => ReplicaInteractionAPI.repl_law (ht.law j), ht.nonneg⟩,
    fun j => ReplicaInteractionAPI.repl_adds (ht.law j), ad,
    ReplicaFamilyAPI.projects h.swap rep ht ad⟩
  have adds := ReplicaGradesAPI.repl_adds (d := d) h.swap h.free
  cases i
  · exact adds.1
  · exact adds.2

lemma slots (i) {ι : Type} [Fintype ι] {g : ι → B.D} (hg : B.Slots g) :
    ((E.repl d).free.side i).Works
      (((E.repl d).remote.test i).append ((E.repl d).test i g)) := by
  have j := h.testing i ((h.remote_test i).append (h.test i hg)) (h.admits i hg)
  rw [Test.repl_append] at j
  exact j

lemma works [ReplicaAPI] : (E.repl d).Works :=
  letI := h.cone
  {
    cone := h.cone_repl
    free := ReplicaGradesAPI.repl_law h.free
    zero := h.pay_zero_repl
    remote i p := ReplicaInteractionAPI.repl_law (h.remote i p)
    site i _ ha := ReplicaInteractionAPI.repl_law (h.site i ha)
    admits i _ _ _ hg := (h.slots i hg).admits
    rel := h.rel_repl
    axis := h.axis_repl
    ray := h.ray_repl
    single i _ ha _ _ ht := h.single_repl i ha ht
    works i _ _ _ hg := h.slots i hg
  }

end OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
