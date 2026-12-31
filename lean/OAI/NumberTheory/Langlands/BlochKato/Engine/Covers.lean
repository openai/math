module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaUR
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic

/-! # Realization covering free values -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {Mesh} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

variable {d : PosReal} {x : State (replica d E.X) A} {y : RepSeq E.X A}



lemma CoreLaw.free_zero (h : E.CoreLaw) (A) : 0 ∈ (E.free A).dom :=
  ⟨h.free.h.zero_mem _, h.free.v.zero_mem _⟩

variable [ReplicaAPI]

lemma Covers.lifts (hy : E.Covers x y) (hx : x ∈ ((E.repl d).free A).dom) :
    (repUR d E.X A).LiftsPair ((E.repl d).free A) (fun n => E.free (_root_.OAI.NumberTheory.Langlands.BlochKato.rep n A)) 0 0 y x := by
  refine ⟨⟨repUR_realizes.mpr hy.rep,hx.1,hy.mem.mono fun _ hi => hi.1,?_⟩,
    ⟨repUR_realizes.mpr hy.rep,hx.2,hy.mem.mono fun _ hi => hi.2,?_⟩⟩ <;>
    simp only [UltraRealization.value, repUR_scale, Pi.zero_apply, sub_zero]
  · exact hy.h
  · exact hy.v

lemma Covers.of_lifts (hy :
    (repUR d E.X A).LiftsPair ((E.repl d).free A) (fun n => E.free (_root_.OAI.NumberTheory.Langlands.BlochKato.rep n A)) 0 0 y x) :
    E.Covers x y where
  rep := repUR_realizes.mp hy.h.realizes
  mem := hy.h.mem.and hy.v.mem
  h := by simpa [UltraRealization.value] using! hy.h.tendsto
  v := by simpa [UltraRealization.value] using! hy.v.tendsto


namespace CoreLaw

variable [ReplicaGradesAPI] (h : E.CoreLaw)
include h

lemma covers_zero (A d) :
    E.Covers (0 : State (replica d E.X) A) (fun _ => 0) := by
  have := h.cone
  have f := ReplicaGradesAPI.repl_law (d := d) h.free
  refine ⟨repTo_zero .., .of_forall fun _ => h.free_zero _, ?_, ?_⟩
  · have a A : (E.free A).h 0 = 0 := h.free.h.zero _
    rw [show (E.free.repl d A).h 0 = 0 from f.h.zero _]; simp only [a,mul_zero]
    exact tendsto_const_nhds
  · have a A : (E.free A).v 0 = 0 := h.free.v.zero _
    rw [show (E.free.repl d A).v 0 = 0 from f.v.zero _]; simp only [a,mul_zero]
    exact tendsto_const_nhds

variable [ReplicaFamilyAPI]

lemma recovers_free (A d) :
    (repUR d E.X A).RecoversPair ((E.repl d).free A) (fun n => E.free (rep n A)) 0 0 := by
  have := h.cone
  refine ⟨((ReplicaFamilyAPI.repl h.free.h).recovers A).ur,
    ((ReplicaFamilyAPI.repl h.free.v).recovers A).ur, ?_⟩
  intro a b _ _
  simp only [Pi.zero_apply, mul_zero, add_zero]
  exact ((ReplicaGradesAPI.mix h.free a b).recovers A).ur

lemma exists_cover (hx : x ∈ ((E.repl d).free A).dom) :
    ∃ y, E.Covers x y := by
  have := h.cone
  obtain ⟨y,hy⟩ := (h.recovers_free A d).exists_lift hx
  exact ⟨_, Covers.of_lifts hy⟩

end CoreLaw
end OAI.NumberTheory.Langlands.BlochKato.Engine
