module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Covers
public import OAI.NumberTheory.Langlands.UltraRealization.HSTransfer
import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackRecover
import OAI.NumberTheory.Langlands.BlochKato.AssaySplit
import OAI.NumberTheory.Langlands.BlochKato.Below

/-! # Play through any covering lift -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine.Backed

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

variable {d : PosReal} {x : State (replica d E.X) A} {y : RepSeq E.X A}



variable [ReplicaAPI] [ReplicaInteractionAPI]
  {P : Plan (E.repl d).remote A} (h : E.Backed d) (hp : P.Valid)
  {v} (hv : E.remote.RepRefs v P.rig)
include h hp hv

lemma limit_extra (hy : RepTo y x) (i) :
    Tendsto (fun n => repScale d n ^ 2 * E.extra (P.below n (v n)) i (y n))
      UFrame.omega.f (𝓝 ((E.repl d).extra P i x)) := by
  have := h.cone
  simp only [extra, ordinary, mul_add, ← Lottery.avg_mul_left]
  refine Tendsto.add ?_ ((h.limit_value hy hp.rel i).add
    ((P.L i).tendsto_avg fun k => h.limit_value hy (hp.axis i k) i))
  simp only [Remote.value, Test.value, Finset.mul_sum]
  refine tendsto_finsetSum _ fun q _ => ?_
  have a := ReplicaInteractionAPI.repl_tendsto (h.remote i q) hy (hv i q)
  exact (a.const_mul (logPrime q.val)).congr fun n => mul_left_comm ..

variable [ReplicaFamilyAPI] [ReplicaGradesAPI]

lemma lifts (hx : x ∈ ((E.repl d).free A).dom) (hy : E.Covers x y) :
    (repUR d E.X A).LiftsPair ((E.repl d).obj P)
      (fun n => E.obj (P.below n (v n))) 0 0 y x := by
  have a (i) : Tendsto (fun n => repScale d n ^ 2 *
      (E.obj (P.below n (v n))).side i (y n)) UFrame.omega.f
      (𝓝 (((E.repl d).obj P).side i x)) := by
    rw [h.works.side_val hp]
    simp only [h.side_val (hp.below _ _), mul_add]
    refine Tendsto.add ?_ (h.limit_extra hp hv hy.rep i)
    cases i
    · exact hy.h
    · exact hy.v
  have k := hy.lifts hx
  refine ⟨⟨k.h.realizes,hx.1,k.h.mem,?_⟩,⟨k.v.realizes,hx.2,k.v.mem,?_⟩⟩ <;>
    simp only [UltraRealization.value, repUR_scale, Pi.zero_apply, sub_zero]
  · exact a false
  · exact a true


open HS

variable [TraceAPI]

lemma play {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {W : ∀ n, State E.X (rep n A) → H} {b : ℕ → ℝ} {c : ℝ}
    (ht : ∀ n, Trace (E.obj (P.below n (v n))) (W n) (b n))
    (hz : ∀ n, W n 0 = 0)
    (hb : Tendsto (fun n => repScale d n ^ 2 * b n) UFrame.omega.f (𝓝 c)) :
    ∃ w, w 0 = 0 ∧ Trace ((E.repl d).obj P) w c ∧ ∀ x ∈ ((E.repl d).free A).dom, ∀ y, E.Covers x y →
      Flashes UFrame.omega.f (fun n => repScale d n ^ 2 • W n (y n)) (w x) := by
  have := h.cone
  obtain ⟨w,hw0,tw,hw⟩ := (h.recovers hp hv).trace_zero (.of_forall ht) hb
    (h.lifts hp hv (h.works.free_zero A) (h.covers_zero A d)) (.of_forall hz)
  exact ⟨_,hw0,tw,fun _ hx _ hy => hw (h.lifts hp hv hx hy)⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
