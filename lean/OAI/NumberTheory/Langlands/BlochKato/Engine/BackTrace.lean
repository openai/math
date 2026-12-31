module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackPlay
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Source
import OAI.NumberTheory.Langlands.BlochKato.BackWorks
import OAI.NumberTheory.Langlands.BlochKato.Below
import OAI.NumberTheory.Langlands.BlochKato.Script.Chart

/-! # Spectral field and trace through iteration -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}

variable {d : PosReal} {x : State (replica d E.X) A} {y : RepSeq E.X A}

open HS _root_.MeasureTheory
open scoped RealInnerProductSpace


private lemma valid {m : Act E.remote A} (hm : m.Valid) : m.plan.Valid where
  rel := hm.relOnly
  axis i _ := hm.axisOnly i
  relOnly := by funext a b; simp [Script.relOnly]
  axisOnly i _ := by funext a b; simp [Script.axisOnly]

lemma Source.rel_plays (g : E.Source) (s : Script B.D A) (x : State (replica d E.X) A) :
    E.Plays s.relOnly x = E.Plays s x := by
  funext w
  simp only [Plays, ← Script.relOnly_copies, g.relOnly]

lemma Source.rel_w (g : E.Source) (d) (s : Script B.D A) :
    (E.repl d).w s.relOnly = (E.repl d).w s :=
  funext fun x => congrArg Classical.epsilon (g.rel_plays s x)

lemma realizer_refs [ReplicaAPI] (P : Plan (E.repl d).remote A) :
    E.remote.RepRefs (E.remote.refRealizer P.rig) P.rig :=
  fun _ _ => repTo_realizer _


namespace Backed

variable [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [TraceAPI]
  (h : E.Backed d) (g : E.Source)
include h g


private lemma spec (P : Plan (E.repl d).remote A) (hp : P.Valid) :
    (E.repl d).w P.rel 0 = 0 ∧
    Trace ((E.repl d).obj P) ((E.repl d).w P.rel) ((E.repl d).cost P) ∧
    ∀ x ∈ ((E.repl d).free A).dom, E.Plays P.rel x ((E.repl d).w P.rel x) := by
  have := h.cone_repl
  have hv := realizer_refs P
  obtain ⟨w,z,tw,hw⟩ := h.play hp hv
    (fun _ => g.trace _ (hp.below _ _))
    (fun _ => g.zero (hp.below _ _).rel) (Pays.tendsto_cost h.pays hp hv)
  have a (x) (hx : x ∈ ((E.repl d).free A).dom) : E.Plays P.rel x (w x) := by
    intro y hy u
    simpa only [real_inner_smul_left] using! hw x hx y hy u
  have b (x) (hx : x ∈ ((E.repl d).free A).dom) :
      E.Plays P.rel x ((E.repl d).w P.rel x) := Classical.epsilon_spec ⟨_,a x hx⟩
  have e (x) (hx : x ∈ ((E.repl d).free A).dom) :
      (E.repl d).w P.rel x = w x := by
    obtain ⟨y,hy⟩ := h.exists_cover hx
    exact ext_inner_right ℝ fun u => tendsto_nhds_unique (b x hx y hy u) (a x hx y hy u)

  refine ⟨(e _ (h.works.free_zero _)).trans z, TraceAPI.post LinearMap.id tw (fun _ => le_rfl) ?_, b⟩
  intro u hu v hv
  rw [e u hu, e v hv]; rfl

lemma trace (P : Plan (E.repl d).remote A) (hp : P.Valid) :
    Trace ((E.repl d).obj P) ((E.repl d).w P.rel) ((E.repl d).cost P) :=
  (spec h g _ hp).2.1

lemma w_zero (hs : s.Valid) : (E.repl d).w s 0 = 0 := by
  rw [← g.rel_w]
  exact (spec h g (Act.plan ⟨s,0⟩) (valid hs)).1

lemma plays (hs : s.Valid) (hx : x ∈ ((E.repl d).free A).dom) :
    E.Plays s x ((E.repl d).w s x) := by
  rw [← g.rel_w, ← g.rel_plays]
  exact (spec h g (Act.plan ⟨s,0⟩) (valid hs)).2.2 _ hx

lemma plays_zero (hx : x ∈ ((E.repl d).free A).dom) (hy : E.Covers x y) (u) :
    Tendsto (fun n => repScale d n ^ 2 * ⟪E.w 0 (y n), u⟫)
      UFrame.omega.f (𝓝 ⟪(E.repl d).w 0 x, u⟫) := by
  simpa only [Script.copies_zero] using h.plays g Script.Valid.zero hx y hy u

end Backed
end OAI.NumberTheory.Langlands.BlochKato.Engine
