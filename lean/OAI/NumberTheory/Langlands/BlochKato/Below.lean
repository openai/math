module

public import OAI.NumberTheory.Langlands.BlochKato.Log
public import OAI.NumberTheory.Langlands.BlochKato.EngineReplica

/-!
# Basic properties of stage plans
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A : Lab finiteKit} {d : PosReal}
  {R : Remote B X}

lemma Script.Chart.copies_plus (C D : Script.Chart B A) (n) :
    (C.plus D).copies n = (C.copies n).plus (D.copies n) := by
  unfold copies plus
  congr 1
  funext j; cases j <;> rfl

namespace Plan

variable {P : Plan (R.repl d) A}

@[instance_reducible] def Log.below (L : P.Log) (n v) : (P.below n v).Log where
  rel := L.rel.copies n
  axis i k := (L.axis i k).copies n

lemma Log.cell_below (L : P.Log) (n v) (k : P.both) :
    (L.below n v).cell k = (L.cell k).copies n := by
  simp only [cell, Script.Chart.copies_plus]; rfl

lemma Log.Good.below {L : P.Log} (h : L.Good) (n v) : (L.below n v).Good where
  rel := h.rel.copies n
  axis i k := (h.axis i k).copies n
  relative := h.relative
  axial := h.axial

lemma Valid.cell_below (h : P.Valid) (n v) (k : P.both) :
    (P.below n v).cell k = (P.cell k).below n v := by
  obtain ⟨L, hl⟩ := h.exists_log
  refine Act.ext ?_ rfl
  rw [← ((hl.below n v).cell k).2, L.cell_below]
  exact ((hl.cell k).copies n).2

end Plan

lemma Lottery.tendsto_avg (L : Lottery) {ι : Type*} {l : Filter ι}
    {f : ι → L → ℝ} {g : L → ℝ} (h : ∀ k, Tendsto (fun i => f i k) l (𝓝 (g k))) :
    Tendsto (fun i => L.avg (f i)) l (𝓝 (L.avg g)) :=
  tendsto_finsetSum _ fun _ _ => (h _).const_mul _

lemma Engine.Pays.tendsto_cost {E : Engine B} (h : E.Pays d)
    {P : Plan (E.repl d).remote A} (hp : P.Valid)
    {v} (hv : E.remote.RepRefs v P.rig) :
    Tendsto (fun n => repScale d n ^ 2 * E.cost (P.below n (v n)))
      UFrame.omega.f (𝓝 ((E.repl d).cost P)) := by
  simp only [cost, ← Lottery.avg_mul_left]
  change Tendsto (fun n => P.both.avg _) _ _
  apply Lottery.tendsto_avg
  intro k
  simp only [hp.cell_below]
  exact h _ (hp.cell k) hv

end OAI.NumberTheory.Langlands.BlochKato
