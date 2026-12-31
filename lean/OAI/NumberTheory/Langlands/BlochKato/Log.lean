module

public import OAI.NumberTheory.Langlands.BlochKato.Script.Chart
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore

/-!
# Plan logs

A plan with explicit presentations by pure slot charts. We export one
augmented test list per side of the objective pair. The index set remembers
each term, enabling prefix visibility tests and reservoir variation estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Plan
open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {X : Geo finiteKit} {R : Remote B X} {A : Lab finiteKit} {P : Plan R A}

/-- Presentations for all the scripts in a plan. -/
structure Log (P : Plan R A) where
  rel : Script.Chart B A
  axis : ∀ i, P.L i → Script.Chart B A

namespace Log

variable (L : P.Log)

/-- Chart in a lottery cell. -/
@[instance_reducible]
def cell (k : P.both) : Script.Chart B A :=
  (L.rel.plus (L.axis false k.1)).plus (L.axis true k.2)

/-- Correct presentations consisting of relative-only and axis-only slots. -/
structure Good : Prop where
  rel : L.rel.Presents P.rel
  axis (i k) : (L.axis i k).Presents (P.axis i k)
  relative : L.rel.Relative
  axial (i k) : (L.axis i k).Axial i

namespace Good

variable {L}

lemma valid (h : L.Good) : P.Valid where
  rel := h.rel.valid
  axis i k := (h.axis i k).valid
  relOnly := by rw [← h.rel.2]; exact h.relative.script
  axisOnly i k := by rw [← (h.axis i k).2]; exact (h.axial i k).script

lemma sep (h : L.Good) (i k) : L.rel.Apart (L.axis i k) :=
  ((h.axial i k).apart_rel h.relative (h.axis i k).1 h.rel.1).symm

lemma cell (h : L.Good) (k : P.both) : (L.cell k).Presents (P.cell k).s := by
  have left := h.rel.plus (h.axis false k.1) (h.sep _ _)
  refine left.plus (h.axis true k.2)
    ((h.axial true k.2).apart (h.axis true k.2).1 left.1 ?_).symm
  rw [Script.Chart.plus_total, map_add, ← h.relative.total, ← (h.axial false k.1).total]
  simp

end Good
end Log

lemma Valid.exists_log (h : P.Valid) : ∃ L : P.Log, L.Good := by
  obtain ⟨r, hr, hrel⟩ := h.rel.exists_relative h.relOnly
  choose a ha hax using fun i k => (h.axis i k).exists_axial (h.axisOnly i k)
  exact ⟨⟨r, a⟩, hr, ha, hrel, hax⟩

lemma Valid.cell (h : P.Valid) (k) : (P.cell k).Valid := by
  obtain ⟨_, hl⟩ := h.exists_log; exact (hl.cell k).valid

end OAI.NumberTheory.Langlands.BlochKato.Plan

namespace OAI.NumberTheory.Langlands.BlochKato.Test
open Lab EN

variable {K : LabelKit} {X : Geo K} {A : Lab K} (L : Lottery) (T : L → Test X)

/-- One list with weights from a lottery. -/
@[instance_reducible] def extract : Test X where
  ι := Σ k, (T k).ι
  H a := (T a.1).H a.2
  J a := (T a.1).J a.2
  w a := L.w a.1 * (T a.1).w a.2

def extracts (z : ∀ k, (T k).Refs A) : (extract L T).Refs A :=
  fun a => z a.1 a.2

lemma extract_value (z : ∀ k, (T k).Refs A) (x) :
    (extract L T).value (extracts L T z) x = L.avg (fun k => (T k).value (z k) x) := by
  simp [extract, value, extracts, Fintype.sum_sigma, Lottery.avg, Finset.mul_sum, mul_assoc]

lemma extract_law (h : ∀ k, (T k).Law) : (extract L T).Law :=
  ⟨fun a => (h a.1).law _, fun a => mul_nonneg (L.nonneg _) ((h a.1).nonneg _)⟩

lemma extract_adds (h : ∀ k, (T k).Adds) : (extract L T).Adds :=
  fun a => h a.1 _

end OAI.NumberTheory.Langlands.BlochKato.Test

namespace OAI.NumberTheory.Langlands.BlochKato.Plan.Log
open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  (E : Engine B) {A : Lab finiteKit} {P : Plan E.remote A} (L : P.Log)

/-- Ordinary thermal tests for an engine, on one side of the objective pair.
Index set: relative slots ⊕ axis slots tagged by lottery key. -/
@[instance_reducible]
def near (i : Bool) : Test E.X :=
  (E.test i L.rel.d).append
    (Test.extract (P.L i) (fun k => E.test i (L.axis i k).d))

/-- Total tests on an objective, including the remote sites. -/
@[instance_reducible]
def test (i : Bool) : Test E.X :=
  (E.remote.test i).append (L.near E i)

def heat (i : Bool) : (L.near E i).Refs A :=
  Test.concat _ _ (E.refs i _ L.rel.t)
    (Test.extracts _ _ fun k => E.refs i _ (L.axis i k).t)

/-- All references in the objective. -/
def refs (i : Bool) : (L.test E i).Refs A :=
  Test.concat _ _ (P.rig i) (L.heat E i)

end OAI.NumberTheory.Langlands.BlochKato.Plan.Log
