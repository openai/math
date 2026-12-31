module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClosedSplit
public import OAI.NumberTheory.Langlands.LengthRanked

import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Limits of split idempotents
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Arith
open scoped Ac RankMetric
open Filter Topology

variable {R : Arith} {A B : R.B}

structure SplitLimit (f : ℕ → Mor A A) (g : Mor A A) : Prop where
  idem n : (f n).Idem
  isIdem : g.Idem
  range : Tendsto (fun n => (R.gen.map (f n)).range) atTop (𝓝 (R.gen.map g).range)
  ker : Tendsto (fun n => (R.gen.map (f n)).ker) atTop (𝓝 (R.gen.map g).ker)


private theorem intertwine {f : Mor A A} {g : Mor B B}
    (h : f.Idem) (k : g.Idem) (a : Mor A B) :
    f ≫ₐ a = a ≫ₐ g ↔
      (R.gen.map a).push (R.gen.map f).range ≤ (R.gen.map g).range ∧
      (R.gen.map a).push (R.gen.map f).ker ≤ (R.gen.map g).ker := by
  rw [← Mor.sends_iff_push, ← Mor.sends_iff_push,
    ← (gen_idem.mpr h).intertwiners (gen_idem.mpr k), ← R.gen.map_seq, ← R.gen.map_seq]
  exact ⟨congrArg _, fun h => R.faithful_gen h⟩

theorem SplitLimit.comm {f : ℕ → Mor A A} {f' : ℕ → Mor B B} {g g'}
    (h : SplitLimit f g) (k : SplitLimit f' g') {a : Mor A B}
    (comm : ∀ n, f n ≫ₐ a = a ≫ₐ f' n) :
    g ≫ₐ a = a ≫ₐ g' := by
  rw [intertwine h.isIdem k.isIdem]
  have c n := (intertwine (h.idem n) (k.idem n) a).mp (comm n)
  have t := (R.gen.map a).continuous_push
  exact ⟨le_of_tendsto_of_tendsto' ((t.tendsto _).comp h.range) k.range (fun n => (c n).1),
    le_of_tendsto_of_tendsto' ((t.tendsto _).comp h.ker) k.ker (fun n => (c n).2)⟩

theorem exists_splitLimit [Coherent R] (f : ℕ → Mor A A)
    (mono : ∀ i j, i ≤ j → f i ≫ₐ f j = f i ∧ f j ≫ₐ f i = f i) :
    ∃ g, SplitLimit f g := by
  let r n := R.gen.map (f n)
  have h n : (f n).Idem := (mono n n le_rfl).1
  have m i j (l : i ≤ j) :
      (r i).range ≤ (r j).range ∧ (r j).ker ≤ (r i).ker := by
    have e : r i ≫ₐ r j = r i := by unfold r; rw [← AF.map_seq, (mono i j l).1]
    have c : r i ≫ₐ r j = r j ≫ₐ r i := by rw [e]; unfold r; rw [← AF.map_seq, (mono i j l).2]
    have d n : (r n).Idem := gen_idem.mpr (h n)
    rw [← e, (d i).range_seq (d j) c, (d i).ker_seq (d j) c]
    exact ⟨inf_le_right, le_sup_right⟩
  have tr := tendsto_atTop_ciSup (f := fun n => (r n).range)
    (fun i j l => (m i j l).1) (OrderTop.bddAbove _)
  have tk := tendsto_atTop_ciInf (f := fun n => (r n).ker)
    (fun i j l => (m i j l).2) (OrderBot.bddBelow _)
  obtain ⟨g,hg,p,q⟩ := (closed_projects A).mem_of_tendsto (tr.prodMk_nhds tk)
    (Eventually.of_forall fun n => ⟨f n,h n,rfl,rfl⟩)
  exact ⟨g,h,hg,p.symm ▸ tr,q.symm ▸ tk⟩

end Arith
end OAI.NumberTheory.Langlands.ArithmeticIntersections
