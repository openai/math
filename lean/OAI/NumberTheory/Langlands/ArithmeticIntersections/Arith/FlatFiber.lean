module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Trimmed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI

/-!
A criterion to embed a generic category in a length-complete category.
Only need to exhibit bundle lifts. Cut lifting follows by density of ranges
and completeness.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands
open scoped Ac

variable {R : Arith} {Y V : Ac.{0}}
  [Tensor Y] [Abel Y] [Measured Y] [LengthComplete Y]
  [Tensor V] [Abel V] [Measured V]
  {g : TFun R.G V} {s : TFun Y V} {H : TFun R.B Y}
  (eg : g.Scales 1) (es : s.Scales 1)
  (i : TI (H.seq s) (R.genT.seq g))

include eg es i

omit [LengthComplete Y] in
private theorem range_lift
    {X X' : R.B} (f : Mor X' X) :
    (i.app X).hom.push (s.sub (H.map f).range) = g.sub (R.gen.map f).range := by
  have h : s.map (H.map f) ≫ₐ (i.app X).hom =
      (i.app X').hom ≫ₐ g.map (R.gen.map f) := i.natural f
  rw [es.exact.sub_range, ← Mor.range_seq, h, (i.app X').hom_epic.range_seq,
    eg.exact.sub_range]

private theorem cut_lift [R.IsDense] {X : R.B} (P : Sb (R.gen X)) :
    ∃ P' : Sb (H X), (i.app X).hom.push (s.sub P') = g.sub P := by
  let A : R.Bundle := X
  let f := (i.app X).hom
  have hg : Isometry (g.sub (X := R.gen X)) :=
    Isometry.of_dist_eq fun _ _ => by rw [Sb.dist_eq, Sb.dist_eq, eg.sbDist_eq]
  have hs : Isometry (s.sub (X := H X)) :=
    Isometry.of_dist_eq fun _ _ => by rw [Sb.dist_eq, Sb.dist_eq, es.sbDist_eq]
  have h := hs.isClosedEmbedding.isClosed_range.preimage
    (f.continuous_pull.comp hg.continuous)
  have hall : f.pull (g.sub P) ∈ Set.range s.sub := by
    refine closure_minimal ?_ h (A.dense P)
    rintro _ ⟨U,rfl⟩
    let B := Bundle.of U.obj
    let j : Mor B.inB X := U.incl
    have e : (R.gen.map j).range = A.fiber U := by
      change (B.map A U.incl).range = _
      simpa only [Sb.range_incl] using (B.fiber_range A U.incl).symm
    rw [← e]
    exact ⟨_, (show s.sub (H.map j).range = f.pull (g.sub (R.gen.map j).range) by
      rw [← range_lift eg es i, (i.app X).hom_monic.pull_push])⟩
  obtain ⟨P',h⟩ := hall
  exact ⟨P', by rw [h, (i.app X).hom_epic.push_pull]⟩

theorem lift_generic [TensorFactorAPI.{0}] [R.IsDense] [R.Trimmed] [TensorExact Y] :
    ∃ j : TFun R.G Y, j.Scales 1 := by
  obtain ⟨j,_,b,_⟩ := TensorFactorAPI.factor
    (Trimmed.subquotDense_gen R) eg.exact es.exact es.faithful_one i (cut_lift eg es i)
  have w : (j.seq s).Scales 1 := eg.of_iso b.toAI.symm
  exact ⟨j, w.of_seq_one es⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
