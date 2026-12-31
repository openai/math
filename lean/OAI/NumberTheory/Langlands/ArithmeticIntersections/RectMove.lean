module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PayCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Moving a rectangle presentation down to clear factors

If a finite meet of rectangles in core cuts approximates a clear cut,
a presentation with the same number of rectangles and error, but using
clear factors, exists after a diagonal extension.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Filter TimeGroup
open scoped Ac Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {R : Arith} {P : PrimePlaces R} {s : Sample P G}
variable {A B : R.Bundle}

theorem Sample.Action.rect_dist [Coherent R] [R.NeutralTensor]
    (hs : s.Action) (hA : A.Neutral) (hB : B.Neutral)
    {Z : (A.tensor B).Cut} (hZ : (A.tensor B).Clear Z)
    {ι : Type} {a : ι → A.Cut} {b : ι → B.Cut}
    (ha : ∀ j, s.Core A (a j)) (hb : ∀ j, s.Core B (b j)) (z : TimeGroup G) :
    dist Z (⨅ j, (s.act A z (a j)).boxPlus (s.act B z (b j))) =
      dist Z (⨅ j, (a j).boxPlus (b j)) := by
  have hAB := hA.tensor hB
  have h j : s.Core (A.tensor B) ((a j).boxPlus (b j)) :=
    hs.core_sup (hs.core_tRight (ha j) hB) (hs.core_tLeft (hb j) hA)
  have act j : s.act (A.tensor B) z ((a j).boxPlus (b j)) =
      (s.act A z (a j)).boxPlus (s.act B z (b j)) := by
    rw [Sb.boxPlus, Sb.boxPlus,
      hs.act_sup (hs.core_tRight (ha j) hB) (hs.core_tLeft (hb j) hA),
      hs.act_tRight (ha j) hB, hs.act_tLeft (hb j) hA]
  have e := hs.dist_act (hs.core_clear hAB hZ) (hs.core_iInf hAB h) z
  rw [hs.act_clear hAB hZ, hs.act_iInf hAB h] at e
  simpa only [act] using e

variable {I : Type} {U : UFrame I} {S : Arith} [Coherent R] [R.NeutralTensor] [Coherent S]
variable {p : Passage U (fun _ => R) S} {m : Map R S}

theorem Arith.Diagonal.rect_move
    (d : Diagonal p m) {t : I → ℝ} (ht : Tendsto t U.f atTop)
    (hs : s.Action) (hA : A.Neutral) (hB : B.Neutral)
    {Z : (A.tensor B).Cut} (hZ : (A.tensor B).Clear Z)
    {ι : Type} [Finite ι] {a : ι → A.Cut} {b : ι → B.Cut}
    (ha : ∀ j, s.Core A (a j)) (hb : ∀ j, s.Core B (b j)) :
    ∃ (a' : ι → (m.bundle A).Cut) (b' : ι → (m.bundle B).Cut),
      (∀ j, (m.bundle A).Clear (a' j)) ∧ (∀ j, (m.bundle B).Clear (b' j)) ∧
      dist (m.g.sub Z) ((m.tg.mul A.gen B.gen).hom.push (⨅ j, (a' j).boxPlus (b' j))) =
        dist Z (⨅ j, (a j).boxPlus (b j)) := by
  choose a' ac aclear using fun j =>
    (ha j).cheap.exists_clear ht (d.bridge A) ((d.strong.neutral_bundle_iff A).mpr hA)
  choose b' bc bclear using fun j =>
    (hb j).cheap.exists_clear ht (d.bridge B) ((d.strong.neutral_bundle_iff B).mpr hB)
  refine ⟨a', b', aclear, bclear, ?_⟩
  have h := Bridge.Cut.iInf fun j => (ac j).boxPlus (bc j)
  have h' := h.via (D := m.bundle (A.tensor B)) (m.tc.mul A.obj B.obj)
  rw [← d.tensor, m.toTMap.mul_hom A B] at h'
  exact tendsto_nhds_unique ((d.cut _ Z).tendsto_dist h')
    (tendsto_const_nhds.congr fun _ => (hs.rect_dist hA hB hZ ha hb _).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
