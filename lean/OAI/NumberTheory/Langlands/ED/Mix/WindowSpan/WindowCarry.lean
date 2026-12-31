module

public import OAI.NumberTheory.Langlands.ED.Mix.WindowOverlay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.MoverRotate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AF.SubVia

/-! # Moving commutes with window pullback -/

namespace OAI.NumberTheory.Langlands.ED.Mix.WindowSpan
open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {W : Ac.{0}} [Tensor W]
  {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S} {M : m.Mover F G}
  (h : M.Valid) {X Y : R.Bundle} (w : WindowSpan X Y) (P : W)

private lemma nat (f : Mor X.obj Y.obj) :
    m.g.Carries (h.iso_gen X P).iso (h.iso_gen Y P).iso
      ((X.tensor (F.bundle P)).map (Y.tensor (F.bundle P)) (f ▷ₐ _))
      (((m.bundle X).tensor (G.bundle P)).map ((m.bundle Y).tensor (G.bundle P))
        (m.c.map f ▷ₐ _)) := by
  unfold AF.Carries
  erw [← m.bundle_map]
  change _ ≫ₐ M.gen _ _ = M.gen _ _ ≫ₐ _
  unfold AddMap.Mover.gen
  rw [← Bundle.map_seq, ← Bundle.map_seq]
  exact congrArg _ (h.natural_right f P)

include h

public theorem carry_pull (y : (Y.tensor (F.bundle P)).Cut) :
    carry M X P ((w.tensor (F.bundle P)).q.pull y) =
      ((w.map m).tensor (G.bundle P)).q.pull (carry M Y P y) := by
  rw [pull, pull]
  refine ((nat h P w.a).subVia_push m.exactG _).trans ?_
  exact congrArg _ ((nat h P w.b).subVia_pull m.exactG y)

omit h

public theorem lo_map (m : AddMap R S) :
    (w.map m).q.lo = m.g.sub w.q.lo := by
  rw [Sq.lo, Sq.lo, pull, pull, map_left, map_right, m.exactG.sub_push, m.exactG.sub_pull,
    AF.sub_bot]
  rfl

end OAI.NumberTheory.Langlands.ED.Mix.WindowSpan
