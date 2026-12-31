module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CaptureStill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic

/-!
# Tensor strengthening
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Capture

open ArithmeticIntersections Arith

variable
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H}
  {S : Arith}
  {P : PrimePlaces S} {r : ℝ} {a : Tape P r}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : a.Label G} {F : Filter (Profile G)}
  (c : Capture i t l F)
    {w : ℝ} (hw : 0 < w) {X : H}

theorem base_tensor (M : Sb (i X)) (Y : H) :
    c.φ.sub ((i.mul X Y).hom.push ((tRight (i Y)).sub M)) =
      (c.J.mul X Y).hom.push ((tRight (c.J Y)).sub (c.φ.sub M)) := by
  rw [c.preserves.sub_push,← Sb.tensor_top,c.φ.sub_tensor c.preserves.rightExact,
    AF.sub_top,Sb.tensor_top, ← Mor.seq_push]
  rfl

theorem piece_tensor (U : Sb (t.T hw ⊗ₒ X)) (Y : H) :
    c.piece hw ((tAssoc _ _ _).hom.push ((tRight Y).sub U)) =
      ((a.T w).obj ◁ₐ (c.J.mul X Y).hom).push
        ((tAssoc _ _ _).hom.push ((tRight (c.J Y)).sub (c.piece hw U))) := by
  have e : c.slit hw (X ⊗ₒ Y) =
      (c.J.mulFrame (c.width hw) (c.J.mulFrame (.refl _) (.refl _))).trans
        ((IsoA.refl _).tensor (c.J.mul X Y)) := by
    rw [c.J.mulFrame_refl,c.J.mulFrame_trans]
    simp [slit]
  rw [piece,e,AF.atSub_trans, c.exactJ.atSub_push
      (c.J.mulFrame (c.slit hw X) (.refl _)),
    ← Sb.tensor_top,c.J.atSub_tensor c.exactJ.rightExact,
    AF.atSub_top,Sb.tensor_top,slit,c.J.atMor_tAssoc]
  rfl

theorem tensor [LengthComplete H] [S.Coherent] [S.NeutralTensor]
    (M : Sb (i X)) (Y : H) :
    (tAssoc _ _ _).hom.push ((tRight Y).sub (c.still hw M)) ≤
      c.still hw ((i.mul X Y).hom.push ((tRight (i Y)).sub M)) := by
  rw [obs,base_tensor,piece_tensor]
  exact ((c.observed hw M).tRight (c.uncharged Y)).push (c.uncharged _) _
end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
