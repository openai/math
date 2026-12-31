module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Capture.CaptureStill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RubyLaws.RubyEye
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeLaws.EyeOps

/-!
# Exact behavior with inverse images and radix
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
  {u w : ℝ} (hw : 0 < w) {X Y : H}

theorem at_rad (p) (hu : 0 < u) (h : u ≤ w) (X : H) :
    c.J.atMor (c.slit hu X) (c.slit hw X) (t.rad p hu hw ▷ₐ X) =
      a.radT p u w ▷ₐ c.J X := by
  have e : c.J.atMor (c.width hu) (c.width hw) (t.rad p hu hw) = a.radT p u w :=
    (c.J.atMor_eq_iff ..).mpr (c.commutes p hu hw h)
  rw [slit,slit,c.J.atMor_tMap,e,AF.atMor_aid]

theorem at_right (g : Mor X Y) :
    c.J.atMor (c.slit hw X) (c.slit hw Y) (t.T hw ◁ₐ g) =
      (a.T w).obj ◁ₐ c.J.map g := by
  rw [slit,slit,c.J.atMor_tMap,AF.atMor_aid,AF.atMor_refl]

variable [LengthComplete H] [S.Coherent]

theorem bot (X : H) : c.still hw (⊥ : Sb (i X)) = ⊥ := by
  let M : Sb (i X) := ⊥
  have e : c.aim w M = ⊥ := by
    rw [aim, show M = ⊥ from rfl, AF.sub_bot]
    exact (c.optic.law hw).eye_bot (c.uncharged X)
  apply (len_faithful H).sb_eq_zero.mp
  have b := (c.le_still hw M _).mp le_rfl
  rw [e,le_bot_iff] at b
  change (len H).sb (c.still hw M) = 0
  rw [← c.piece_rank hw,b]; simp

variable [S.NeutralTensor]


theorem top (X : H) : c.still hw (⊤ : Sb (i X)) = ⊤ := by
  apply top_unique
  rw [le_still,aim,AF.sub_top]
  erw [(c.optic.law hw).eye_top (c.uncharged X)]
  exact le_top

theorem inf (M N : Sb (i X)) :
    c.still hw (M ⊓ N) = c.still hw M ⊓ c.still hw N := by
  refine eq_of_forall_le_iff (fun U => ?_)
  rw [le_still, le_inf_iff, le_still, le_still]
  unfold aim
  rw [c.preserves.sub_inf]
  erw [(c.optic.law hw).eye_inf (c.uncharged X),le_inf_iff]

theorem carry (p) {v} (h : w ≤ v) (M : Sb (i X)) :
    (t.rad p hw (hw.trans_le h) ▷ₐ X).push (c.still hw M) ≤
      c.still (hw.trans_le h) M := by
  rw [obs,piece,c.exactJ.atSub_push (c.slit hw X),c.at_rad _ p hw h]
  exact c.optic.toRubyLaws.obs_push (c.uses _) hw h (c.observed hw M)

theorem pull (g : Mor X Y) (M : Sb (i Y)) :
    c.still hw ((i.map g).pull M) = (t.T hw ◁ₐ g).pull (c.still hw M) := by
  refine eq_of_forall_le_iff (fun U => ?_)
  rw [le_still, ← Mor.push_le_iff, le_still]
  unfold piece aim
  rw [c.exactJ.atSub_push (c.slit hw X),at_right,c.preserves.sub_pull]
  erw [(c.optic.law hw).eye_pull (c.uncharged X) (c.uncharged Y)]
  exact Mor.push_le_iff.symm

end Capture
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
