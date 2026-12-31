module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scan

/-!
# Normalized film prices of clips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork Filter Epoch
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime] {N D : Type} {r : Epoch p N}
variable {C : Ac.{0}} [Tensor C] [Rows C] {L : LabelCat C (Shelf D)} [L.Law]
variable {w : Stand L r}

variable (w) (A : Row L.cat)

private lemma blank_window (s : ℕ) :
    (r.c s).D.window ((w.slate A r.blank).patch s).lower =
      (r.c s).D.window ((w.film.origin A).patch s).lower ∧
    (r.c s).D.window' ((w.slate A r.blank).patch s).upper =
      (r.c s).D.window' ((w.film.origin A).patch s).upper := by
  have h := (r.c s).D.window_single (w := r.fence s)
    (A := (w.mount s).space A) le_rfl (rebate (X := A.lLab.flat) r.blank s)
  erw [Scene.window_blank, Scene.window'_blank, h.1, h.2]
  simp only [rebate, blank, Scene.price_record_id, EReal.toReal_zero, neg_zero, zero_div,
    EReal.coe_zero, Probe.shift_zero, and_self]

lemma blank_origin_left (y : w.film.Strip A) (J : ℝ) :
    (w.slate A r.blank).val (aid _) y J = (w.film.origin A).val (aid _) y J := by
  refine congrArg (nlim _ _ _) (funext fun s => ?_)
  unfold Film.Strip.raw Film.Strip.block
  change ((r.c s).D.bill _ _).price = ((r.c s).D.bill _ _).price
  simp only [Scene.bill, Patch.connect]
  erw [(w.blank_window A s).1]
  rfl

lemma blank_origin_right (y : w.film.Strip A) (J : ℝ) :
    y.val (aid _) (w.slate A r.blank) J = y.val (aid _) (w.film.origin A) J := by
  refine congrArg (nlim _ _ _) (funext fun s => ?_)
  unfold Film.Strip.raw Film.Strip.block
  change ((r.c s).D.bill _ _).price = ((r.c s).D.bill _ _).price
  simp only [Scene.bill, Patch.connect]
  erw [(w.blank_window A s).2]
  rfl

variable {w}

lemma Valid.normalized (hw : w.Valid)
    {x y : r.Clip A.lLab.flat} {s : ℕ} {J : ℝ} (hJ : 0 < J)
    (h : Cuts.Link (r.c s) (height J s) (x s) (y s)) :
    Patchwork.normalized (scale s) (Film.charge A J s)
      ((w.slate A x).raw (aid _) (w.slate A y) J s) =
    ↑(J * Real.log A.dim + Cuts.bill (r.c s) (height J s) (x s) (y s) / norming s / (2 * J)) := by
  have hs := scale_pos s
  have hp := mul_pos hs hJ
  have fit := (hw.fits s).ok A.lBase
  unfold Film.Strip.raw Film.Strip.block
  rw [Projection.map_aid]
  have q := (r.c s).D.price_single (height J s) (w := r.fence s) hp.le
    (A := (w.mount s).space A) (B := (w.mount s).space A)
    fit fit h.left.center h.right.center (rebate x s) (rebate y s) id (aid _)
  erw [q, Probe.pull_id, ← h.seam.real, hw.pair A.lBase _ hp, ← EReal.coe_add]
  unfold Patchwork.normalized
  rw [← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  change _ = J * Real.log A.lBase.dim + _
  unfold norming height rebate Cuts.bill Film.charge
  field_simp
  ring

lemma Valid.curve (hw : w.Valid)
    {x y : r.Clip A.lLab.flat} {v} (h : r.Curve norming x y v) {J : ℝ} (hJ : 0 < J) :
    (w.slate A x).val (aid _) (w.slate A y) J = ↑(J * Real.log A.dim + v / (2 * J)) :=
  tendsto_nhds_unique_of_eventuallyEq (nlim.tendsto ..) (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.add ((h.tends J hJ).div_const _)))
    (.of_forall fun s => hw.normalized A hJ (h.link s _ (mul_pos (scale_pos s) hJ)))

lemma Valid.slate (hw : w.Valid) {x : r.Clip A.lLab.flat} (hx : r.Tame norming x) :
    (w.slate A x).Admissible where
  good := by
    filter_upwards [hx.mosaic] with s hs
    refine Patch.paired_good ((hw.fits s).ok A.lBase) ?_ _
    rwa [w.film_guard]
  partner := by
    intro J hJ
    rw [hw.curve A hx.self hJ, zero_div, add_zero, expAt.coe, mul_div_cancel_left₀ _ hJ.ne',
      Real.exp_log A.dim_pos]
  lower hJ := by
    obtain ⟨v, -, h⟩ := hx.origin
    rw [← blank_origin_right, hw.curve A h hJ]
    exact EReal.coe_lt_top _
  upper hJ := by
    obtain ⟨v, h, -⟩ := hx.origin
    rw [← blank_origin_left, hw.curve A h hJ]
    exact EReal.coe_lt_top _

lemma Valid.scan (hw : w.Valid) {x : r.Clip A.lLab.flat} (hx : r.Tame norming x) :
    (w.scan A x).strip = w.slate A x := by
  rw [Stand.scan, w.frame_exact (hw.slate A hx)]
  rfl

lemma Q_eq {X Y : w.film.charts A} {J v : ℝ} (hJ : 0 < J)
    (h : X.strip.val (aid _) Y.strip J = ↑(J * Real.log A.dim + v / (2 * J))) :
    w.film.price.Q X Y J = Real.exp (v / (2 * J ^ 2)) := by
  simp only [Charts.Price.Q, Film.price]
  rw [h, expAt.coe, ENNReal.toReal_ofReal (Real.exp_pos _).le, add_div,
    mul_div_cancel_left₀ _ hJ.ne', Real.exp_add, Real.exp_log A.dim_pos,
    mul_div_cancel_left₀ _ A.dim_pos.ne', div_div, mul_assoc, ← sq]

lemma Valid.bound (hw : w.Valid)
    {x y : r.Clip A.lLab.flat} {v} (hx : r.Tame norming x) (hy : r.Tame norming y)
    (h : r.Curve norming x y v) (J : ℝ) (hJ : 0 < J) :
    w.film.price.Q (w.scan A x) (w.scan A y) J = Real.exp (v / (2 * J ^ 2)) := by
  apply Q_eq A hJ
  rw [hw.scan A hx, hw.scan A hy]
  exact hw.curve A h hJ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand
