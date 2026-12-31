module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RN.Reactor
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SoftInterpolationAndIntegration
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.AlgebraOfSoftBall
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Panel

/-!
# Moving geometry estimates

* A spot: a position near nominal in the ledger.
* Inverse deformation estimate is part of a spot. To infer it
  we use a gap to invoke a package of kernel bounds; the estimate
  we obtain is actually at the same slot.
* Interpolation step for the nominal determinant error.
* Kernel prices on displaced geometry.
* Horizontality: cheap derivative along nominal label vorticity.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.RN
open VX Set Hall Zone Finish
open scoped FastNormed FastVector FastPacket

variable [Hall] {s s' : Pass} {k : ℕ} {A B : ℝ}

/-! ## Nominal -/

lemma launch (s : Pass) : Paid rich 379 s rim η₀ (p.a 890) :=
  ((Paid.ofPlus (s := 0) (stage.texture.launch.order (by decide : 379 ≤ 380))
    (.ofRim model.launch_kept)).slot s.zero_le)

lemma Paid.pulse {d z} {u : Wind} (hu : Paid d k s z u A) :
    Paid d k s rim (pulse u) (p.a 891 * A) :=
  (hu.localize.wedge ((launch s).lower hu.cap)).weaken (by spend [hu.nonneg])

lemma matrix (s : Pass) : Paid rich 379 s free F (p.a 890) :=
  (Paid.localCost (d := rich) (s := 0) (k := 379) le_rfl model.moves.good.dx
    .lens (stage.texture.matrix.order (by decide))).slot s.zero_le

lemma inverse (s : Pass) : Paid rich 379 s free (invT F) (p.a 890) :=
  (Paid.localCost (d := rich) (s := 0) (k := 379) le_rfl model.moves.good_matrix
    .lens (stage.texture.inverse.order (by decide))).slot s.zero_le

lemma mute_delta (s : Pass) :
    Paid plain 380 s free (f.muteInv - invT F) (p.a 899.5)⁻¹ :=
  (Paid.localCost (d := plain) (s := 0) (k := 380) le_rfl
    (stage.mute_good.sub model.moves.good_matrix) .lens stage.texture.delta).slot s.zero_le

lemma mute_cost (s : Pass) : Paid plain 380 s free f.muteInv (p.a 891) :=
  (((mute_delta s).add (inverse s).scaled).congr
    (sub_add_cancel ..).symm).weaken (by spend [])

/-! ## Determinant -/

lemma Paid.determinant {T : Tensor} (ht : Paid plain k s free T A) :
    Paid plain k s free (dets T) (p.a 880.17 * A ^ 3) := by
  obtain ⟨_, e, _, b⟩ := ht.receipt
  exact .localCost ht.cap ht.good.dets
    (fun t _ hx => congrArg (·.det) (e t hx))
    (Ball.det b chart s.ok (ht.rank.trans (by decide)))

private def triad (T U V : Tensor) : Scalar := fun t x =>
  dot (cross (T t x (unitVec 0)) (U t x (unitVec 1))) (V t x (unitVec 2))

omit [Hall] in
private lemma det_telescope (T U : Tensor) :
    dets T - dets U = triad (T - U) T T + triad U (T - U) T + triad U U (T - U) := by
  have diag W : dets W = triad W W W := by
    funext t x
    rw [dets, triad, triple_mat]
    simp [cross_apply_fin]
  rw [diag, diag U]
  funext t x
  simp only [triad, Pi.add_apply, Pi.sub_apply, sub_apply,
    cross_sub_left, cross_sub_right, dot_sub_left, dot_sub_right]
  abel

private lemma Paid.triad {T U V : Tensor} {C}
    (ht : Paid plain k s free T A) (hu : Paid plain k s free U B) (hv : Paid plain k s free V C) :
    Paid plain k s free (triad T U V) (p.a 881 * ((p.a 881 * (A * B)) * C)) :=
  ((ht.column 0).wedge (hu.column 1)).bilin (hv.column 2) (dotCLM ℝ)
    (norm_dotCLM_le.trans (by norm_num))

lemma Paid.dets_sub {T U : Tensor} (ht : Paid plain k s free T A)
    (hu : Paid plain k s free U A) (hd : Paid plain k s free (T - U) B) :
    Paid plain k s free (dets T - dets U) (p.a 882 * A ^ 2 * B) := by
  rw [det_telescope]
  exact (((hd.triad ht ht).add (hu.triad hd ht)).add (hu.triad hu hd)).weaken
    (by spend [ht.nonneg, hd.nonneg])

/-! ## Interpolation of nominal errors -/

/-- Paying once from a mask through values and high soft cost. -/
lemma residual_interp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : Film E} (hu : Good u) (he : Same u v)
    (h : Ball c 380 (mark 1) v (p.a 915))
    (h₀ : ∀ t x, ‖v t x‖ ≤ (p.big 5000)⁻¹) :
    Paid plain 379 (mark 2) free u (p.big 4999)⁻¹ := by
  refine .localCost (by decide) hu he ?_
  exact (h.interp (k := 379) (τ := (p.big 5000)⁻¹) chart (mark 1).ok (mark 2).ok
    (by decide) (by decide) (mark_gap 1 2).ball_room
    (by spend []) (by spend []) (fun t x => by spend [h₀ t x])).weaken (by spend [])

lemma lens_work {t x} (h : c.wall.lens t x ≠ 0) : x ∈ c.work := by
  rw [Camera.work, Metric.mem_closedBall, dist_zero_right]
  exact le_trans (le_of_not_gt (fun hx => h (Wall.lens_kept wall_pos t x hx)))
    (mul_le_mul_of_nonneg_right (by norm_num) wall_pos.le)

lemma lens_norm (t x) : ‖c.wall.lens t x‖ ≤ 1 :=
  (Real.norm_of_nonneg (Wall.shutter_bounds ..).1).trans_le (Wall.shutter_bounds ..).2

/-- Small nominal determinant error in a plain budget.
We have it through values; pay using interpolation
(after cutting down with a lens mask). -/
lemma det_error :
    Paid plain 379 (mark 2) free (dets F - 1) (p.big 4999)⁻¹ := by
  let a := c.wall.lens
  have ha : Ball c 380 (mark 1) a (p.a 880.15) :=
    (PlusBall.lens (k := 380) chart (mark 1).ok (by decide)).ball
  have h := (stage.texture.matrix.ball.slot chart (mark 1).zero_le).det
    chart (mark 1).ok (by decide)
  let v := dets (a • F) - a * a * a
  have e t x : v t x = a t x ^ 3 * ((F t x).det - 1) := by
    change (a t x • F t x).det - a t x * a t x * a t x = _
    rw [mat_det_smul]
    ring
  refine residual_interp ((matrix 0).good.dets.sub (Paid.one 0).good)
    (v := v) (fun t x hx => ?_) ?_ (fun t x => ?_)
  · rw [e, show a t x = 1 from window_lens t hx, one_pow, one_mul]
    rfl
  · exact (h.sub ((ha.mul ha chart (mark 1).ok (by decide)).mul ha chart
      (mark 1).ok (by decide))).weaken (by spend [])
  rw [e]
  by_cases hx : a t x = 0
  · rw [hx, zero_pow (by decide), zero_mul, norm_zero]
    spend []
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (lens_norm t x))).trans (stage.det t (lens_work hx))

/-! ## Spots -/

/-- Position near nominal with the inverse deformation estimate.
Construct with `of_offset` given just a small budget for
`X - Y` at a slot with room left. -/
structure Spot (k : ℕ) (s : Pass) (X : Wind) (D : ℝ) : Prop where
  offset : Paid rich k s here (X - Y) D
  small : D ≤ (p.a 990)⁻¹
  moves : Moves X
  delta : Paid plain k s free (invT (dx X) - invT F) (p.a 885 * D)

variable {X X' : Wind} {D : ℝ}

lemma Paid.displacement (h : Paid rich k s here (X - Y) D) (hd : D ≤ (p.a 990)⁻¹) :
    Displacement c k s Y X D :=
  ⟨h.wall, by spend [hd], h.plus⟩

namespace Spot

variable (h : Spot k s X D)
include h

lemma displacement : Displacement c k s Y X D :=
  h.offset.displacement h.small

lemma nonneg : 0 ≤ D := h.offset.nonneg

lemma cap : k ≤ 379 := h.offset.cap

lemma slot (hs : s ≤ s') : Spot k s' X D :=
  ⟨h.offset.slot hs, h.small, h.moves, h.delta.slot hs⟩

lemma order {j} (hj : j ≤ k) : Spot j s X D :=
  ⟨h.offset.order hj, h.small, h.moves, h.delta.order hj⟩

omit h in
lemma down (h' : Spot (k+1) s X D) : Spot k s X D := h'.order (Nat.le_succ _)

lemma matrix_delta : Paid plain k s here (dx X - F) D :=
  h.offset.unscaled.congr (h.moves.good.dx_sub model.moves.good).symm

lemma matrix_cost : Paid plain k s free (dx X) (p.a 891) :=
  ((h.matrix_delta.localize.add ((matrix s).base.order h.cap)).congr
    (sub_add_cancel ..).symm).weaken (by spend [h.small])

lemma inverse_cost : Paid plain k s free (invT (dx X)) (p.a 891) :=
  ((h.delta.add ((inverse s).base.order h.cap)).congr
    (sub_add_cancel ..).symm).weaken (by spend [h.small])

omit h

lemma nominal (hd : 0 ≤ D) (hD : D ≤ (p.a 990)⁻¹) (hk : k ≤ 379) : Spot k s Y D :=
  ⟨((Paid.zero hk).congr (sub_self Y)).weaken hd, hD, model.moves,
    ((Paid.zero (d := plain) (hk.trans (by decide))).congr (sub_self _)).weaken (by spend [hd])⟩

lemma center (s : Pass) : Spot 379 s Y 0 :=
  nominal le_rfl (by spend []) le_rfl

lemma of_offset (hx : Paid rich k s here (X - Y) D)
    (hd : D ≤ (p.a 990)⁻¹) (gap : Gap s s') :
    Spot k s X D := by
  have hr := gap.response hx.rank
  have hw := hx.displacement hd
  have hy : Spot k s Y D := nominal hx.nonneg hd hx.cap
  have hm := hr.moves hw
  exact ⟨hx, hd, hm,
    .localCost hx.rank (hm.good_matrix.sub model.moves.good_matrix)
      .shade (hr.inv_lip hw hy.displacement hx.plus)⟩

include h

lemma reference : Spot k s Y D := nominal h.nonneg h.small h.cap

lemma density_cost : Paid plain k s free (density X) (p.a 892) := by
  refine (h.inverse_cost.determinant.weaken (by spend [])).congr ?_
  funext t x
  exact (det_inverse _).symm

private lemma adj_eq : adj (dx X) = dets (dx X) • invT (dx X) := by
  funext t x
  exact adjug_eq_inverse (h.moves.det_pos t x).ne'

lemma adj_cost : Paid plain k s free (adj (dx X)) (p.a 892) := by
  rw [h.adj_eq]
  exact (h.matrix_cost.determinant.smul h.inverse_cost).weaken (by spend [])

lemma det_close (hs : mark 2 ≤ s) :
    Paid plain k s free (dets (dx X) - 1) (p.a 892 * (D + p.V⁻¹)) := by
  have h₁ := h.matrix_cost.dets_sub h.reference.matrix_cost h.matrix_delta.localize
  have h₂ := (det_error.slot hs).order h.cap
  rw [← sub_add_sub_cancel _ (dets F)]
  exact (h₁.add h₂).weaken (by spend [h.nonneg])

lemma adj_close (hs : mark 2 ≤ s) :
    Paid plain k s free (adj (dx X) - invT F) (p.a 893 * (D + p.V⁻¹)) := by
  have hd := (h.det_close hs).smul h.inverse_cost
  rw [sub_smul, one_smul, ← h.adj_eq] at hd
  rw [← sub_add_sub_cancel _ (invT (dx X))]
  exact (hd.add h.delta).weaken (by spend [h.nonneg])

lemma density_close (hs : mark 2 ≤ s) :
    Paid plain k s free (density X - 1) (p.a 893 * (D + p.V⁻¹)) := by
  refine ((h.density_cost.mul (h.det_close hs)).neg.weaken (by spend [h.nonneg])).congr ?_
  funext t x
  have : dets (dx X) t x ≠ 0 := (h.moves.det_pos t x).ne'
  change (dets (dx X) t x)⁻¹ - 1 = -((dets (dx X) t x)⁻¹ * (dets (dx X) t x - 1))
  rw [mul_sub, mul_one, inv_mul_cancel₀ this, neg_sub]

/-! ## Kernel operations -/

lemma matrix_lip (h' : Spot k s X' D) (hl : Paid rich k s here (X - X') B) :
    Paid plain k s here (dx X - dx X') B :=
  hl.unscaled.congr (h.moves.good.dx_sub h'.moves.good).symm

lemma inverse_lip (h' : Spot k s X' D) (hl : Paid rich k s here (X - X') B)
    (gap : Gap s s') :
    Paid plain k s free (invT (dx X) - invT (dx X')) (p.a 885 * B) :=
  .localCost hl.rank (h.moves.good_matrix.sub h'.moves.good_matrix)
    .shade ((gap.response hl.rank).inv_lip h.displacement h'.displacement hl.plus)

variable {u : Wind}

/-- Biot–Savart pays a rich budget from plain. -/
lemma velocity (hu : Paid plain k s here u A) (gap : Gap s s') :
    Paid rich k s' free (vortexX X u) (p.a 885 * A) :=
  .localCost h.cap (hu.light.drift h.moves).good .lens
    ((gap.response hu.rank).velocity h.displacement hu.ball hu.wall)

lemma velocity_lip (h' : Spot k s X' D) (hl : Paid rich k s here (X - X') B)
    (hu : Paid plain k s here u A) (gap : Gap s s') :
    Paid rich k s' free (vortexX X u - vortexX X' u) (p.a 885 * A * B) :=
  .localCost h.cap ((hu.light.drift h.moves).good.sub (hu.light.drift h'.moves).good)
    .lens ((gap.response hu.rank).velocity_lip h.displacement h'.displacement
      hl.plus hu.ball hu.wall)

/-- Leray projection on a one-form at plain finish. -/
lemma projection (hu : Paid plain k s here u A) (gap : Gap s s') :
    Paid plain k s' free (press X u) (p.a 892 * A) := by
  refine .localCost hu.cap (good_press h.moves hu.light) .lens ?_
  rw [press_eq h.moves hu.good]
  have hu' := h.inverse_cost.tr.act hu
  exact ((gap.response hu.rank).projected h.displacement hu'.ball hu'.wall).weaken
    (by spend [hu.nonneg])

lemma projection_shift (hu : Paid plain k s here u A) (gap : Gap s s') :
    Paid plain k s' free (press X u - press Y u) (p.a 892 * A * D) := by
  refine .localCost hu.cap ((good_press h.moves hu.light).sub (good_press model.moves hu.light))
    .lens ?_
  rw [press_eq h.moves hu.good, press_eq model.moves hu.good]
  let v := tr (invT (dx X)) ⊡ u
  let w := tr (invT F) ⊡ u
  have hv := h.inverse_cost.tr.act hu
  have hw := h.reference.inverse_cost.tr.act hu
  have hd := (h.delta.tr.act hu).congr (v := v - w) (by
    have e : tr (invT (dx X) - invT F) = tr (invT (dx X)) - tr (invT F) :=
      funext fun _ => funext fun _ => map_sub (transpCLM ℝ) _ _
    rw [e, sub_act])
  have hr := gap.response hu.rank
  have hy := h.reference.displacement
  have h₁ := hr.projected h.displacement hd.ball hd.wall
  have h₂ := hr.projected_lip h.displacement hy h.offset.plus hw.ball hw.wall
  refine ((h₁.add h₂).congr (fun t x => ?_)).weaken (by spend [hu.nonneg, h.nonneg])
  have e : project (X t) (v t - w t) = _ :=
    h.moves.project_sub t (hv.good.smooth t) (hw.good.smooth t)
      (hv.wall.compact t) (hw.wall.compact t)
  change c.wall.lens t x • (project (X t) (v t) x - project (Y t) (w t) x) =
    c.wall.lens t x • project (X t) (v t - w t) x +
    c.wall.lens t x • (project (X t) (w t) x - project (Y t) (w t) x)
  rw [e, Pi.sub_apply, ← smul_add, sub_add_sub_cancel]

end Spot

/-! ## Cheap horizontal derivative -/

lemma launch_support (s : Pass) (t) : Function.support (η₀ t) ⊆ c.e '' (s.core c) :=
  model.woven.support.trans (image_mono
    ((chart.cabins_inside (by norm_num) le_rfl).trans (s.ok.subset_core chart.toFlatOk)))

/-- Horizontal derivative without V; uses that launch is
supported in the camera core and horizontal for that chart. -/
lemma Paid.horizontal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Film E} (hu : Paid plain (k+1) s here u A) (gap : Gap s s') :
    Paid plain k s' rim (fun t x => RN.dx u t x (η₀ t x)) (p.a 891 * A) := by
  have hk := hu.rank
  have he := (launch s').base.order (Nat.le_of_succ_le_succ hk)
  have hb := hu.ball.advect he.ball chart jacobian s.ok s'.ok (hk.trans (by decide))
    gap.le.1 gap.ball_room (launch_support s) (fun _ => stage.propels.horizontal)
  exact (.ofBall (hb.weaken (by spend [hu.nonneg])) (.ofRim (he.inside.clm _)) he.cap)

end PressureFeedback.ChamberPackets.RN

end

end OAI.MathematicalPhysics.NavierStokes
