import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Topology.OrientedCurve

/-!
Intersect a framed sheet with a regular level in a strip. A determinant calculation orients the
curve and identifies its sources and sinks on the two boundary faces.
-/

/-! Use coordinate `RectangleModel = (θ,t,plane)`. -/

namespace OAI.Geometry.Skein.DiskReading

open scoped _root_.Topology ContDiff _root_.Manifold Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev EdgeModel := ℝ × Euclidean 2

abbrev RectangleModel := ℝ × EdgeModel

namespace LevelCurve

abbrev level : RectangleModel →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ EdgeModel

abbrev time : RectangleModel →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

abbrev perpendicular : RectangleModel →L[ℝ] Euclidean 2 :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

abbrev timeInclusion : ℝ →L[ℝ] RectangleModel :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)

abbrev normalInclusion : Euclidean 2 →L[ℝ] RectangleModel :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)

namespace BlockDeterminant
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

private abbrev projection (g : X × Y →ₗ[ℝ] X × Y) : X→ₗ[ℝ] X :=
  (LinearMap.fst ℝ _ _).comp (g.comp (LinearMap.inl ℝ _ _))

private abbrev restrictY (g : X × Y →ₗ[ℝ] X × Y) : Y→ₗ[ℝ] Y :=
  (LinearMap.snd ℝ _ _).comp (g.comp (LinearMap.inr ℝ _ _))

private lemma det_lower_triangular (g : X × Y →ₗ[ℝ] X × Y) (h : ∀ y : Y, (g (0, y)).1 = 0) :
    g.det = (projection g).det*(restrictY g).det := by
  classical
  let p := Module.Free.chooseBasis ℝ X; let u := Module.Free.chooseBasis ℝ Y; let b := p.prod u
  let y := (LinearMap.snd ℝ _ _).comp (g.comp (LinearMap.inl ℝ _ _)); rw [← LinearMap.det_toMatrix b]
  rw [show LinearMap.toMatrix b b g = Matrix.fromBlocks (LinearMap.toMatrix p p (projection g)) 0
      (LinearMap.toMatrix p u y) (LinearMap.toMatrix u u (restrictY g)) from ?_,
      Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix, LinearMap.det_toMatrix]
  ext (i|i) (j|j) <;> simp [b,projection,restrictY,y,LinearMap.toMatrix,h]

private lemma det_upper_triangular (g : X × Y →ₗ[ℝ] X × Y) (h : ∀ x : X, (g (x, 0)).2 = 0) :
    g.det = (projection g).det*(restrictY g).det := by
  let d := LinearEquiv.prodComm ℝ X Y
  let f := d.toLinearMap.comp (g.comp d.symm.toLinearMap)
  rw [← LinearMap.det_conj g d, show LinearMap.det f = _ from det_lower_triangular f h, mul_comm]
  rfl

lemma det_time_mul_normal (g : RectangleModel→L[ℝ] RectangleModel) (h : level.comp g = level)
    (p : perpendicular (g (timeInclusion 1)) = 0) :
    g.det = time (g (timeInclusion 1)) * ((perpendicular.comp g).comp normalInclusion).det := by
  change LinearMap.det g.toLinearMap = _
  let f := g.toLinearMap
  have a : projection f = LinearMap.id :=
    LinearMap.ext fun x => DFunLike.congr_fun h (x, (0 : EdgeModel))
  rw [det_lower_triangular f (fun y => DFunLike.congr_fun h (0, y)), a, LinearMap.det_id, one_mul,
      det_upper_triangular,
    LinearMap.det_ring]; rfl
  intro x; change perpendicular (g (timeInclusion x)) = 0
  conv_lhs => arg 2; arg 2; arg 2; rw [show x = x • (1 : ℝ) by simp]
  rw [map_smul, map_smul, map_smul, p, smul_zero]

end BlockDeterminant

namespace Orientation
open SeparatingCut SeparatingCut.Straightening
variable (W : FramedSubmanifold RectangleModel RectangleModel 2)

structure LevelChart where
  c : Manifold.SmoothChart RectangleModel RectangleModel
  preservesLevel {x : RectangleModel} : x ∈ c.source→ level (c x) = level x
  support_iff {x} : x ∈ c.source→ ((c x).2.2 = 0 ↔ x ∈ W.support)
  frames {x} : x ∈ c.source→ x ∈ W.support → W.frame x = perpendicular.comp (c.tangent x)

abbrev RegularAt (x : RectangleModel) := Straightening.TransverseAt W level x

private def lineEquiv : Euclidean 1 ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean])

private def latitudeEquiv : Latitude ≃L[ℝ] RectangleModel :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (lineEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ
        (Euclidean 2)))

private theorem exists_levelChart {x} (i : x ∈ W.support) (w : RegularAt W x) :
    ∃ g : Orientation.LevelChart W, x ∈ g.c.source := by
  obtain ⟨f, t⟩ := Straightening.LevelChart.exists_chart _ level.contMDiff i w
  let d := f.chart.trans (ofLinearEquiv latitudeEquiv)
  refine ⟨⟨d, fun t => f.height t.1, fun t => f.support_iff t.1, ?_⟩, t, trivial⟩
  intro z i h; rw [show d = f.chart.trans _ from rfl, tangent_trans _ _ i, f.frames i.1 h, tangent_ofLinearEquiv]; rfl

private def reflect : RectangleModel ≃L[ℝ] RectangleModel :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
  ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean 2)))

private lemma reverse_sign : reflect.toContinuousLinearMap.det = -1 := by
  rw [BlockDeterminant.det_time_mul_normal (g := reflect.toContinuousLinearMap) (by rfl) (by rfl),
    show ((perpendicular.comp reflect.toContinuousLinearMap).comp normalInclusion).det = 1 from LinearMap.det_id, mul_one]; rfl

variable {W} {x : RectangleModel} (c : Orientation.LevelChart W)

lemma tangent_preserves_level (i : x ∈ c.c.source) : level.comp (c.c.tangent x) = level := by
  have t := level.hasFDerivAt.comp x (c.c.contMDiffOn.contDiffOn.differentiableOn (by simp) x i
    |>.differentiableAt (c.c.open_source.mem_nhds i) |>.hasFDerivAt)
  change _ = level
  have h :=
    (t.congr_of_eventuallyEq ((c.c.open_source.eventually_mem i).mono fun z
          e => (c.preservesLevel e).symm)).fderiv
  rw [tangent, mfderiv_eq_fderiv]; exact h.symm.trans level.hasFDerivAt.fderiv

lemma regularAt_of_chart (i : x ∈ c.c.source) (p : x ∈ W.support) : RegularAt W x := by
  let f := c.c.tangentIso i
  let u : RectangleModel := (1, 0)
  use f.symm u
  rw [c.frames i p, mfderiv_eq_fderiv, level.hasFDerivAt.fderiv]
  constructor
  · exact (congrArg perpendicular (f.apply_symm_apply u)).trans rfl
  · have h : level (f.symm u) = 1 :=
      (DFunLike.congr_fun (tangent_preserves_level c i) (f.symm u)).symm.trans
        (congrArg level (f.apply_symm_apply u))
    change level (f.symm u) ≠ (0 : ℝ)
    exact ne_zero_of_eq_one h

structure PositiveChart (W : FramedSubmanifold RectangleModel RectangleModel
      2) extends Orientation.LevelChart W where
  sign {x : RectangleModel} : x ∈ c.source→0 < (c.tangent x).det

lemma exists_positiveChart (i : x ∈ W.support) (u : RegularAt W x) :
    ∃ d : PositiveChart W, x ∈ d.c.source := by
  obtain ⟨a, i⟩ := exists_levelChart W i u
  suffices e : ∃ d : Orientation.LevelChart W, x ∈ d.c.source ∧ 0 < (d.c.tangent x).det by
    obtain ⟨g, i, p⟩ := e
    obtain ⟨U, z, w, h⟩ :=
      mem_nhds_iff.mp (((Manifold.continuousOn_tangent_det g.c).continuousAt
            (g.c.open_source.mem_nhds i)).eventually (lt_mem_nhds p))
    exact ⟨ { c := g.c.restrSource U w
              preservesLevel b := g.preservesLevel b.1
              support_iff b := g.support_iff b.1
              frames b h := g.frames b.1 h
              sign b := z b.2 }, ⟨i, h⟩⟩
  rcases lt_or_gt_of_ne (Manifold.tangent_det_ne_zero a.c i) with s|s; swap; exact ⟨_,i,s⟩
  let d := a.c.trans (ofLinearEquiv reflect)
  refine ⟨{ c := d
            preservesLevel t := a.preservesLevel t.1
            support_iff t := a.support_iff t.1
            frames t h := by
              rw [a.frames t.1 h, tangent_trans _ _ t, tangent_ofLinearEquiv]; rfl }, ⟨i, trivial⟩, ?_⟩
  change 0 < (d.tangent x).det
  rw [show d = a.c.trans _ from rfl, Manifold.tangent_det_trans .., tangent_ofLinearEquiv,
      reverse_sign, neg_one_mul]
  · exact neg_pos.mpr s
  exact ⟨i, trivial⟩

end Orientation
end LevelCurve

end

end OAI.Geometry.Skein.DiskReading

/-! Charting the positive direction and proof of balance. -/

namespace OAI.Geometry.Skein.DiskReading.LevelCurve.Orientation

open scoped _root_.Topology ContDiff _root_.Manifold Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {W : FramedSubmanifold RectangleModel RectangleModel 2} {r : ℝ}

abbrev axisPoint (r t : ℝ) : RectangleModel := (r, t, 0)

lemma axisPoint_cont (r) : Continuous (axisPoint r) := by unfold axisPoint; fun_prop

lemma axisPoint_deriv (r t) : HasDerivAt (axisPoint r) (timeInclusion 1) t :=
  HasDerivAt.prodMk (hasDerivAt_const t r) (HasDerivAt.prodMk (hasDerivAt_id' t)
      (hasDerivAt_const t (0 : Euclidean 2)))

private lemma increases_of_pos_deriv {f : ℝ→ℝ} {a t : ℝ} (g : HasDerivAt f a t) (v : 0 < a) :
    ∀ᶠ x in 𝓝 t, (t < x → f t < f x) ∧ (x < t→ f x < f t) := by
  have w := (hasDerivAt_iff_tendsto_slope.mp g).eventually (lt_mem_nhds v)
  rw [eventually_nhdsWithin_iff] at w
  filter_upwards [w] with x j
  by_cases m : x = t; subst x; simp
  have p := (show 0 < slope f t x from j m)
  rw [slope_def_field, div_pos_iff] at p
  constructor <;> intro q <;> obtain (⟨i,j⟩|⟨i,j⟩) := p <;> linarith

/-- Signed determinant at time collar. -/
def normalDet (W : FramedSubmanifold RectangleModel RectangleModel 2) (x : RectangleModel) : ℝ :=
  ((W.frame x).comp normalInclusion).det

namespace PositiveChart
variable (c d : PositiveChart W) {t : ℝ} {x : RectangleModel}

abbrev fits (p : RectangleModel) := p ∈ c.c.source

def draw (r : ℝ) (s : ℝ) := c.c.symm (axisPoint r s)

lemma draw_mem_source (i : axisPoint r t ∈ c.c.target) : c.fits (c.draw r t) := c.c.mem_source i

lemma chart_eq_axisPoint (i : c.fits x) (h : x ∈ W.support) :
    c.c x = axisPoint (level x) (time (c.c x)) := by
  exact Prod.ext (c.preservesLevel i) (Prod.ext rfl ((c.support_iff i).2 h))

lemma draw_chart (i : c.fits x) (h : x ∈ W.support) : c.draw (level x) (time (c.c x)) = x := by
  rw [draw, ← c.chart_eq_axisPoint i h, c.c.symm_apply_apply i]

lemma chart_draw (i : axisPoint r t ∈ c.c.target) : c.c (c.draw r t) = axisPoint r t :=
  c.c.apply_symm_apply i

lemma level_draw (i : axisPoint r t ∈ c.c.target) : level (c.draw r t) = r :=
  (c.preservesLevel (c.draw_mem_source i)).symm.trans (congrArg level (c.chart_draw i))

lemma draw_mem_support (i : axisPoint r t ∈ c.c.target) : c.draw r t ∈ W.support :=
  (c.support_iff (c.draw_mem_source i)).1 (congrArg perpendicular (c.chart_draw i))

lemma continuousAt_draw (i : axisPoint r t ∈ c.c.target) : ContinuousAt (c.draw r) t :=
  (c.c.symm.continuousAt i).comp (axisPoint_cont r).continuousAt

lemma eventually_axisPoint_mem_target (i : axisPoint r t ∈ c.c.target) :
    ∀ᶠ s in 𝓝 t, axisPoint r s ∈ c.c.target :=
  (axisPoint_cont r).continuousAt.eventually (c.c.open_target.mem_nhds i)

lemma axisPoint_mem_target (i : c.fits x) (h : x ∈ W.support) :
    axisPoint (level x) (time (c.c x)) ∈ c.c.target :=
  (c.chart_eq_axisPoint i h) ▸ c.c.mem_target i

private lemma diff (f : Manifold.SmoothChart RectangleModel RectangleModel) (i : x ∈ f.source) :
    HasFDerivAt f (f.tangent x) x := by
  rw [tangent, mfderiv_eq_fderiv]; exact (f.contMDiffOn.contDiffOn.differentiableOn (by simp) x i|>.differentiableAt (f.open_source.mem_nhds i)).hasFDerivAt

lemma hasDerivAt_draw (i : axisPoint r t ∈ c.c.target) :
    HasDerivAt (c.draw r) (c.c.symm.tangent (axisPoint r t) (timeInclusion 1)) t :=
  (diff _ (x := axisPoint r t) i).comp_hasDerivAt _ (axisPoint_deriv r t)

/-- Orientation transitions preserve increasing germs. At endpoints and also anywhere in support. -/
lemma transition_positive {t : ℝ} (i : axisPoint r t ∈ c.c.target) (g : d.fits (c.draw r t)) :
    ∀ᶠ s in 𝓝 t, (t < s → time (d.c (c.draw r t)) < time (d.c (c.draw r s))) ∧
      (s < t → time (d.c (c.draw r s)) < time (d.c (c.draw r t))) := by
  let y := c.draw r t; have j : c.fits y := c.draw_mem_source i
  let f := (d.c.tangent y).comp (c.c.symm.tangent (axisPoint r t))
  have a := (diff d.c g).comp_hasDerivAt _ (c.hasDerivAt_draw i)
  apply increases_of_pos_deriv (time.hasFDerivAt.comp_hasDerivAt _ a)
  change 0 < time (f _); suffices q : f.det = time (f (timeInclusion 1)) by
    rw [← q]; unfold f; rw [show (axisPoint r t) = _ from (c.chart_draw i).symm]
    rw [show ((d.c.tangent y).comp (c.c.symm.tangent (c.c y))).det = (d.c.tangent y).det * (c.c.symm.tangent _).det from LinearMap.det_comp _ _]; exact mul_pos (d.sign g) (Manifold.tangent_det_symm _ j ▸ inv_pos.mpr (c.sign j))
  let F := c.c.tangentIso j
  have w : W.frame y ≠ 0 := W.frame_ne.mpr (c.draw_mem_support i)
  have h (v : RectangleModel) : f (F v) = d.c.tangent y v := by
    unfold f F; rw [ContinuousLinearMap.comp_apply, ← c.chart_draw i]; exact congrArg _ (F.symm_apply_apply v)
  have n : perpendicular.comp f = perpendicular := DFunLike.ext _ _ (fun v => by
    obtain ⟨v, rfl⟩ := F.surjective v
    change perpendicular (f _) = _; rw [h]; exact DFunLike.congr_fun ((d.frames g (c.draw_mem_support i)).symm.trans (c.frames j (c.draw_mem_support i))) _)
  have b : level.comp f = level := DFunLike.ext _ _ (fun v => by
    obtain ⟨v, rfl⟩ := F.surjective v
    change level (f _) = _; rw [h]; exact DFunLike.congr_fun ((tangent_preserves_level d.toLevelChart g).trans (tangent_preserves_level c.toLevelChart j).symm) _)
  rw [BlockDeterminant.det_time_mul_normal _ b (DFunLike.congr_fun n (timeInclusion 1)), n,
      show (perpendicular.comp normalInclusion).det = 1 from LinearMap.det_id, mul_one]

variable {t : ℝ} (i : axisPoint r t ∈ c.c.target) (h : W.frame (c.draw r t) (timeInclusion 1) = 0)
include i h
lemma sign_time :
    (c.c.tangent (c.draw r t)).det = time (c.c.tangent (c.draw r t) (timeInclusion 1)) *
      normalDet W (c.draw r t) := by
  rw [c.frames (c.draw_mem_source i) (c.draw_mem_support i)] at h
  rw [BlockDeterminant.det_time_mul_normal _ (tangent_preserves_level c.toLevelChart
        (c.draw_mem_source i)) h, normalDet, c.frames (c.draw_mem_source i) (c.draw_mem_support i)]

lemma normalDet_ne : normalDet W (c.draw r t) ≠ 0 :=
  right_ne_zero_of_mul (c.sign_time i h ▸ (c.sign (c.draw_mem_source i)).ne')

private lemma sign_rev :
    normalDet W (c.draw r t) = (c.c.tangent (c.draw r t)).det *
      time (c.c.symm.tangent (axisPoint r t) (timeInclusion 1)) := by
  let g := c.c.tangentIso (c.draw_mem_source i)
  let y := c.draw r t; let k := time (c.c.tangent y (timeInclusion 1))
  have e : g (timeInclusion 1) = timeInclusion k :=
    Prod.ext (DFunLike.congr_fun (tangent_preserves_level c.toLevelChart (c.draw_mem_source i))
        (timeInclusion 1)) (Prod.ext rfl
    ((DFunLike.congr_fun (c.frames (c.draw_mem_source i) (c.draw_mem_support i)) (timeInclusion 1)).symm.trans h))
  let f := c.c.symm.tangent (axisPoint r t);
  have p : f (timeInclusion k) = timeInclusion 1 := by
    unfold f; rw [← e, show (axisPoint r t) = c.c y from (c.chart_draw i).symm]
    exact g.symm_apply_apply _
  have z : k * time (f (timeInclusion 1))=1 := calc
    _ = time (f (timeInclusion (k • (1:ℝ)))) := by rw [map_smul,map_smul,map_smul]; rfl
    _ = 1 := by rw [smul_eq_mul,mul_one,p]; rfl
  rw [c.sign_time i h]; change _ = k * _ * _
  rw [mul_comm k, mul_assoc, z, mul_one]

lemma advance (m : 0 < normalDet W (c.draw r t)) :
    ∀ᶠ s in 𝓝 t, (t < s→ time (c.draw r t) < time (c.draw r s)) ∧
      (s < t→ time (c.draw r s) < time (c.draw r t)) := by
  rw [c.sign_rev i h] at m
  exact increases_of_pos_deriv (time.hasFDerivAt.comp_hasDerivAt _ (c.hasDerivAt_draw i))
    (pos_of_mul_pos_right m (c.sign (c.draw_mem_source i)).le)

lemma retreat (m : normalDet W (c.draw r t) < 0) :
    ∀ᶠ s in 𝓝 t, (t < s→ time (c.draw r s) < time (c.draw r t)) ∧
      (s < t→ time (c.draw r t) < time (c.draw r s)) := by
  rw [c.sign_rev i h] at m
  have v : time (c.c.symm.tangent (axisPoint r t) (timeInclusion 1)) < 0 :=
    neg_of_mul_neg_right m (c.sign (c.draw_mem_source i)).le
  filter_upwards [increases_of_pos_deriv ((time.hasFDerivAt.comp_hasDerivAt _
          (c.hasDerivAt_draw i)).neg) (neg_pos.mpr v)] with y p
  exact ⟨fun q => neg_lt_neg_iff.mp (p.1 q), fun q => neg_lt_neg_iff.mp (p.2 q)⟩

end PositiveChart

end

end OAI.Geometry.Skein.DiskReading.LevelCurve.Orientation

/-! ## Positive charts on our meridian strands give an oriented `Topology.OrientedCurve.ArcCover` -/

namespace OAI.Geometry.Skein.DiskReading.LevelCurve.Orientation

open scoped _root_.Topology ContDiff _root_.Manifold Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {W : FramedSubmanifold RectangleModel RectangleModel 2} {r α β : ℝ}
variable (W r α β)

abbrev levelSet := W.support ∩ {x | level x = r ∧ time x ∈ Icc α β}

def sources := levelSet W r α β ∩ {x | (time x=α∧0<normalDet W x) ∨ (time x=β∧normalDet W x<0)}

def sinks := levelSet W r α β ∩ {x | (time x=α∧normalDet W x<0) ∨ (time x=β∧0<normalDet W x)}

structure RegularStrip (α β : ℝ) : Prop where
  lt : α < β
  compact : IsCompact (levelSet W r α β)
  regular : ∀ x ∈ levelSet W r α β, RegularAt W x
  caps : ∀ x ∈ levelSet W r α β, (time x = α ∨ time x = β) → W.frame x (timeInclusion 1) = 0

variable {W r α β} (f : RegularStrip W r α β)
namespace RegularStrip
variable {c d : PositiveChart W} {t : ℝ} {x}

lemma source_mem (h : x ∈ sources W r α β) : x ∈ levelSet W r α β := h.1

lemma sink_mem (h : x ∈ sinks W r α β) : x ∈ levelSet W r α β := h.1
include f
lemma advance_of_source (i : axisPoint r t ∈ c.c.target) (p : c.draw r t ∈ sources W r α β) :
    ∀ᶠ s in 𝓝 t, (c.draw r s ∈ levelSet W r α β) ↔ t ≤ s := by
  obtain ⟨k, p⟩ := p
  rcases p with ⟨q,p⟩|⟨q,p⟩
  · have d := c.advance i (f.caps _ k (.inl q)) p
    have e :=
      time.continuous.continuousAt.comp (c.continuousAt_draw i) |>.eventually
        (gt_mem_nhds (show _ from q.symm ▸ f.lt))
    filter_upwards [d, e, c.eventually_axisPoint_mem_target i] with s z e i
    rcases lt_trichotomy t s with a|a|a
    · refine iff_of_true ⟨c.draw_mem_support i, c.level_draw i, show α ≤ time (c.draw r s) from q ▸
          (z.1 a).le, (show _ < β from e).le⟩ a.le
    · subst s; exact iff_of_true k le_rfl
    exact iff_of_false (fun v => (show α ≤ time (c.draw r s) from v.2.2.1).not_gt (q ▸ z.2 a))
      a.not_ge
  · have d := c.retreat i (f.caps _ k (.inr q)) p
    have e :=
      time.continuous.continuousAt.comp (c.continuousAt_draw i) |>.eventually
        (lt_mem_nhds (show _ from q.symm ▸ f.lt))
    filter_upwards [d, e, c.eventually_axisPoint_mem_target i] with s z e i
    rcases lt_trichotomy t s with a|a|a
    · refine iff_of_true ⟨c.draw_mem_support i, c.level_draw i, (show α < _ from e).le,
          show time (c.draw r s) ≤ β from q ▸ (z.1 a).le⟩ a.le
    · subst s; exact iff_of_true k le_rfl
    exact iff_of_false (fun v => (show time (c.draw r s) ≤ β from v.2.2.2).not_gt (q ▸ z.2 a))
      a.not_ge

lemma retreat_of_sink (i : axisPoint r t ∈ c.c.target) (p : c.draw r t ∈ sinks W r α β) :
    ∀ᶠ s in 𝓝 t, (c.draw r s ∈ levelSet W r α β) ↔ s ≤ t := by
  obtain ⟨k, p⟩ := p
  rcases p with ⟨q,p⟩|⟨q,p⟩
  · have d := c.retreat i (f.caps _ k (.inl q)) p
    have e :=
      time.continuous.continuousAt.comp (c.continuousAt_draw i) |>.eventually
        (gt_mem_nhds (show _ from q.symm ▸ f.lt))
    filter_upwards [d, e, c.eventually_axisPoint_mem_target i] with s z e i
    rcases lt_trichotomy s t with a|a|a
    · refine iff_of_true ⟨c.draw_mem_support i, c.level_draw i, show α ≤ time (c.draw r s) from q ▸
          (z.2 a).le, (show _ < β from e).le⟩ a.le
    · subst s; exact iff_of_true k le_rfl
    exact iff_of_false (fun v => (show α ≤ time (c.draw r s) from v.2.2.1).not_gt (q ▸ z.1 a))
      a.not_ge
  · have d := c.advance i (f.caps _ k (.inr q)) p
    have e :=
      time.continuous.continuousAt.comp (c.continuousAt_draw i) |>.eventually
        (lt_mem_nhds (show _ from q.symm ▸ f.lt))
    filter_upwards [d, e, c.eventually_axisPoint_mem_target i] with s z e i
    rcases lt_trichotomy s t with a|a|a
    · refine iff_of_true ⟨c.draw_mem_support i, c.level_draw i, (show α < _ from e).le,
          show time (c.draw r s) ≤ β from q ▸ (z.2 a).le⟩ a.le
    · subst s; exact iff_of_true k le_rfl
    exact iff_of_false (fun v => (show time (c.draw r s) ≤ β from v.2.2.2).not_gt (q ▸ z.1 a))
      a.not_ge

lemma notEnd (i : axisPoint r t ∈ c.c.target) (p : c.draw r t ∈ levelSet W r α β)
    (g : c.draw r t ∉ sources W r α β) (u : c.draw r t ∉ sinks W r α β) :
    ∀ᶠ s in 𝓝 t, c.draw r s ∈ levelSet W r α β := by
  have e : time (c.draw r t) ∈ Ioo α β := by
    have j : time (c.draw r t) ≠ α ∧ time (c.draw r t) ≠ β := by
      constructor <;> intro q
      · rcases lt_or_gt_of_ne (c.normalDet_ne i (f.caps _ p (.inl q))) with v|v
        · exact u ⟨p, Or.inl ⟨q, v⟩⟩
        exact g ⟨p, Or.inl ⟨q, v⟩⟩
      rcases lt_or_gt_of_ne (c.normalDet_ne i (f.caps _ p (.inr q))) with v|v
      · exact g ⟨p, Or.inr ⟨q, v⟩⟩
      exact u ⟨p, Or.inr ⟨q, v⟩⟩
    exact ⟨lt_of_le_of_ne p.2.2.1 j.1.symm, lt_of_le_of_ne p.2.2.2 j.2⟩
  filter_upwards [(time.continuous.continuousAt.comp (c.continuousAt_draw i)).eventually
      (isOpen_Ioo.mem_nhds e), c.eventually_axisPoint_mem_target i] with y p j
  exact ⟨c.draw_mem_support j, c.level_draw j, Ioo_subset_Icc_self p⟩

omit f
-- Maps perfectly inside the chart, including inverse chart on witnesses.
lemma levelSet_near {A : RectangleModel → Prop} (i : axisPoint r t ∈ c.c.target)
    (p : ∀ᶠ s in 𝓝 t, c.draw r s ∈ levelSet W r α β → A (c.draw r s)) :
    ∀ᶠ x in 𝓝[levelSet W r α β] (c.draw r t), A x := by
  have z : time (c.c (c.draw r t)) = t := congrArg time (c.chart_draw i)
  have q :=
    (time.continuous.continuousAt.comp (c.c.continuousAt (c.draw_mem_source i))).eventually
      (show ∀ᶠ s in 𝓝 (time (c.c (c.draw r t))), _ from z.symm ▸ p)
  filter_upwards [mem_nhdsWithin_of_mem_nhds q, mem_nhdsWithin_of_mem_nhds
      (c.c.open_source.mem_nhds (c.draw_mem_source i)), self_mem_nhdsWithin] with x h u v
  have e : c.draw r (time (c.c x)) = x := v.2.1 ▸ c.draw_chart u v.1
  change _→_ at h; exact e ▸ h (e.symm ▸ v)

abbrev StripArc (W : FramedSubmanifold RectangleModel RectangleModel 2) (r α β : ℝ) :=
  Topology.OrientedCurve.Arc (levelSet W r α β) (sources W r α β) (sinks W r α β)

def Parametrizes (c : PositiveChart W) (s : StripArc W r α β) :=
  s.strand = c.draw r ∧ MapsTo (axisPoint r) (Icc s.lo s.hi) c.c.target

variable (c)

include f in
def clip {a b : ℝ} (j : a < b) (g : MapsTo (axisPoint r) (Icc a b) c.c.target)
    (k : MapsTo (c.draw r) (Icc a b) (levelSet W r α β)) :
    StripArc W r α β where
  lo := a
  hi := b
  lt := j
  strand := c.draw r
  stays := k
  continuousOn _ t := (c.continuousAt_draw (g t)).continuousWithinAt
  inj := fun _ i _ t p => congrArg time ((c.chart_draw (g i)).symm.trans ((congrArg c.c p).trans (c.chart_draw (g t))))
  openSubarc_mem_nhds v t w := levelSet_near (g (Icc_subset_Icc v t (Ioo_subset_Icc_self w)))
    ((isOpen_Ioo.eventually_mem w).mono fun s h _ => mem_image_of_mem _ h)
  avoids_sinks {s} u n := by
    obtain ⟨z, w, d⟩ :=
      Eventually.exists (inter_mem (mem_nhdsWithin_of_mem_nhds (f.retreat_of_sink
              (g (Ico_subset_Icc_self u)) n)) (Ioo_mem_nhdsGT u.2))
    exact d.1.not_ge (w.1 (k (show z ∈ Icc a b from ⟨u.1.trans d.1.le, d.2.le⟩)))
  avoids_sources {s} u n := by
    obtain ⟨z, w, d⟩ :=
      Eventually.exists (inter_mem (mem_nhdsWithin_of_mem_nhds (f.advance_of_source
              (g (Ioc_subset_Icc_self u)) n)) (Ioo_mem_nhdsLT u.1))
    exact d.2.not_ge (w.1 (k (show z ∈ Icc a b from ⟨d.1.le, d.2.le.trans u.2⟩)))

variable {c}
include f

omit f in
private lemma exists_interval {A : ℝ→Prop} {t : ℝ} (p : ∀ᶠ s in 𝓝 t, A s) :
    ∃ a b, t ∈ Ioo a b ∧ ∀ s ∈ Icc a b, A s := by
  obtain ⟨a, b, h, g⟩ := mem_nhds_iff_exists_Ioo_subset.mp p
  obtain ⟨c, i, v⟩ := exists_between h.1; obtain ⟨d, j, w⟩ := exists_between h.2
  exact ⟨c, d, ⟨v, j⟩, fun s u => g ⟨lt_of_lt_of_le i u.1, lt_of_le_of_lt u.2 w⟩⟩

lemma exists_chartArc {x : RectangleModel} (p : x ∈ levelSet W r α β) :
    ∃ s : StripArc W r α β, (∃ c, Parametrizes c s) ∧ s.covers ∈ 𝓝[levelSet W r α β] x := by
  obtain ⟨c, i⟩ := exists_positiveChart p.1 (f.regular _ p)
  have t := c.axisPoint_mem_target i p.1; have v := c.draw_chart i p.1;
  let z := time (c.c x)
  change axisPoint _ z ∈ _ at t; change c.draw _ z = x at v
  rw [show level x = r from p.2.1] at t v
  by_cases g : x ∈ sources W r α β
  · have k := f.advance_of_source t (v.symm ▸ g); obtain ⟨a, b, e, j⟩ := exists_interval ((c.eventually_axisPoint_mem_target t).and k)
    let s :=
      f.clip c e.2 (fun y u => (j y ⟨le_trans e.1.le u.1, u.2⟩).1)
        (fun y u => (j y ⟨le_trans e.1.le u.1, u.2⟩).2.2 u.1)
    refine ⟨s, ⟨c, rfl, ?_⟩, ?_⟩
    · exact fun y u => (j y ⟨le_trans e.1.le u.1, u.2⟩).1
    rw [← v]
    apply levelSet_near t
    filter_upwards [k, isOpen_Ioo.mem_nhds e] with w m i p
    rcases (m.mp p).lt_or_eq with q|q
    · exact Or.inl ⟨w, ⟨q, i.2⟩, rfl⟩
    exact Or.inr (Or.inl ⟨(congrArg (c.draw r) q) ▸ v.symm ▸ g, show c.draw r w =
          c.draw r z from congrArg _ q.symm⟩)
  by_cases u : x ∈ sinks W r α β
  · have k := f.retreat_of_sink t (v.symm ▸ u); obtain ⟨a, b, e, j⟩ := exists_interval ((c.eventually_axisPoint_mem_target t).and k)
    let s :=
      f.clip c e.1 (fun y u => (j y ⟨u.1, le_trans u.2 e.2.le⟩).1)
        (fun y u => (j y ⟨u.1, le_trans u.2 e.2.le⟩).2.2 u.2)
    refine ⟨s, ⟨c, rfl, ?_⟩, ?_⟩
    · exact fun y u => (j y ⟨u.1, le_trans u.2 e.2.le⟩).1
    rw [← v]; apply levelSet_near t
    filter_upwards [k, isOpen_Ioo.mem_nhds e] with w m i p
    rcases (m.mp p).lt_or_eq with q|q
    · exact Or.inl ⟨w, ⟨i.1, q⟩, rfl⟩
    exact Or.inr (Or.inr ⟨(congrArg (c.draw r) q).symm ▸ v.symm ▸ u, show c.draw r w =
          c.draw r z from congrArg _ q⟩)
  obtain ⟨a, b, e, j⟩ :=
    exists_interval ((c.eventually_axisPoint_mem_target t).and (f.notEnd t (v.symm ▸ p) (v.symm ▸ g)
          (v.symm ▸ u)))
  let s := f.clip c (lt_trans e.1 e.2) (fun t p => (j t p).1) (fun t p => (j t p).2)
  refine ⟨s, ⟨c, rfl, fun t p => (j t p).1⟩, v ▸ mem_of_superset (s.openArc_mem_nhds z e)
      subset_union_left⟩

omit f
lemma transition_increases {p} {d : PositiveChart W} (i : axisPoint r t ∈ c.c.target)
    (g : axisPoint r p ∈ d.c.target)
    (h : c.draw r t = d.draw r p) :
    ∀ᶠ x in 𝓝 t, (t < x → p < time (d.c (c.draw r x))) ∧
      (x < t → time (d.c (c.draw r x)) < p) ∧ d.draw r (time (d.c (c.draw r x))) = c.draw r x := by
  have j := h.symm ▸ d.draw_mem_source g
  have k : time (d.c (c.draw r t))=p := by rw [h,d.chart_draw g]; rfl
  filter_upwards [c.transition_positive d i j, c.eventually_axisPoint_mem_target i,
      (c.continuousAt_draw i).eventually (d.c.open_source.mem_nhds j)] with x e t g
  rw [k] at e; have h := d.draw_chart g (c.draw_mem_support t); rw [c.level_draw t] at h; exact ⟨e.1, e.2, h⟩

lemma meet_left (a b : StripArc W r α β) (p : Parametrizes c a) (u : Parametrizes d b)
    (h : a.startPoint = b.startPoint) :
    (a.openArc ∩ b.openArc).Nonempty := by
  have i := p.2 (left_mem_Icc.mpr a.lt.le); have k := u.2 (left_mem_Icc.mpr b.lt.le)
  have c' : c.draw r a.lo=d.draw r b.lo := by rw [← p.1,← u.1]; exact h
  have m : ∀ᶠ x in 𝓝[>] a.lo, c.draw r x ∈ a.openArc ∩ b.openArc := by
    let f := fun x => time (d.c (c.draw r x))
    have v : ContinuousAt f a.lo := time.continuous.continuousAt.comp ((d.c.continuousAt (c'.symm ▸ d.draw_mem_source k)).comp (c.continuousAt_draw i)); have d' : f a.lo=b.lo := by unfold f; rw [c',d.chart_draw k]; rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (v.eventually
          (gt_mem_nhds (show f a.lo < b.hi from lt_of_eq_of_lt d' b.lt))), Ioo_mem_nhdsGT a.lt,
      mem_nhdsWithin_of_mem_nhds (transition_increases i k c')] with x m g w
    unfold Topology.OrientedCurve.Arc.openArc; rw [p.1, u.1]; exact ⟨mem_image_of_mem _ g, f x, ⟨w.1 g.1, m⟩, w.2.2⟩
  obtain ⟨x, i⟩ := m.exists; exact ⟨_, i⟩

lemma meet_right (a b : StripArc W r α β) (p : Parametrizes c a) (u : Parametrizes d b)
    (h : a.endPoint = b.endPoint) :
    (a.openArc ∩ b.openArc).Nonempty := by
  have i := p.2 (right_mem_Icc.mpr a.lt.le); have k := u.2 (right_mem_Icc.mpr b.lt.le)
  have c' : c.draw r a.hi=d.draw r b.hi := by rw [← p.1,← u.1]; exact h
  have m : ∀ᶠ x in 𝓝[<] a.hi, c.draw r x ∈ a.openArc ∩ b.openArc := by
    let f := fun x => time (d.c (c.draw r x))
    have v : ContinuousAt f a.hi := time.continuous.continuousAt.comp ((d.c.continuousAt (c'.symm ▸ d.draw_mem_source k)).comp (c.continuousAt_draw i)); have d' : f a.hi=b.hi := by unfold f; rw [c',d.chart_draw k]; rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (v.eventually
          (lt_mem_nhds (show b.lo < f a.hi from lt_of_lt_of_eq b.lt d'.symm))), Ioo_mem_nhdsLT a.lt,
      mem_nhdsWithin_of_mem_nhds (transition_increases i k c')] with x m g w
    unfold Topology.OrientedCurve.Arc.openArc; rw [p.1, u.1]; exact ⟨mem_image_of_mem _ g, f x, ⟨m, w.2.1 g.2⟩, w.2.2⟩
  obtain ⟨x, i⟩ := m.exists; exact ⟨_, i⟩

def arcCover : Topology.OrientedCurve.ArcCover RectangleModel where
  K := levelSet W r α β
  sources := sources W r α β
  sinks := sinks W r α β
  compact := f.compact
  sources_subset _ := source_mem
  sinks_subset _ := sink_mem
  arcs := {a | ∃ c, Parametrizes c a}
  truncate p _ _ i j t := by obtain ⟨c,q⟩ := p; exact ⟨c,q.1,q.2.mono_left (Icc_subset_Icc i j)⟩
  covers _ p := f.exists_chartArc p
  overlap_of_same_start p q := by obtain ⟨c,p⟩ := p; obtain ⟨d,q⟩ := q; exact meet_left _ _ p q
  overlap_of_same_end p q := by obtain ⟨c,p⟩ := p; obtain ⟨d,q⟩ := q; exact meet_right _ _ p q

end RegularStrip

end

end OAI.Geometry.Skein.DiskReading.LevelCurve.Orientation
