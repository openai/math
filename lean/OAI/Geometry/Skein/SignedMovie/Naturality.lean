import OAI.Geometry.Skein.SignedMovie.CollaredExtension
import OAI.Geometry.Skein.SignedMovie.LinkPresentation

/-!
Interpolate near the boundary to obtain collared changes of coordinates. The maps on labels respect
composition and reparametrization of drawings.
-/

/-! Interpolate g to the radius-preserving angular map, sampling on the *inside*. -/

namespace OAI.Geometry.Skein.SignedMovie.InnerCollar

open scoped ContDiff _root_.Topology Classical
open Set Filter
noncomputable section

open Projection Projection.RadialExtension

variable {g ϑ : AmbientHomeomorph} {η : ℝ → ℝ} {ε : ℝ} {x : SpaceTime}

theorem reflect (w : LogCutoff η ε) : LogCutoff (fun t => η (-t)) ε where
  diff := w.diff.comp (contDiff_id.neg)
  range t := w.range (-t)
  weighted_deriv_bound t := by
    have d := ((w.diff.differentiable (by simp) _).hasDerivAt.comp t (hasDerivAt_id' t).neg).deriv
    rw [show (fun q => η (-q)) = (η ∘ (-(fun (q : ℝ) => q))) from rfl, d]
    simpa using w.weighted_deriv_bound (-t)

theorem radius_mem (w : LogCutoff η ε) (y : euclideanRadius x ≤ 1) :
    targetRadius η x ∈ Icc (euclideanRadius x) 1 := by
  have h : gap x ≤ 0 := sub_nonpos.mpr y
  constructor
  · have i := mul_le_mul_of_nonpos_right (w.range (gap x)).2 h
    unfold targetRadius;rw [gap] at *;linarith
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (w.range _).1 h)

lemma locallyInvertible_inside(n : CompatibleExtension g ϑ) (p : InvertibleAnnulus g ε)
    (w : LogCutoff η ε)
   (y : euclideanRadius x ≤ 1)(j:-gap x ≤ ε) :
   LocallyInvertible (extendedMap g η) x := by
 let s := targetRadius η x
 have i := radius_mem w y
 have m:0<euclideanRadius x:=by rw [gap] at *; linarith [p.span.2]
 have e : 0 < s := m.trans_le i.1
 have u := euclideanRadius.nz m
 have a := smoothNear_interpolation n u e
 have b := smoothNear_targetRadius x u w
 have D : SmoothNear (extendedMap g η) x :=
    ((((continuousAt_id.prodMk (b.self_of_nhds.continuousAt)).eventually a).and b)).mono fun z h => h.1.comp (f := fun u => (u, targetRadius η u)) z
       (contDiffAt_id.prodMk h.2)
 let t := gap x
 let d := η t + t* deriv η t
 have L : HasDerivAt (fun r => 1+η (r-1) * (r-1)) d (euclideanRadius x) := by
    let z := (hasDerivAt_id' (euclideanRadius x)).sub_const (1 : ℝ)
    convert ((((w.diff.differentiable (by simp) _).hasDerivAt.comp (euclideanRadius x) z).mul z).const_add 1) using 1 <;> try rfl
    dsimp [d, t, gap]; ring
 have M : HasFDerivAt (targetRadius η) (d • fderiv ℝ euclideanRadius x) x := by
    convert L.hasFDerivAt.comp x ((euclideanRadius.smooth u).self_of_nhds.differentiableAt (by simp)).hasFDerivAt using 1 <;> try rfl
    apply ContinuousLinearMap.ext; intro v
    simp; ring
 have G : HasFDerivAt (extendedMap g η) (jet g x s d) x :=
    (a.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp x ((hasFDerivAt_id _).prodMk M)
 rw [gap] at j
 exact ⟨D, G.fderiv.symm ▸ p.rank x s (η t) (t * deriv η t)
   (by rwa[abs_of_nonpos (sub_nonpos.mpr y)])
   (by rw [abs_of_nonpos (sub_nonpos.mpr i.2)]; exact (neg_le_neg (sub_le_sub_right i.1 _)).trans j)
   (w.range t) (w.weighted_deriv_bound t)⟩

variable {U V : FramedSurface} {r : ℝ}

lemma agrees_on_annulus (hr : 0 < r) (n : CompatibleExtension g ϑ) (u : HomogeneousSurface U)
    (v : HomogeneousSurface V)
    (b : ∀x, euclideanRadius x ∈ Icc r 1→PullsBackAt U V g x)
    (w : LogCutoff η ε){x}(y : euclideanRadius x ∈ Icc r 1) :
    (U.pullback (extendedMap g η)).AgreeAt V x := by
  let f := fun x => targetRadius η x /euclideanRadius x
  let h := fun x => euclideanRadius x/targetRadius η x
  let a := fun x => f x • x
  let l := fun x => g (a x)
  have p := radius_mem w y.2; have e := hr.trans_le y.1
  have d := e.trans_le p.1
  have m := (smoothNear_targetRadius _ (euclideanRadius.nz e) w).self_of_nhds
  have t := (euclideanRadius.smooth (euclideanRadius.nz e)).self_of_nhds
  have D := (m.div t e.ne').differentiableAt (by simp)
  have E := (t.div m d.ne').differentiableAt (by simp)
  have z := D.smul (differentiableAt_id (𝕜 := ℝ) (x := x))
  let G := n.smoothInvertible.locallyInvertible (a x)
  have o : euclideanRadius (a x) = targetRadius η x := by
     unfold a f
     rw[euclideanRadius.smul_of_nonneg (div_pos d e).le, div_mul_cancel₀ _ e.ne']
  have j : (U.pullback l).AgreeAt (V.pullback a) x :=
     ((FramedSurface.AgreeAt.comp _ G.differentiableAt z).symm.trans
         (((b _ (o.symm ▸ ⟨y.1.trans p.1, p.2⟩)).agrees_pullback u.zeroOffSupport v.zeroOffSupport).etch EventuallyEq.rfl))

  exact (u.pullback_scale (G.differentiableAt.comp x z) E (div_pos e d)).trans
      (j.trans <| (v.pullback_scale differentiableAt_id D (div_pos d e)).trans
         (by rw[show V.pullback id=V from FramedSurface.pullback_id _];exact FramedSurface.AgreeAt.refl ..))

/-- Cones indicated over the collar annulus, not below r. -/
theorem exists_smooth_extension (n : CompatibleExtension g ϑ)
    {t : ℝ} (hr : r ∈ Ioo 0 1) (ht : 0 < t) (u : HomogeneousSurface U) (v : HomogeneousSurface V)
    (b : ∀ x, euclideanRadius x ∈ Icc r 1 → PullsBackAt U V g x)
    (far : ∀ x, euclideanRadius x ∈ Icc r 1 → t ≤ euclideanRadius (g x)) :
    ∃ f : AmbientHomeomorph, SmoothInvertible f ∧ LocallyInvertible.pos f 0 ∧
      (∀ x, euclideanRadius x ≤ r → (f : SpaceTime → SpaceTime) =ᶠ[𝓝 x] g) ∧
      (∀ x, 1 ≤ euclideanRadius x → (f : SpaceTime → SpaceTime) =ᶠ[𝓝 x] ϑ) ∧
      (∀ x, euclideanRadius x ∈ Icc r 1 → PullsBackAt U V f x ∧ r*t ≤ euclideanRadius (f x)) := by
  obtain ⟨i, j, k⟩ := exists_invertible_annulus n
  obtain ⟨a, h, e⟩ := exists_between (lt_min j.1 (sub_pos.mpr hr.2))
  obtain ⟨η, w, hη, d, hd, cut⟩ := LogCutoff.make h j.1
  let η₁ := fun s => η (-s)
  let l := fun x => if x = 0 then g x else extendedMap g η₁ x
  obtain ⟨m, m'⟩ := lt_min_iff.mp e
  have same (x) (o : a < 1 - euclideanRadius x) : l =ᶠ[𝓝 x] g := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.sub euclideanRadius.continuous)).eventually_mem o] with y hy
    dsimp only [l]; split
    next => rfl
    next g =>
      apply extendedMap_active g
      unfold gap η₁
      rw [neg_sub];exact hη _ hy.le
  have low (x) (o : euclideanRadius x ≤ r) : l =ᶠ[𝓝 x] g :=
    same x (m'.trans_le (sub_le_sub_left o _))
  have high (x) (o : 1 ≤ euclideanRadius x) : l =ᶠ[𝓝 x] ϑ := by
    filter_upwards [(isOpen_lt (continuous_const.sub euclideanRadius.continuous)
      continuous_const).eventually_mem ((sub_nonpos.mpr o).trans_lt hd),
      isOpen_ne.eventually_mem (euclideanRadius.nz (one_pos.trans_le o))] with y hy hz
    dsimp only [l]; rw [ite_eq_right hz]
    apply extendedMap_idle n
    unfold gap η₁
    rw [neg_sub];exact cut _ hy.le

  have nz {x : SpaceTime} (z : x ≠ 0) : l =ᶠ[𝓝 x] extendedMap g η₁ :=
    (isOpen_ne.eventually_mem z).mono fun _ s => ite_eq_right s
  have nim (x) : LocallyInvertible l x := by
    rcases le_or_gt 1 (euclideanRadius x) with y|y
    · exact (n.angle.locallyInvertible _ (euclideanRadius.nz (one_pos.trans_le y))).congr (high _ y)
    rcases le_or_gt (1-euclideanRadius x) i with z|z
    · have j' : 0<euclideanRadius x := by linarith [j.2]
      exact (locallyInvertible_inside n ⟨j, k⟩ (reflect w) y.le
        (by unfold gap; linarith)).congr (nz (euclideanRadius.nz j'))
    exact (n.smoothInvertible.locallyInvertible _).congr (same _ (m.trans z))

  obtain ⟨f, E⟩ := LocalHomeomorphisms.global_homeomorph (g := ϑ) (fun _ => .make (nim _))
    ((euclideanRadius.tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono
      fun x i => (high x i).self_of_nhds)

  have r₀ : LocallyInvertible.pos l 0 := by
    rw [LocallyInvertible.pos, (low 0 (euclideanRadius.zero.le.trans hr.1.le)).fderiv_eq]
    exact n.positive_det

  refine ⟨f, LocallyInvertible.smoothInvertible (E ▸ nim), E ▸ r₀, E ▸ low, E ▸ high, ?_⟩
  rw [← E]
  intro x hx
  have y := radius_mem (reflect w) hx.2
  have w0 := hr.1.trans_le hx.1
  have xx := euclideanRadius.nz w0
  constructor
  · exact (PullsBackAt.make ((nim x).congr (nz xx).symm)
      (agrees_on_annulus hr.1 n u v b (reflect w) hx)).resp (nz xx)
  rw [(nz xx).self_of_nhds, extendedMap, interpolateRadius]
  have q : 0 < targetRadius η₁ x := w0.trans_le y.1
  have hg := far ((targetRadius η₁ x / euclideanRadius x) • x) (by
    rw [euclideanRadius.smul_of_nonneg (div_pos q w0).le, div_mul_cancel₀ _ w0.ne']
    exact ⟨hx.1.trans y.1, y.2⟩)
  rw [euclideanRadius.smul_of_nonneg (div_pos w0 q).le]
  exact mul_le_mul
    ((le_div_iff₀ q).mpr ((mul_le_of_le_one_right hr.1.le y.2).trans hx.1))
    hg ht.le (div_pos w0 q).le

end

end OAI.Geometry.Skein.SignedMovie.InnerCollar

namespace OAI.Geometry.Skein.SignedMovie

open Skein Function Set Filter Manifold.PartialDiffeomorph
open DiskReading BallOperations
open scoped ContDiff _root_.Manifold _root_.Topology
noncomputable section

namespace AmbientExtension
open Projection Projection.BallEvaluation

variable (f : Projection.AmbientHomeomorph) (w : SmoothInvertible f) (i : LocallyInvertible.pos f 0)

def diffeomorph (f : Projection.AmbientHomeomorph) (w : SmoothInvertible f) :
    AmbientSpace ≃ₘ⟮𝓡 4, 𝓡 4⟯ AmbientSpace where
  toEquiv := euclideanEquiv.symm.toEquiv.trans (f.toEquiv.trans euclideanEquiv.toEquiv)
  contMDiff_toFun := contMDiff_iff_contDiff.mpr
    (euclideanEquiv.contDiff.comp (w.smooth.comp euclideanEquiv.symm.contDiff))
  contMDiff_invFun := contMDiff_iff_contDiff.mpr
    (euclideanEquiv.contDiff.comp ((LocallyInvertible.smoothInvertible (f := f.symm) fun _ => (w.locallyInvertible _).inverse_at).smooth.comp euclideanEquiv.symm.contDiff))

abbrev partialDiffeomorph := (diffeomorph f w).toPartialDiffeomorph

theorem inCoords_partialDiffeomorph :
    BallEvaluation.coordinateMap (partialDiffeomorph f w) = f := by
  funext x
  change euclideanEquiv.symm (euclideanEquiv (f (euclideanEquiv.symm (euclideanEquiv x)))) = _
  simp

def chart (f : Projection.AmbientHomeomorph) (w : SmoothInvertible f)
    (i : LocallyInvertible.pos f 0) :
    BallChart where
  chart := partialDiffeomorph f w
  disk_subset_source _ _ := trivial
  preserves_orientation := by
    rw [ℬ.chart_preservesOrientation_iff]
    rintro x _
    obtain ⟨x, rfl⟩ := euclideanEquiv.surjective x
    have h : LocallyInvertible.pos (BallEvaluation.coordinateMap (partialDiffeomorph f w)) x :=
      (inCoords_partialDiffeomorph f w).symm ▸ w.pos i _
    rw [LocallyInvertible.pos, derivative_coordinateMap _ (by trivial)] at h
    exact (h.trans_eq (((partialDiffeomorph f w).tangent (euclideanEquiv x)).toLinearMap.det_conj
      euclideanEquiv.symm.toLinearEquiv))

theorem chart_apply (z : SpaceTime) :
    (AmbientExtension.chart f w i).chart (euclideanEquiv z) = euclideanEquiv (f z) :=
  congrArg euclideanEquiv (congrArg f (euclideanEquiv.symm_apply_apply _))

theorem frame_pullback {u : BallEvaluation.Iso} {S T : BallEvaluation.FramedSheet}
    {x : SpaceTime} (q : euclideanEquiv x ∈ u.source)
    (e : PullsBackAt (coordinateSurface S) (coordinateSurface T) (BallEvaluation.coordinateMap u)
        x) :
    (S.frame (u (euclideanEquiv x))).comp (u.tangent (euclideanEquiv x)) =
      T.frame (euclideanEquiv x) := by
  have j :=
    (e.agrees_pullback (zeroOffSupport_coordinateSurface S) (zeroOffSupport_coordinateSurface T)).2
  unfold FramedSurface.pullback coordinateSurface at j
  dsimp only at j
  rw [derivative_coordinateMap _ q] at j
  ext z : 1
  obtain ⟨w, rfl⟩ := euclideanEquiv.surjective z
  apply planeEquiv.symm.injective
  have r : euclideanEquiv (BallEvaluation.coordinateMap u x) = u (euclideanEquiv x) :=
    euclideanEquiv.apply_symm_apply _
  rw [r] at j
  have k := DFunLike.congr_fun j w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    euclideanEquiv.apply_symm_apply] at k
  exact k

variable {g : SphereDiffeomorph}

def collaredExtension (f : Projection.AmbientHomeomorph) (w : SmoothInvertible f)
    (i : LocallyInvertible.pos f 0)
    (h : ∀ x, 1 ≤ euclideanRadius x → (f : SpaceTime → SpaceTime) =ᶠ[𝓝 x] RadialLift.ambientMap g) :
      CollaredExtension g where
  chart := AmbientExtension.chart f w i
  mem_source _ := trivial
  mem_target _ := trivial
  agrees_radially y hy := by
    obtain ⟨x, rfl⟩ := euclideanEquiv.surjective y
    have e : 1 ≤ euclideanRadius x := le_of_not_gt (fun j => hy ((mem_disk_iff _).mpr j))
    have v :
        (f : SpaceTime→SpaceTime) =ᶠ[𝓝 (euclideanEquiv.symm (euclideanEquiv x))]
          RadialLift.coordinateMap g := by
      rw [euclideanEquiv.symm_apply_apply, ←(RadialLift.ambientMap_spec _).1]
      exact h x e
    exact (euclideanEquiv.symm.continuous.continuousAt.eventually v).mono fun z y => by
      change euclideanEquiv (f (euclideanEquiv.symm z)) = _
      change f (euclideanEquiv.symm z) = euclideanEquiv.symm (RadialLift.euclideanMap g
          (euclideanEquiv (euclideanEquiv.symm z))) at y
      rw [y, euclideanEquiv.apply_symm_apply, euclideanEquiv.apply_symm_apply]
  extends_boundary := by
    let B := AmbientExtension.chart f w i
    let e := diffeomorph f w
    have b (x) (k : 1 ≤ euclideanRadius x ∨ 1 ≤ euclideanRadius (f x)) :
        euclideanRadius x = euclideanRadius (f x) := by
      rcases k with p|p
      · rw [(h x p).self_of_nhds, (RadialLift.ambientMap_spec g).2.radius]
      let y := (RadialLift.ambientMap g).symm (f x)
      have j := (RadialLift.ambientMap_spec g).2.inv.radius (f x)
      have k := h y (p.trans_eq j.symm)
      have l := f.injective (k.self_of_nhds.trans ((RadialLift.ambientMap g).apply_symm_apply _))
      exact (congrArg euclideanRadius l).symm.trans j
    have c (y : AmbientSpace) (k : 1 ≤ ‖y‖ ∨ 1 ≤ ‖e y‖) : ‖y‖ = ‖e y‖ := by
      obtain ⟨x, rfl⟩ := euclideanEquiv.surjective y
      rw [show e (euclideanEquiv x) = _ from chart_apply f w i x] at *
      exact b x k
    have ext {s} (p : ∀ y, y ∈ s ↔ e y ∈ s) :
        e '' s = s :=
      Subset.antisymm
        (by rintro _ ⟨y, j, rfl⟩;exact (p y).mp j)
        (by intro z k; obtain ⟨y, rfl⟩ := e.surjective z; exact ⟨_, (p _).mpr k, rfl⟩)
    constructor
    · apply ext; intro y
      simp only [closedDisk, Metric.mem_closedBall, dist_zero_right]
      by_cases a : 1 ≤ ‖y‖ ∨ 1 ≤ ‖e y‖
      · rw [c _ a]
      push Not at a
      exact iff_of_true a.1.le a.2.le
    · apply ext; intro y
      simp only [disk, Metric.mem_ball, dist_zero_right]
      by_cases a : 1 ≤ ‖y‖ ∨ 1 ≤ ‖e y‖
      · rw [c _ a]
      push Not at a
      exact iff_of_true a.1 a.2
    intro y
    obtain ⟨x, a⟩ := euclideanEquiv.surjective y.val
    have j : euclideanRadius x = 1 := by rw [euclideanRadius,a]; simp
    have k : RadialCoordinates.direction (euclideanEquiv x) = y :=
      Subtype.ext ((RadialLift.on_unitSphere g x j).2.trans a)
    rw [← k, show ((RadialCoordinates.direction (euclideanEquiv x)) : AmbientSpace) =
        _ from (RadialLift.on_unitSphere g x j).2,
      chart_apply, (h _ j.ge).self_of_nhds]
    exact (RadialLift.on_unitSphere g x j).1

end AmbientExtension

end

end OAI.Geometry.Skein.SignedMovie

namespace OAI.Geometry.Skein.SignedMovie

open Skein Function Set Filter Manifold.PartialDiffeomorph
open DiskReading BallOperations
open scoped _root_.Manifold _root_.Topology
noncomputable section

namespace CollarExtension
open Projection Projection.BallEvaluation

variable {c : BallChart} {g : SphereDiffeomorph}

theorem exists_radial_gluing (h : BallChart.Extends c g) :
    ∃ F : Projection.AmbientHomeomorph, RadialExtension.CompatibleExtension F
      (RadialLift.ambientMap g) ∧
      ∀ x, euclideanRadius x ≤ 1 → (F : SpaceTime → SpaceTime) =ᶠ[𝓝 x] BallEvaluation.coordinateMap
        c.chart := by
  have i : ∀ x ∈ euclideanRadius.closedBall 1, euclideanEquiv x ∈ c.chart.source :=
    fun _ y => c.disk_subset_source ((mem_closedDisk_iff _).mpr y)
  obtain ⟨F, t, e⟩ :=
    MatrixPaths.extends_near_compact (show (0 : SpaceTime) ∈
        euclideanRadius.closedBall 1 from euclideanRadius.zero.le.trans zero_le_one)
    (euclideanRadius.compact_closedBall 1) (euclideanRadius.convex 1)
    (fun x b => locallyInvertible_coordinateMap c.chart (i _ b))
    (positive_coordinateMap _ c.preserves_orientation (i 0 (euclideanRadius.zero.le.trans zero_le_one)))
    (fun _ hx _ hy k => euclideanEquiv.injective
      (c.chart.injOn_source (i _ hx) (i _ hy) (euclideanEquiv.symm.injective k)))
  refine ⟨F, ⟨(RadialLift.ambientMap_spec _).2, t.toSmoothInvertible, t.pos _, fun x y => ?_,
        fun x y => ?_⟩,
    eventually_nhdsSet_iff.mp e⟩
  · have u : F x = _ := (eventually_nhdsSet_iff.mp e x y.le).self_of_nhds
    obtain ⟨r, s⟩ := RadialLift.on_unitSphere g _ y
    rw [u]
    exact euclideanEquiv.injective ((euclideanEquiv.apply_symm_apply _).trans
      ((congrArg c.chart s.symm).trans ((h.restriction _).trans r.symm)))
  apply le_of_not_gt
  intro z
  have v := (mem_disk_iff _).mpr z
  rw [←h.inside] at v
  obtain ⟨a, a₀, ea⟩ := v
  obtain ⟨b, rfl⟩ := euclideanEquiv.surjective a
  have k := (mem_disk_iff _).mp a₀
  rw [F.injective ((eventually_nhdsSet_iff.mp e b k.le).self_of_nhds.trans
    ((congrArg euclideanEquiv.symm ea).trans (euclideanEquiv.symm_apply_apply _)))] at k
  exact y.not_gt k

/-- Uniform collar bound (within). -/
theorem exists_inner_radius {q : SpaceTime → Prop} {m : ℝ} (r : m < 1)
    (p : ∀ x, euclideanRadius x = 1 → ∀ᶠ y in 𝓝 x, q y) :
    ∃ b ∈ Ioo m 1, 0 < b ∧ ∀ x, euclideanRadius x ∈ Icc b 1 → q x := by
  have k : IsCompact {x | euclideanRadius x = (1:ℝ)} :=
    (euclideanRadius.compact_closedBall 1).of_isClosed_subset (isClosed_eq euclideanRadius.continuous continuous_const)
      (fun _ h => h.le)
  have t : ∀ᶠ a in 𝓝 (1:ℝ), ∀ x ∈ {x | euclideanRadius x = 1}, q (a • x) :=
    UpperCompactAt.near_uniform k fun x h =>
      (continuousAt_fst.smul continuousAt_snd).eventually
      (show ∀ᶠ y in 𝓝 ((1 : ℝ) • x), q y by rw [one_smul]; exact p _ h)
  obtain ⟨e, v, i⟩ := Metric.mem_nhds_iff.mp t
  obtain ⟨b, w, d⟩ := exists_between
    (max_lt (max_lt r (sub_lt_self 1 v)) zero_lt_one)
  obtain ⟨⟨a, c⟩, h⟩ := show (m < b ∧ 1-e < b) ∧ 0 < b from
    ⟨max_lt_iff.mp (max_lt_iff.mp w).1, (max_lt_iff.mp w).2⟩
  refine ⟨b, ⟨a, d⟩, h, ?_⟩
  intro x u
  have z := h.trans_le u.1
  nth_rw 1 [← show (euclideanRadius x) • (euclideanRadius x)⁻¹ • x = x from smul_inv_smul₀ z.ne' x]
  exact i (show euclideanRadius x ∈ Metric.ball 1 e by
    rw [Metric.mem_ball, Real.dist_eq]
    have := u.1; have := u.2
    exact abs_lt.mpr ⟨by linarith [u.1],by linarith [u.2]⟩) _
    (show euclideanRadius _ = _ from by rw [euclideanRadius.smul_of_nonneg (inv_pos.mpr z).le, inv_mul_cancel₀ z.ne'])

variable {K L : FramedLink} {n : ℕ} {l v : Fin n → FramedLink}
    {d : BallDiagram l K} {e : BallDiagram v L}
    {a : LinkEquiv K L} {aa : ∀ i, LinkEquiv (l i) (v i)}

private def MatchesCone (d : BallDiagram l K) (x : AmbientSpace) :=
  d.surface.frame x = K.cone.frame x ∧ ∀ i, x ∉ (d.ball i).body

private theorem eventually_matchesCone (d : BallDiagram l K) {x} (h : euclideanRadius x = 1) :
    ∀ᶠ y in 𝓝 x, MatchesCone d (euclideanEquiv y) := by
  have n : euclideanEquiv x ∉ disk 4 := ((mem_disk_iff _).not.mpr h.ge.not_gt)
  refine (euclideanEquiv.continuous.continuousAt).eventually ?_
  exact Eventually.and (d.outer_collar _ n) (eventually_all.mpr fun i =>
    ((d.ball i).body_closed.isOpen_compl.eventually_mem
      (show euclideanEquiv x ∈ (d.ball i).bodyᶜ from fun h => n (d.interior i h))))

theorem exists_collared_change (h : BallChart.TransportsDrawing c a aa d e) :
    ∃ k : CollaredExtension a.map, k.chart.TransportsDrawing a aa d e := by
  obtain ⟨F, s, t⟩ := exists_radial_gluing h.boundary
  obtain ⟨m, w, u, high⟩ :=
    exists_inner_radius (m := 0) (q := fun y => MatchesCone e (euclideanEquiv y)) zero_lt_one
    (fun _ => eventually_matchesCone e)
  obtain ⟨b, b₁, b₂⟩ := exists_between w.2
  have j := u.trans b₁
  obtain ⟨r, p, p₀, collar⟩ := exists_inner_radius ((div_lt_one j).mpr b₁)
    (q := fun y => MatchesCone d (euclideanEquiv y) ∧ b < euclideanRadius (F y))
    (fun x y => Eventually.and (eventually_matchesCone d y)
      (isOpen_lt continuous_const (euclideanRadius.continuous.comp F.continuous) |>.eventually_mem
        (show b < euclideanRadius (F x) from by rw [s.sphere x y,s.angle.radius,y];exact b₂)))
  have lift_cones (x) (a₀ : euclideanRadius x ∈ Icc r 1) :
      PullsBackAt (coordinateSurface L.cone) (coordinateSurface K.cone) F x := by
    obtain ⟨⟨y, low⟩, z⟩ := collar x a₀
    have closed := (mem_closedDisk_iff _).mpr a₀.2
    have q := h.boundary.body ▸
      (show c.chart (euclideanEquiv x) ∈ c.body from mem_image_of_mem _ closed)
    have e' : euclideanEquiv (F x) = c.chart (euclideanEquiv x) := by
      rw [(t x a₀.2).self_of_nhds];exact euclideanEquiv.apply_symm_apply _
    have d' := (high _ ⟨b₁.le.trans z.le, (mem_closedDisk_iff _).mp (e'.symm ▸ q)⟩).1
    rw [e'] at d'
    refine (pullsBackAt c.chart (c.disk_subset_source closed) ?_).resp (t x a₀.2)
    rw [←d', ←y]
    exact h.frame _ closed (fun i u => low i ((d.ball i).inside_sub u))

  obtain ⟨f, m', k, l', end_, copy⟩ := InnerCollar.exists_smooth_extension s ⟨p₀, p.2⟩ j
    (regularCone L).toHomogeneousSurface (regularCone K).toHomogeneousSurface lift_cones
    (fun x y => (collar x y).2.le)
  let L' := AmbientExtension.collaredExtension _ m' k end_
  have A (x) : L'.chart.chart (euclideanEquiv x) = euclideanEquiv (f x) :=
    AmbientExtension.chart_apply _ m' k x
  -- Translate germs below-annulus.
  have B (x) (y : euclideanRadius x ≤ r) :
      (L'.chart.chart : AmbientSpace → AmbientSpace) =ᶠ[𝓝 (euclideanEquiv x)] c.chart := by
    have G :
        f =ᶠ[𝓝 (euclideanEquiv.symm (euclideanEquiv x))] BallEvaluation.coordinateMap c.chart := by
      rw [euclideanEquiv.symm_apply_apply]; exact (l' x y).trans (t x (y.trans p.2.le))
    filter_upwards [euclideanEquiv.symm.continuous.continuousAt.eventually G] with z z'
    change euclideanEquiv (f (euclideanEquiv.symm z)) = _
    rw [z', BallEvaluation.coordinateMap, euclideanEquiv.apply_symm_apply,
        euclideanEquiv.apply_symm_apply]
  have C (i y) (j : y ∈ closedDisk 4) : L'.chart.chart ((d.ball i).chart y) =
      c.chart ((d.ball i).chart y) := by
    have a := show _ ∈ (d.ball i).body from mem_image_of_mem (d.ball i).chart j
    generalize zy : (d.ball i).chart y = z at *
    obtain ⟨x, rfl⟩ := euclideanEquiv.surjective z
    refine (B _ ?_).self_of_nhds
    exact le_of_not_gt fun w => (collar x
      ⟨w.le, ((mem_disk_iff _).mp (d.interior i a)).le⟩).1.2 i a

  refine ⟨L', L'.extends_boundary, fun i =>
    ⟨(show (L'.chart.pushInputBall d i).body = (c.pushInputBall d i).body from
      EqOn.image_eq fun _ => C _ _).trans (h.inputs i).body,
      (show (L'.chart.pushInputBall d i).inside = (c.pushInputBall d i).inside from
        EqOn.image_eq fun _ j => C _ _ (Metric.ball_subset_closedBall j)).trans (h.inputs i).inside,
      fun x => (C i _ (Metric.sphere_subset_closedBall x.2)).trans ((h.inputs i).boundary_eq x)⟩,
    ?_⟩
  rintro y y₀ y₁
  obtain ⟨x, rfl⟩ := euclideanEquiv.surjective y
  rcases le_or_gt (euclideanRadius x) r with i|i
  · rw [tangent_congr _ _ (B x i), (B x i).self_of_nhds]
    exact h.frame _ y₀ y₁
  have xr : euclideanRadius x ∈ Icc r 1 := ⟨i.le, (mem_closedDisk_iff _).mp y₀⟩
  have fy := mem_image_of_mem L'.chart.chart y₀
  have q : euclideanEquiv (f x) ∈ closedDisk 4 := by
    rw [←A, ←L'.extends_boundary.body]
    exact fy
  rw [(collar x xr).1.1, A,
    (high _ ⟨((div_lt_iff₀ j).mp p.1).le.trans (copy x xr).2, (mem_closedDisk_iff _).mp q⟩).1, ←A]
  apply AmbientExtension.frame_pullback (L'.mem_source _)
  rw [show BallEvaluation.coordinateMap L'.chart.chart =
      f from AmbientExtension.inCoords_partialDiffeomorph f m']
  exact (copy _ xr).1

theorem exists_collaredExtension (h : IsPositiveReparametrization g) :
    Nonempty (CollaredExtension g) := by
  obtain ⟨F, s, -⟩ := exists_radial_gluing (Classical.choose_spec h)

  have x := (regularCone FramedLink.empty).toHomogeneousSurface
  obtain ⟨r, a, b, u⟩ := exists_inner_radius (zero_lt_one : (0 : ℝ) < 1)
    (q := fun y => 1/2 < euclideanRadius (F y)) fun y w =>
    (isOpen_lt continuous_const (euclideanRadius.continuous.comp F.continuous) |>.eventually_mem
      (show 1/2 < euclideanRadius (F y) from by rw [s.sphere y w,s.angle.radius,w]; norm_num))
  obtain ⟨f, v, m, _, e, _⟩ :=
    InnerCollar.exists_smooth_extension s a (by norm_num : (0 : ℝ) < 1/2) x x
    (by rw [FramedLink.empty_cone]; exact fun _ _ => PullsBackAt.of_not_mem (notMem_empty _) (notMem_empty _))
    (fun _ y => (u _ y).le)
  exact ⟨AmbientExtension.collaredExtension _ v m e⟩

end CollarExtension

end

end OAI.Geometry.Skein.SignedMovie

/-! ## Vertical graft -/

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

namespace LinkPresentation
open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

variable {L R P : FramedLink} {s : LinkPresentation L} {t : LinkPresentation R}
  {u : LinkPresentation P}

open Lee.BasedTangle Lee.Diagram

private theorem tensor_empty (j : ClosedMap) : insertMap [] [] InputBall.genericLink j = j :=
  (MovieMap.left _).trans (MovieMap.right _)

theorem represents_unary_comp {d : UnaryDrawing L R} {p : UnaryDrawing P L} {e : UnaryDrawing P R}
    {a b} (g : IsComposite d p e) (y : RepresentsUnary s t d a)
    (z : RepresentsUnary u s p b) : RepresentsUnary u t e (b.thenMap a) := by
  obtain ⟨i, x, h⟩ := y
  obtain ⟨j, w, k⟩ := z
  refine ⟨_, ?_, k.comp h⟩
  have m : List.Forall₂ (TransportsInput (s.inputBall (d.ball 0)).port.chart)
      [u.inputBall (p.ball 0)] [u.inputBall (e.ball 0)] :=
    .cons ⟨rfl, fun _ r => ((g.slot _) _ r).symm⟩ .nil
  rw [←tensor_empty j]
  exact RepresentsMap.substitute (l := []) (r := []) (s.valid_unary t d) (u.valid_unary s p)
    (u.valid_unary t e)
    .nil .nil m g.outside g.inside x w

theorem represents_plug {d : UnaryDrawing L R} {p : NullaryDrawing L} {e : NullaryDrawing R}
    {a b} (g : IsComposite d p e) (y : RepresentsUnary s t d a)
    (z : RepresentsNullary s p b) : RepresentsNullary t e (b.thenMap a) := by
  obtain ⟨i, x, h⟩ := y; obtain ⟨j, w, k⟩ := z
  refine ⟨_, ?_, k.comp h⟩
  rw [←tensor_empty j]
  exact RepresentsMap.substitute (x := s.inputBall (d.ball 0)) (l := []) (r := []) (t := [])
    (s.valid_unary t d)
    (s.valid_nullary p) (t.valid_nullary e) .nil .nil .nil g.outside g.inside x w

theorem unaryMap_comp (u : LinkPresentation P) (s : LinkPresentation L) (t : LinkPresentation R)
    {d : UnaryDrawing L R} {p : UnaryDrawing P L} {e : UnaryDrawing P R}
    (g : IsComposite d p e) : u.unaryMap t e ≈ (u.unaryMap s p).thenMap (s.unaryMap t d) :=
  (u.represents_unaryMap ..).homotopic (represents_unary_comp g (s.represents_unaryMap ..)
      (u.represents_unaryMap ..))

theorem nullaryMap_plug (s : LinkPresentation L) (t : LinkPresentation R)
    {d : UnaryDrawing L R} {p : NullaryDrawing L} {e : NullaryDrawing R}
    (g : IsComposite d p e) : t.nullaryMap e ≈ (s.nullaryMap p).thenMap (s.unaryMap t d) :=
  (t.represents_nullaryMap ..).homotopic (represents_plug g (s.represents_unaryMap ..)
      (s.represents_nullaryMap ..))

end LinkPresentation

namespace LabelSystem
open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

variable {V : GradedSpaces} (v : LabelSystem V)

theorem unaryMap_comp {P L R} (d : UnaryDrawing L R) (p : UnaryDrawing P L) (e : UnaryDrawing P R) :
    IsComposite d p e → v.unaryMap e = (v.unaryMap d).comp (v.unaryMap p) := by
  intro g
  exact LinearMap.ext fun x => (v.homologyEquiv R).injective (by
    rw [homologyEquiv_unaryMap, LinearMap.comp_apply, homologyEquiv_unaryMap,
        homologyEquiv_unaryMap, FilteredMap.homologyMap_eq
      (LinkPresentation.unaryMap_comp (v.presentation P) (v.presentation L) (v.presentation R) g), FilteredMap.homologyMap_thenMap]
    rfl)

theorem nullaryValue_plug {L R} (d : UnaryDrawing L R) (p : NullaryDrawing L)
    (e : NullaryDrawing R) :
    IsComposite d p e → v.nullaryValue e = v.unaryMap d (v.nullaryValue p) := by
  intro g
  exact (v.homologyEquiv R).injective (by
    rw [homologyEquiv_nullaryValue, homologyEquiv_unaryMap, homologyEquiv_nullaryValue,
        FilteredMap.homologyMap_eq
      (LinkPresentation.nullaryMap_plug (v.presentation L) (v.presentation R) g), FilteredMap.homologyMap_thenMap]
    rfl)

end LabelSystem

end

end OAI.Geometry.Skein.SignedMovie

/-! ## Reparameterisation -/

namespace OAI.Geometry.Skein.SignedMovie.LinkPresentation

noncomputable section

open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

variable {K L R S : FramedLink}

section
variable {s : LinkPresentation K} {t : LinkPresentation R} {w : LinkPresentation S}
    {a : LinkEquiv K R} {b : LinkEquiv R S} {c : LinkEquiv K S}

/-- The composition check, using actual cylinders. -/
theorem boundary_comp {n : MovieEvaluation.RealizableReparam a}
    {m : MovieEvaluation.RealizableReparam b} {u : MovieEvaluation.RealizableReparam c}
    {x y z} (B : CollaredExtension b.map) (C : CollaredExtension c.map)
    (i : RepresentsBoundary s t a n x) (j : RepresentsBoundary t w b m y)
      (k : RepresentsBoundary s w c u z)
    (e : ∀ x, b.map (a.map x) = c.map x) :
    z ≈ x.thenMap y := by
  let v : ℝ := -1
  have h : v < 0 := by norm_num[v]
  obtain ⟨i₁, i₂⟩ := B.cylinder_spec v h
  obtain ⟨j₁, j₂⟩ := C.cylinder_spec v h
  have g : ((C.cylinder v h).ball 0).Reparametrization ((B.cylinder v h).ball 0) a.map :=
    ⟨j₁.body.trans i₁.body.symm, j₁.inside.trans i₁.inside.symm,
      fun r => by rw [j₁.boundary_eq,i₁.boundary_eq,e r]⟩
  rw [←g.inside] at i₂
  exact (k.represents_unary h j₁ j₂).homotopic (represents_reparam g (j₂.trans i₂.symm) i
      (j.represents_unary h i₁
    (g.inside ▸ i₂)))

end

variable {s : LinkPresentation K} {t : LinkPresentation R} {w : LinkPresentation S}
  {u : LinkPresentation L}
    {a : LinkEquiv K L} {b : LinkEquiv R S}
    {d : UnaryDrawing K R} {e : UnaryDrawing L S}

theorem collared_unary_naturality (B : CollaredExtension b.map) {n m}
    (h : B.chart.TransportsDrawing b (show ∀ _ : Fin 1, LinkEquiv K L from fun _ => a) d e)
    {x y z q} (i : RepresentsBoundary s u a n x) (j : RepresentsBoundary t w b m y)
    (k : RepresentsUnary s t d z) (r : RepresentsUnary u w e q) :
    z.thenMap y ≈ x.thenMap q := by
  let v : ℝ := -1
  have t : v < 0 := by norm_num[v]
  have f := B.rescaleDrawing_reparam v t d e _ h
  obtain ⟨i₁, i₂⟩ := B.cylinder_spec v t
  have V := represents_unary_comp (B.cylinder_comp v t d) (j.represents_unary t i₁ i₂) k
  obtain ⟨g₁, g₂⟩ := CollaredExtension.cylinder_spec (a := .refl S) (.identity S) v t
  have U := represents_unary_comp (CollaredExtension.cylinder_comp (b := .refl S) _ v t e)
    (w.represents_id.represents_unary t g₁ g₂) r
  rw [FilteredMap.thenMap_id] at U
  exact V.homotopic (represents_reparam (f.1 0) (fun x y => f.2 x (by rw [Fin.forall_fin_one]; exact y)) i U)

theorem collared_nullary_naturality {d : NullaryDrawing R} {e : NullaryDrawing S}
    (B : CollaredExtension b.map) {m}
    {z : ∀ i, LinkEquiv (Diagram.vacuumLinks i) (Diagram.vacuumLinks i)}
    (h : B.chart.TransportsDrawing b z d e)
    {y x q} (j : RepresentsBoundary t w b m y)
    (k : RepresentsNullary t d x) (r : RepresentsNullary w e q) :
    x.thenMap y ≈ q := by
  let v : ℝ := -1
  have t : v < 0 := by norm_num[v]
  have f := B.rescaleDrawing_reparam v t d e _ h
  obtain ⟨i₁, i₂⟩ := B.cylinder_spec v t
  have V := represents_plug (B.cylinder_comp v t d) (j.represents_unary t i₁ i₂) k
  obtain ⟨g₁, g₂⟩ := CollaredExtension.cylinder_spec (a := .refl S) (.identity S) v t
  have U := represents_plug (CollaredExtension.cylinder_comp (b := .refl S) _ v t e)
    (w.represents_id.represents_unary t g₁ g₂) r
  rw [FilteredMap.thenMap_id] at U
  exact (represents_of_frame_eq (funext fun x => f.2 x (fun i => Fin.elim0 i)) V).homotopic U

end

end OAI.Geometry.Skein.SignedMovie.LinkPresentation

namespace OAI.Geometry.Skein.SignedMovie

noncomputable section

namespace LinkPresentation
open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

variable {K L R S : FramedLink} {s : LinkPresentation K} {t : LinkPresentation R}
  {w : LinkPresentation S} {u : LinkPresentation L}

theorem RepresentsBoundary.comp_homotopic
    {a : LinkEquiv K R} {b : LinkEquiv R S} {c : LinkEquiv K S}
    {x y z n m l}
    (i : RepresentsBoundary s t a n x) (j : RepresentsBoundary t w b m y)
      (k : RepresentsBoundary s w c l z)
    (e : ∀ x, b.map (a.map x) = c.map x) :
    z ≈ x.thenMap y := by
  obtain ⟨B⟩ := CollarExtension.exists_collaredExtension ((positiveChart_iff_acts b).mpr m)
  obtain ⟨C⟩ := CollarExtension.exists_collaredExtension ((positiveChart_iff_acts c).mpr l)
  exact LinkPresentation.boundary_comp B C i j k e

theorem unary_naturality
    {a : LinkEquiv K L} {b : LinkEquiv R S} {c : BallChart}
    {d : UnaryDrawing K R} {e : UnaryDrawing L S}
    (h : c.TransportsDrawing b (show ∀ _ : Fin 1, LinkEquiv K L from fun _ => a) d e)
    {x y z q m n} (i : RepresentsBoundary s u a n x) (j : RepresentsBoundary t w b m y)
    (k : RepresentsUnary s t d z) (r : RepresentsUnary u w e q) :
    z.thenMap y ≈ x.thenMap q := by
  obtain ⟨B, g⟩ := CollarExtension.exists_collared_change h
  exact collared_unary_naturality B g i j k r

theorem nullary_naturality
    {b : LinkEquiv R S} {c : BallChart} {d : NullaryDrawing R} {e : NullaryDrawing S}
    {z : ∀ i, LinkEquiv (Diagram.vacuumLinks i) (Diagram.vacuumLinks i)}
    (h : c.TransportsDrawing b z d e)
    {y x q m} (j : RepresentsBoundary t w b m y)
    (k : RepresentsNullary t d x) (r : RepresentsNullary w e q) :
    x.thenMap y ≈ q := by
  obtain ⟨B, g⟩ := CollarExtension.exists_collared_change h
  exact collared_nullary_naturality B g j k r

end LinkPresentation
namespace LabelSystem
open Lee Lee.Khovanov Projection Projection.BallEvaluation
open Skein ExoticSphere.SectorClosure BallOperations

variable {V : GradedSpaces} (v : LabelSystem V)

theorem boundaryMap_comp {L R K} (a : LinkEquiv L R) (b : LinkEquiv R K) (c : LinkEquiv L K) :
    IsPositiveReparametrization a.map → IsPositiveReparametrization b.map →
    (∀ x, b.map (a.map x) = c.map x) → boundaryMap v c = (boundaryMap v b).comp
      (boundaryMap v a) := by
  intro p q e
  have m := (positiveChart_iff_acts _).mp p
  have n := (positiveChart_iff_acts _).mp q
  have r := (positiveChart_iff_acts _).mp (positiveChart_comp p q e)
  exact LinearMap.ext fun x => (v.homologyEquiv K).injective (by
    rw [homologyEquiv_boundaryMap _ r, LinearMap.comp_apply, homologyEquiv_boundaryMap _ n,
        homologyEquiv_boundaryMap _ m,
      FilteredMap.homologyMap_eq (((v.presentation L).represents_boundaryMap (v.presentation R) a m).comp_homotopic
        ((v.presentation R).represents_boundaryMap _ b n) ((v.presentation L).represents_boundaryMap _ c r) e),
      FilteredMap.homologyMap_thenMap];rfl)

theorem unary_naturality {L L' R R'} (d : UnaryDrawing L R) (e : UnaryDrawing L' R')
    (a : LinkEquiv L L') (b : LinkEquiv R R') (c : BallChart) :
    c.TransportsDrawing b (show ∀ _ : Fin 1, LinkEquiv L L' from fun _ => a) d e →
    (boundaryMap v b).comp (unaryMap v d) = (unaryMap v e).comp (boundaryMap v a) := by
  intro p
  have n := (positiveChart_iff_acts _).mp ⟨c, p.boundary⟩
  have m : MovieEvaluation.RealizableReparam a := ⟨_, _, p.inputs 0⟩
  exact LinearMap.ext fun x => (v.homologyEquiv R').injective (by
    simp only [LinearMap.comp_apply, homologyEquiv_boundaryMap _ m, homologyEquiv_boundaryMap _ n,
        homologyEquiv_unaryMap]
    have k := LinkPresentation.unary_naturality p
      ((v.presentation L).represents_boundaryMap (v.presentation L') a m) ((v.presentation R).represents_boundaryMap (v.presentation R') b n)
      ((v.presentation L).represents_unaryMap ..) ((v.presentation L').represents_unaryMap ..)
    simpa only [FilteredMap.homologyMap_thenMap, LinearMap.comp_apply] using LinearMap.congr_fun (FilteredMap.homologyMap_eq k) (v.homologyEquiv L x))

theorem nullary_naturality {L R} (d : NullaryDrawing L) (e : NullaryDrawing R)
    (b : LinkEquiv L R) (c : BallChart)
    (z : ∀ i, LinkEquiv (Diagram.vacuumLinks i) (Diagram.vacuumLinks i)) :
    c.TransportsDrawing b z d e → boundaryMap v b (nullaryValue v d) = nullaryValue v e := by
  intro p
  have n := (positiveChart_iff_acts _).mp ⟨c, p.boundary⟩
  exact (v.homologyEquiv R).injective (by
    rw [homologyEquiv_boundaryMap _ n, homologyEquiv_nullaryValue, homologyEquiv_nullaryValue]
    have k :=
      LinkPresentation.nullary_naturality p ((v.presentation L).represents_boundaryMap
          (v.presentation R) b n)
      ((v.presentation L).represents_nullaryMap ..) ((v.presentation R).represents_nullaryMap ..)
    simpa only [FilteredMap.homologyMap_thenMap, LinearMap.comp_apply] using LinearMap.congr_fun (FilteredMap.homologyMap_eq k) Homology.unit)

def boundaryAction : Axioms.RimMaps V where
  reparam := v.boundaryMap
  preservesDegree := v.homogeneous_boundaryMap
  reparam_id := v.boundaryMap_id
  reparam_comp := v.boundaryMap_comp

end LabelSystem

end

end OAI.Geometry.Skein.SignedMovie
