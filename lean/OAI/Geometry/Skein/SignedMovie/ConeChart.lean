import OAI.Geometry.Skein.Projection.BallEvaluation
import OAI.Geometry.Skein.SignedMovie.IsotopyExtension
import OAI.Geometry.Skein.SignedMovie.Projection

/-!
Extend a sheared link chart to a radial map of four-space. Its pullback of the link cone has the
sheared framed curve as a slice.
-/

namespace OAI.Geometry.Skein.SignedMovie.ConeChart

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Function Set Filter Manifold.PartialDiffeomorph
open Skein RadialCoordinates
open scoped _root_.Topology ContDiff _root_.Manifold Classical

open Projection
variable {K : FramedLink} (d : Khovanov.LinkChart K) (a : ℝ)

def sphereChart (v : Space) := d.f ((shearedCoords a).symm v)

lemma smooth_sphereChart (v : Space) :
    ContMDiffAt 𝓘(ℝ, Space) (𝓡 3) ∞ (sphereChart d a) v :=
  (d.f.contMDiffAt (d.mem_source' _)).comp v
    ((shearedCoords a).symm.contDiff.contDiffAt.contMDiffAt)

lemma sphereChart_mem_support (v : Space) :
    sphereChart d a v ∈ K.sheet.support ↔ v ∈ (shearedCurve d.drawing a).support :=
  (d.drawing_mem _).symm

lemma support_subset_range {u : ThreeSphere} (e : u ∈ K.sheet.support) :
    ∃ v ∈ (shearedCurve d.drawing a).support, sphereChart d a v = u := by
  obtain ⟨x, h, rfl⟩ := (show u ∈ _ from d.drawing_range.symm ▸ e)
  exact ⟨_, (shearedCoords_mem ..).mpr h, congrArg d.f ((shearedCoords a).symm_apply_apply _)⟩

lemma sphereChart_injective : Injective (sphereChart d a) :=
  fun _ _ e =>
    (shearedCoords a).symm.injective (d.f.injOn_source (d.mem_source' _) (d.mem_source' _) e)

def spherePoint (v : Space) : SpaceTime := euclideanEquiv.symm (sphereChart d a v).val

lemma radius_spherePoint (v : Space) : euclideanRadius (spherePoint d a v) = 1 := by
  unfold euclideanRadius spherePoint
  rw [euclideanEquiv.apply_symm_apply]
  simp

lemma spherePoint_ne_zero (v : Space) : spherePoint d a v ≠ 0 :=
  euclideanRadius.nz (by rw [radius_spherePoint];exact one_pos)

lemma spherePoint_injective : Injective (spherePoint d a) :=
  euclideanEquiv.symm.injective.comp (Subtype.val_injective.comp (sphereChart_injective d a))

lemma continuous_spherePoint : Continuous (spherePoint d a) :=
  euclideanEquiv.symm.continuous.comp (continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr (fun v => (smooth_sphereChart d a v).continuousAt)))

lemma radius_slice_pos (v : Space) : 0 < euclideanRadius (1, v) :=
  euclideanRadius.pos (ne_of_apply_ne Prod.fst one_ne_zero)

def liftedChart (v : Space) := euclideanRadius (1, v) • spherePoint d a v

structure AgreesNearCurve (T : AmbientHomeomorph) : Prop where
  radialIsometry : RadialIsometry T
  agrees {v : Space} (h : v ∈ (shearedCurve d.drawing a).support) :
    (fun w => T (1, w)) =ᶠ[𝓝 v] liftedChart d a

namespace AgreesNearCurve
open Projection.BallEvaluation
variable {d a} {T : AmbientHomeomorph}

lemma exists_cone_coords {x : SpaceTime} (k : x ∈ (coordinateSurface K.cone).support) :
    ∃ v ∈ (shearedCurve d.drawing a).support, ∃ t : ℝ, 0 < t ∧ x = t • liftedChart d a v := by
  have n : euclideanEquiv x ≠ 0 :=
    ne_of_mem_of_not_mem (show euclideanEquiv x ∈ K.cone.support from k) K.zero_not_mem_cone
  obtain ⟨v, m, w⟩ := support_subset_range d a ((K.mem_cone n).mp k)
  refine ⟨v, m, ‖euclideanEquiv x‖ / euclideanRadius (1, v), div_pos (norm_pos_iff.mpr n)
      (radius_slice_pos v), ?_⟩
  rw [liftedChart, smul_smul, div_mul_cancel₀ _ (radius_slice_pos v).ne', spherePoint, w,
     RadialCoordinates.direction_val n, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr n),
     one_smul, euclideanEquiv.symm_apply_apply]

lemma mem_pullback_coord (u : AgreesNearCurve d a T) {x : SpaceTime}
    (h : x ∈ ((coordinateSurface K.cone).pullback T).support) :
    ∃ v ∈ (shearedCurve d.drawing a).support, ∃ t : ℝ, 0 < t ∧ x = t • ((1, v) : SpaceTime) :=
  let ⟨_, m, r, i, j⟩ := exists_cone_coords (d := d) (a := a) (x := T x) h
  ⟨_, m, _, i, T.injective
     (j.trans (by rw[u.radialIsometry.ray _ i, (show T _=_ from (u.agrees m).eq_of_nhds)]))⟩

lemma first_coord_pos (u : AgreesNearCurve d a T) :
    ∀ x ∈ ((coordinateSurface K.cone).pullback T).support, 0 < x.1 := by
  intro x h
  obtain ⟨v, _, t, e, rfl⟩ := u.mem_pullback_coord h
  simpa

variable (d a) in
private def cylinderCoords (v : Space) : SphereCylinder :=
  (Real.log (euclideanRadius (1, v)), sphereChart d a v)

private lemma radial_cylinderCoords (v : Space) :
    euclideanEquiv (liftedChart d a v) = radial (cylinderCoords d a v) := by
  unfold cylinderCoords liftedChart spherePoint
  rw [radial_apply, Real.exp_log (radius_slice_pos v), map_smul, euclideanEquiv.apply_symm_apply]

lemma slice_mem_iff (u : AgreesNearCurve d a T) (v : Space) :
    (1, v) ∈ ((coordinateSurface K.cone).pullback T).support ↔ v ∈
      (shearedCurve d.drawing a).support := by
  constructor
  · intro m
    obtain ⟨w, n, t, _, j⟩ := u.mem_pullback_coord (x := (1, v)) m
    have e : t=1 := by simpa using congrArg Prod.fst j.symm
    rw [e, one_smul] at j
    exact (show w = v from congrArg Prod.snd j.symm) ▸ n
  intro h
  change euclideanEquiv (T (1, v)) ∈ K.cone.support
  rw [show T _ = _ from (u.agrees h).eq_of_nhds, radial_cylinderCoords
     , cylinderCoords, K.cone_radial, sphereChart_mem_support];exact h

private lemma pullback_coneFrame (v : Space) (z : Space) :
    K.cone.frame (radial (cylinderCoords d a v)) (fderiv ℝ
      ((radial : SphereCylinder→AmbientSpace) ∘ cylinderCoords d a) v z) =
      d.drawing.frame ((shearedCoords a).symm v) ((shearedCoords a).symm z) := by
  have p :
      MDifferentiableAt 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) (fun v : Space => Real.log (euclideanRadius (1, v)))
        v :=
    ((((euclideanRadius.smooth (euclideanRadius.nz (radius_slice_pos v))).self_of_nhds.comp v
      (contDiffAt_const.prodMk contDiffAt_id)).log (radius_slice_pos v).ne').differentiableAt
       (by simp)).mdifferentiableAt
  have q := (smooth_sphereChart d a v).mdifferentiableAt (by simp)
  have m := p.prodMk q; have b := mfderiv_prodMk p q
  rw [←modelWithCornersSelf_prod] at m b
  have i := mfderiv_comp v (f := cylinderCoords d a)
     (radial.mdifferentiableAt (by simp) (by trivial)) m
  rw [mfderiv_eq_fderiv] at i
  rw [i]
  have s : mfderiv 𝓘(ℝ, Space) (𝓡 3) (sphereChart d a) v =
      d.f.tangent ((shearedCoords a).symm v) ∘L (shearedCoords a).symm.toContinuousLinearMap := by
    have j := mfderiv_comp v (f := (shearedCoords a).symm)
      (d.f.mdifferentiableAt (by simp) (d.mem_source' _))
      (ContinuousLinearEquiv.differentiableAt _ |>.mdifferentiableAt)
    rw [mfderiv_eq_fderiv, (shearedCoords a).symm.fderiv] at j
    exact j
  rw [s] at b
  change _ = (K.sheet.pushforward d.f.symm).frame _ _
  rw [FramedSubmanifold.pushforward_frame _ _ (d.mem_source' _)]
  unfold cylinderCoords
  erw [b]
  exact K.cone_frame _ _ _

lemma slice_eq_shearedCurve (u : AgreesNearCurve d a T) :
    ((coordinateSurface K.cone).pullback T).slice 1 = shearedCurve d.drawing a := by
  change FramedCurve.mk (((coordinateSurface K.cone).pullback T).slice 1).support
    (((coordinateSurface K.cone).pullback T).slice 1).conormal =
    FramedCurve.mk (shearedCurve d.drawing a).support (shearedCurve d.drawing a).conormal
  refine congr (congrArg FramedCurve.mk (Set.ext u.slice_mem_iff)) ?_
  funext v
  by_cases y : v ∈ (shearedCurve d.drawing a).support
  swap
  · exact
     ( ((regularCone K).etch u.radialIsometry).zeroOffSupport.framedCurve 1 v (mt (u.slice_mem_iff _).mp y)).trans
       (zeroOffSupport_shearedCurve d.drawing a v y).symm
  let f := fun w => euclideanEquiv (T (1, w))
  have e : f=ᶠ[𝓝 v] radial ∘ cylinderCoords d a :=
    (u.agrees y).mono fun x i => (congrArg euclideanEquiv i).trans (radial_cylinderCoords _)
  have D :=
    euclideanEquiv.hasFDerivAt.comp v ((u.radialIsometry.locallyInvertible _
          (euclideanRadius.nz (radius_slice_pos v))).differentiableAt.hasFDerivAt.comp v
        ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) v).prodMk (hasFDerivAt_id v)))
  change (((coordinateSurface K.cone).pullback T).slice 1).conormal v =
    (shearedCurve d.drawing a).conormal v
  rw [shearedCurve_frame]
  apply ContinuousLinearMap.ext
  intro z
  have h := pullback_coneFrame (d := d) (a := a) v z
  change K.cone.frame ((radial ∘ cylinderCoords d a) v) _ = _ at h
  erw [←e.eq_of_nhds, ←e.fderiv_eq (𝕜 := ℝ), D.fderiv] at h
  exact congrArg planeEquiv.symm h

theorem pullsBack_cone (u : AgreesNearCurve d a T) (M : GenericLink)
    (e : M.curve = shearedCurve d.drawing a) :
    ∀x, PullsBackAt (coordinateSurface K.cone) (M.Cone 0) T x := fun x =>
  let i :=
    RegularCone.agrees_with_cone ((regularCone K).etch u.radialIsometry).toHomogeneousSurface
      u.first_coord_pos
             (e.trans u.slice_eq_shearedCurve.symm) x
  ⟨i.1, fun h => ((regularCone K).pullsBackAt u.radialIsometry _).locallyInvertible (i.1.mpr h),
      fun _ => i.2⟩

end AgreesNearCurve

end

end OAI.Geometry.Skein.SignedMovie.ConeChart

namespace OAI.Geometry.Skein.SignedMovie.ConeChart

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Function Set Filter
open Skein RadialCoordinates
open scoped _root_.Topology ContDiff Classical

variable {K : FramedLink}
open OAI.Geometry.Skein.Projection Projection.Rotate Projection.RadialIsotopy

lemma exists_hemisphere_chart {S : Set SpaceTime} (m : IsCompact S)
    (h : ∀ x ∈ S, euclideanRadius x = 1)
    {y : SpaceTime} (j : euclideanRadius y = 1) (i : y ∉ S) :
    ∃F H : AmbientHomeomorph, RadialIsometry H ∧ PositiveExtension F H ∧ ∀x ∈ S,
      0 < (H.symm x).1 := by
  obtain ⟨b, u, n, v⟩ :
      ∃ b : AmbientHomeomorph, RadialIsometry b ∧ PositiveExtension b b ∧ b (-1, 0) ∉ S := by
    have t : euclideanRadius (-1, 0) = 1 := by
      nlinarith [(show euclideanRadius (-1, 0)^2 = 1 by rw [euclideanRadius.square];simp), euclideanRadius.nonneg (-1, 0)]
    obtain ⟨q, e, p⟩ :=
      exists_positive_isometry (t.trans j.symm) (norm_ne_zero_iff.1 (show euclideanRadius _ ≠
            0 from t.symm ▸ one_ne_zero))
    exact ⟨_, (radial_extension q p).1, (radial_extension q p).2, by
      change euclideanEquiv.symm (q (euclideanEquiv (-1, 0))) ∉ _
      rwa [e, euclideanEquiv.symm_apply_apply]⟩
  obtain ⟨a,r,w⟩ : ∃a:ℝ, |a|<1 ∧ ∀ x∈S, 0< (Boost.boostMap a (b.symm x)).1 := by
    rcases S.eq_empty_or_nonempty with e|z
    · simp [e]; exact ⟨0, by simp⟩
    obtain ⟨x, xe, k⟩ := m.exists_isMinOn z (f := fun x => (b.symm x).1) (by fun_prop)
    have f : -1 < (b.symm x).1 :=
      lt_of_not_ge fun q =>
        v ((show x = b (-1, 0) from b.symm_apply_eq.mp
          (euclideanRadius.eq_southPole _ ((u.inv.radius _).trans (h _ xe)) q)) ▸ xe)
    obtain ⟨a, e, d⟩ := exists_between (max_lt
      (show -(b.symm x).1 < 1 by linarith)
      (zero_lt_one' ℝ))
    refine ⟨a, abs_lt.mpr ⟨(neg_lt_zero.mpr one_pos).trans (lt_of_le_of_lt (le_max_right _ _) e),
          d⟩,
      fun y c => ?_⟩
    change 0 < (b.symm y).1+a*euclideanRadius (b.symm y)
    rw [u.inv.radius, h y c, mul_one]
    linarith [show (b.symm x).1 ≤ (b.symm y).1 from k c, le_max_left (-(b.symm x).1) 0]
  obtain ⟨k, F, g, t, d, _⟩ :=
    let e : |-a|<1 := by rwa [abs_neg]
    (InverseUpToScale.normalized_radialEquivalence (Boost.line r) (Boost.line e)
      (Boost.dual r) (by simpa using Boost.dual e)).reach
  refine ⟨_, _, u.mul g.inv, n.then t.inverse, fun x hx => ?_⟩
  have y : b.symm x ≠ 0 := euclideanRadius.nz (((u.inv.radius _).trans (h _ hx)).symm ▸ one_pos)
  change 0 < (k (b.symm x)).1
  rw [d, RadialIsotopy.normalize]
  exact mul_pos
      (div_pos (euclideanRadius.pos y) (euclideanRadius.pos ((Boost.line r).proper 1 _ y)))
      (by
        change 0 < (Boost.boostMap (Boost.phase a 1) _).1
        rw [show Boost.phase a 1 = a by simp [Boost.phase]]
        exact w x hx)

lemma exists_chart_on_compact (d : Khovanov.LinkChart K) (a : ℝ) {C : Set Space} (c : IsCompact C) :
    ∃F H : AmbientHomeomorph, RadialIsometry H ∧ PositiveExtension F H ∧ ∀ v ∈ C,
      0 < (H.symm (spherePoint d a v)).1 := by
  have u : C ≠ univ := by
    intro e
    exact (show ¬IsCompact (univ : Set Space) from NoncompactSpace.noncompact_univ) (e ▸ c)
  obtain ⟨p, m⟩ := nonempty_compl.mpr u
  obtain ⟨F, H, i, j, x⟩ :=
    exists_hemisphere_chart (c.image (continuous_spherePoint d a))
      (by rintro _ ⟨_, _, rfl⟩;exact radius_spherePoint ..)
      (radius_spherePoint d a p) (by rintro ⟨q, r, s⟩; exact m ((spherePoint_injective d a s) ▸ r))
  exact ⟨F, H, i, j, fun _ t => x _ (mem_image_of_mem _ t)⟩

lemma fderiv_pos_smul {A : AmbientHomeomorph} (h : RadialIsometry A) {p : SpaceTime} (n : p ≠ 0)
    {c : ℝ} (r : 0 < c) :
    fderiv ℝ A (c • p) = fderiv ℝ A p := by
  let s : SpaceTime→L[ℝ]SpaceTime := c • ContinuousLinearMap.id ℝ SpaceTime
  have d : A ∘ s = s ∘ A := funext fun x => h.ray c r x
  have i :=
    ((h.locallyInvertible _ (smul_ne_zero r.ne' n)).differentiableAt.hasFDerivAt.comp
        (f:=⇑s) p s.hasFDerivAt)
  rw [d] at i
  have e := i.unique (s.hasFDerivAt.comp p (h.locallyInvertible _ n).differentiableAt.hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro x
  have k : fderiv ℝ A (c • p) (c • x) = c • (fderiv ℝ A p x) :=
    DFunLike.congr_fun e x
  rw [map_smul] at k
  exact smul_right_injective _ r.ne' k

lemma preservesOrientation {A : AmbientHomeomorph} (h : RadialIsometry A) (g : PositiveAtInfinity A)
    {p : SpaceTime} (n : p ≠ 0) :
    LocallyInvertible.pos A p := by
  obtain ⟨F, _, u, e⟩ := g
  have z : ∀ᶠ x in cocompact SpaceTime, (A : SpaceTime→SpaceTime)=ᶠ[𝓝 x]F := by
    obtain ⟨D, t, i⟩ := mem_cocompact.mp e
    exact Filter.Eventually.mono t.compl_mem_cocompact fun x y =>
      (t.isClosed.isOpen_compl.eventually_mem y).mono fun a r => i r
  have dd : Tendsto (fun c : ℝ => c • p) atTop (cocompact SpaceTime) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact Tendsto.congr' (f₁ := fun c : ℝ => c*‖p‖)
      ((eventually_ge_atTop 0).mono fun k h => by simp[norm_smul, abs_of_nonneg h])
      (tendsto_id.atTop_mul_const (norm_pos_iff.mpr n))
  obtain ⟨c, r, w⟩ := ((eventually_gt_atTop (0 : ℝ)).and (dd.eventually z)).exists
  unfold LocallyInvertible.pos
  rw [← fderiv_pos_smul h n r, w.fderiv_eq]
  exact u _

end

end OAI.Geometry.Skein.SignedMovie.ConeChart

/-! ## Extending the prescription in a positive slit -/

namespace OAI.Geometry.Skein.SignedMovie.ConeChart

noncomputable section
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Function Set Filter Manifold.PartialDiffeomorph
open Skein RadialCoordinates Khovanov
open scoped _root_.Topology ContDiff Classical

open Projection
variable {K : FramedLink} (d : LinkChart K)

def radialChart (a : ℝ) (x : SpaceTime) := Real.exp x.1 • spherePoint d a x.2

lemma radialChart_ne_zero {a : ℝ} (x : SpaceTime) : radialChart d a x ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) (spherePoint_ne_zero d a _)

def realCoords : RadialModel ≃L[ℝ] SpaceTime :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Projection.realCoords

def inverseShear (a : ℝ) : SpaceTime≃L[ℝ]SpaceTime :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (shear a).symm

lemma realCoords_eq :
    ConeChart.realCoords = ChartOrientation.orient.trans euclideanEquiv.symm := rfl

lemma radialChart_eq_comp (a : ℝ) :
    radialChart d a = (ConeChart.realCoords ∘ d.radialChart ∘ ConeChart.realCoords.symm) ∘
      inverseShear a := by
  funext x
  have i (v : AmbientSpace) :
      ConeChart.realCoords (ChartOrientation.orient.symm v) = euclideanEquiv.symm v := by
    rw [realCoords_eq, ContinuousLinearEquiv.trans_apply,
        ChartOrientation.orient.apply_symm_apply]
  change _ = ConeChart.realCoords (ChartOrientation.orient.symm
      (Real.exp x.1 • (sphereChart d a x.2).val))
  rw [i, map_smul]
  rfl

lemma radialChart_positive (dir : d.Positive) (a : ℝ) (x : SpaceTime) :
    LocallyInvertible (radialChart d a) x ∧ LocallyInvertible.pos (radialChart d a) x := by
  have g (x : SpaceTime) :
      LocallyInvertible (ConeChart.realCoords ∘ d.radialChart ∘ ConeChart.realCoords.symm) x ∧
        LocallyInvertible.pos (ConeChart.realCoords ∘ d.radialChart ∘ ConeChart.realCoords.symm)
        x := by
    have y : ConeChart.realCoords.symm x∈d.radialChart.source := by rw [d.radialChart_source];trivial
    have q := BallEvaluation.chart _ y
    have s :=
      ConeChart.realCoords.hasFDerivAt.comp x (q.2.comp x ConeChart.realCoords.symm.hasFDerivAt)
    have f : SmoothNear (ConeChart.realCoords ∘ d.radialChart ∘ ConeChart.realCoords.symm) x :=
      (ConeChart.realCoords.symm.continuous.continuousAt.eventually q.1).mono fun _ j =>
        ConeChart.realCoords.contDiff.contDiffAt.comp _ (j.comp _ ConeChart.realCoords.symm.contDiff.contDiffAt)
    have p :
        LocallyInvertible.pos (ConeChart.realCoords ∘ d.radialChart ∘ ConeChart.realCoords.symm)
          x := by
      unfold LocallyInvertible.pos; rw [s.fderiv]
      exact (dir (ConeChart.realCoords.symm x)).trans_eq
        (LinearMap.det_conj (d.radialChart.tangent _).toLinearMap ConeChart.realCoords.toLinearEquiv).symm
    exact ⟨⟨f, (LocallyInvertible.det_ne_zero_iff_surjective _).mp p.ne'⟩, p⟩
  have u : LocallyInvertible (inverseShear a) x :=
    ⟨.of_forall fun _ => (inverseShear a).contDiff.contDiffAt,
    by rw [ContinuousLinearEquiv.fderiv]; exact (inverseShear a).surjective⟩
  have p : LocallyInvertible.pos (inverseShear a) x := by
    unfold LocallyInvertible.pos; rw [ContinuousLinearEquiv.fderiv]
    change 0 < (LinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ))
              (shear a).symm.toLinearEquiv.toLinearMap).det
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact ((det_shear_symm a).symm ▸ one_pos : 0 < (shear a).symm.toContinuousLinearMap.det)
  rw [radialChart_eq_comp]
  exact ⟨(g _).1.comp u, LocallyInvertible.pos_comp (g _).1 u (g _).2 p⟩

lemma det_triangular (g : SpaceTime→L[ℝ]SpaceTime)
    (h : (∀ p : Space, (g (0, p)).1 = 0) ∨ (∀ q : ℝ, (g (q, 0)).2 = 0)) :
    g.det = (g (1, 0)).1 *
      ((ContinuousLinearMap.snd ℝ ℝ Space) ∘L g ∘L (.inr ℝ ℝ Space)).det := by
  let p := Module.Free.chooseBasis ℝ ℝ
  let u := Module.Free.chooseBasis ℝ Space
  let b := p.prod u
  let G := g.toLinearMap
  let U := LinearMap.fst ℝ ℝ Space
  let W := LinearMap.snd ℝ ℝ Space
  let i := LinearMap.inl ℝ ℝ Space
  let j := LinearMap.inr ℝ ℝ Space
  let TL := LinearMap.toMatrix p p (U.comp (G.comp i))
  let TR := LinearMap.toMatrix u p (U.comp (G.comp j))
  let BL := LinearMap.toMatrix p u (W.comp (G.comp i))
  let BR := LinearMap.toMatrix u u (W.comp (G.comp j))
  have t : LinearMap.toMatrix b b G = Matrix.fromBlocks TL TR BL BR := by
    ext (a|a) (c|c) <;> simp [b,TL,TR,BL,BR,U,W,i,j,LinearMap.toMatrix_apply]
  have e : (Matrix.fromBlocks TL TR BL BR).det = TL.det*BR.det := by
    rcases h with r|r
    · have t : U.comp (G.comp j) = 0 := LinearMap.ext (fun p => r p)
      rw [show TR = 0 by dsimp only [TR];rw[t, map_zero]]
      exact Matrix.det_fromBlocks_zero₁₂ _ _ _
    · have t : W.comp (G.comp i) = 0 := LinearMap.ext (fun p => r p)
      have w : BL=0 := by dsimp only [BL];rw[t,map_zero]
      rw [w]; exact Matrix.det_fromBlocks_zero₂₁ ..
  refine ((LinearMap.det_toMatrix b G).symm.trans ((congrArg Matrix.det t).trans e)).trans ?_
  dsimp only [TL, BR]
  rw [LinearMap.det_toMatrix, LinearMap.det_ring, LinearMap.det_toMatrix]
  rfl

def affineNormalize (x : SpaceTime) : SpaceTime := (x.1, x.1⁻¹ • x.2)

lemma affineNormalize_positive {x : SpaceTime} (p : 0 < x.1) :
    LocallyInvertible (affineNormalize) x ∧ LocallyInvertible.pos affineNormalize x := by
  have d := hasFDerivAt_fst.prodMk
    (((differentiableAt_fst (𝕜 := ℝ)).inv p.ne' |>.hasFDerivAt).smul hasFDerivAt_snd)
  let g := fderiv ℝ affineNormalize x
  have e : ∀ z : SpaceTime, (g z).1 = z.1 := by
    intro z; dsimp only [g]; erw [d.fderiv]; rfl
  have j : ContinuousLinearMap.snd ℝ ℝ Space ∘L g ∘L ContinuousLinearMap.inr ℝ ℝ Space =
      x.1⁻¹ • ContinuousLinearMap.id ℝ Space := by
    let h (y : Space) := (affineNormalize (x.1, y)).2
    have r : h = ⇑(x.1⁻¹ • ContinuousLinearMap.id ℝ Space) := rfl
    have t := hasFDerivAt_const (𝕜 := ℝ) x.1 x.2
    let Pl : SpaceTime→L[ℝ] Space := ContinuousLinearMap.snd ℝ ℝ Space
    have k : HasFDerivAt h (Pl ∘L g ∘L .inr ℝ ℝ Space) x.2 :=
      Pl.hasFDerivAt.comp _ (d.differentiableAt.hasFDerivAt.comp (f := fun y => (x.1, y)) _
         (t.prodMk (hasFDerivAt_id x.2)))
    rw [r] at k
    exact k.unique (ContinuousLinearMap.hasFDerivAt _)
  have u : 0 < g.det := by
    rw [det_triangular g (Or.inl fun z => e _), e, j]
    change 0 < 1*LinearMap.det (x.1⁻¹ • (LinearMap.id (R := ℝ) (M := Space)))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity
  exact ⟨⟨((continuousAt_fst.eventually (isOpen_ne.eventually_mem p.ne'))).mono fun _ t =>
    contDiffAt_fst.prodMk ((contDiffAt_fst.inv t).smul contDiffAt_snd),
    (LocallyInvertible.det_ne_zero_iff_surjective _).mp u.ne'⟩, u⟩

variable (a : ℝ) {F H : AmbientHomeomorph} (α : RadialIsometry H)

def transition (H : AmbientHomeomorph) : SpaceTime→SpaceTime :=
  affineNormalize ∘ H.symm ∘ radialChart d a

def sliceMap (H : AmbientHomeomorph) (v : Space) := (affineNormalize (H.symm (spherePoint d a v))).2

include α
lemma radial_coord_pos (v : Space) (n : 0 < (H.symm (spherePoint d a v)).1) (t : ℝ) :
    0 < (H.symm (radialChart d a (t, v))).1 := by
  rw [radialChart, α.inv.ray _ (Real.exp_pos _)]
  exact mul_pos (Real.exp_pos _) n

lemma transition_apply (t : ℝ) (v : Space) :
    transition d a H (t, v) =
     (Real.exp t*(H.symm (spherePoint d a v)).1, sliceMap d a H v) := by
  dsimp only [transition, comp_apply, radialChart]
  rw [α.inv.ray _ (Real.exp_pos _)]
  refine Prod.ext rfl ?_
  let x := H.symm (spherePoint d a v)
  change (Real.exp t*x.1)⁻¹ • Real.exp t • x.2 = _
  simp [mul_inv_rev, mul_smul, Real.exp_ne_zero, sliceMap, x, affineNormalize]

lemma transition_positive (e : PositiveExtension F H) (dir : d.Positive) {v : Space}
    (n : 0 < (H.symm (spherePoint d a v)).1) :
    LocallyInvertible (transition d a H) (0, v) ∧ LocallyInvertible.pos (transition d a H) (0, v) :=
  let ⟨u, i⟩ := affineNormalize_positive (radial_coord_pos d a α v n 0)
  let c := radialChart_ne_zero d (a := a) (0, v)
  let ⟨p, r⟩ := radialChart_positive d dir a (0, v)
  let y := α.inv.locallyInvertible _ c
  let t := u.comp y
  ⟨t.comp p, LocallyInvertible.pos_comp (f := affineNormalize ∘ H.symm) t p
      (LocallyInvertible.pos_comp u y i (preservesOrientation α.inv (e.inverse.positiveAtInfinity)
          c)) r⟩

lemma sliceMap_positive (e : PositiveExtension F H) (dir : d.Positive) {v : Space}
    (n : 0 < (H.symm (spherePoint d a v)).1) :
    LocallyInvertible (sliceMap d a H) v ∧ 0 < (fderiv ℝ (sliceMap d a H) v).det := by
  let m := transition d a H
  obtain ⟨u, i⟩ := transition_positive d a α e dir n
  let A := fderiv ℝ m (0, v)
  let L : Space→L[ℝ]Space := fderiv ℝ (sliceMap d a H) v
  let w := (H.symm (spherePoint d a v)).1
  have j : ∀ t : ℝ, (A (t, 0)).1 = t*w ∧ (A (t, 0)).2 = 0 := by
    have x := u.differentiableAt.hasFDerivAt.comp 0
       ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) v (0 : ℝ)))
    have h := ((Real.hasDerivAt_exp 0).mul_const w).hasFDerivAt.prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (sliceMap d a H v) (0 : ℝ))
    intro t
    have q := DFunLike.congr_fun (x.unique (h.congr_of_eventuallyEq
       (.of_forall fun t => transition_apply d a α t v))) t
    change A (t, 0) = (t*(Real.exp 0*w), 0) at q
    rw [q, Real.exp_zero, one_mul]; exact ⟨rfl, rfl⟩
  have y : sliceMap d a H =
      Prod.snd ∘ m ∘ fun b : Space => ((0 : ℝ), b) :=
    funext fun z => congrArg Prod.snd (transition_apply d a α 0 z) |>.symm
  have l : ContinuousLinearMap.snd ℝ ℝ Space ∘L A ∘L .inr ℝ ℝ Space = L :=
    let x := hasFDerivAt_snd.comp v (u.differentiableAt.hasFDerivAt.comp v
       ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v).prodMk (hasFDerivAt_id v)))
    show _ = fderiv ℝ (sliceMap d a H) v by rw [y]; exact x.fderiv.symm
  change 0 < A.det at i
  rw [det_triangular A (Or.inr (fun t => (j t).2)), (j 1).1, one_mul, l] at i
  have c : 0 < L.det := (mul_pos_iff_of_pos_left n).mp i
  refine ⟨⟨?_, (LocallyInvertible.det_ne_zero_iff_surjective _).mp c.ne'⟩, c⟩
  rw [y]
  exact ((continuousAt_const.prodMk (continuousAt_id (x := v))).eventually u.smoothNear).mono
    fun _ h => (h.comp _ (contDiffAt_const.prodMk contDiffAt_id)).snd

lemma spherePoint_eq_smul {v : Space} (n : 0 < (H.symm (spherePoint d a v)).1) :
    spherePoint d a v = (H.symm (spherePoint d a v)).1 • H (1, sliceMap d a H v) := by
  apply H.symm.injective
  rw [α.inv.ray _ n, H.symm_apply_apply]
  exact Prod.ext ((mul_one _).symm) (smul_inv_smul₀ n.ne' _).symm

lemma sliceMap_injOn {v w : Space} (n : 0 < (H.symm (spherePoint d a v)).1)
    (m : 0 < (H.symm (spherePoint d a w)).1)
    (e : sliceMap d a H v = sliceMap d a H w) : v = w := by
  have g (u : Space) : 0 < euclideanRadius (1, sliceMap d a H u) := radius_slice_pos _
  apply spherePoint_injective d a
  have k := (radius_spherePoint d a v).trans (radius_spherePoint d a w).symm
  conv at k => lhs;arg 1; rw [spherePoint_eq_smul d a α n]
  conv at k => rhs;arg 1; rw [spherePoint_eq_smul d a α m]
  rw [euclideanRadius.smul_of_nonneg n.le, euclideanRadius.smul_of_nonneg m.le, α.radius, α.radius,
      e] at k
  rw [spherePoint_eq_smul d a α m, spherePoint_eq_smul d a α n]
  rw [e, mul_right_cancel₀ (g w).ne' k]

lemma exists_slice_extension (e : PositiveExtension F H) (dir : d.Positive) {C : Set Space}
    (k : IsCompact C) (u : Convex ℝ C) (z : (0 : Space) ∈ C) (n : ∀v ∈ C, 0 <
        (H.symm (spherePoint d a v)).1) :
    ∃ g : Space≃ₜSpace, IsotopyExtension.CompactlyIsotopicToId g ∧
      (g : Space→Space)=ᶠ[𝓝ˢ C] sliceMap d a H :=
  IsotopyExtension.extend_on_convex z k u (fun _ j => (sliceMap_positive d a α e dir (n _ j)).1)
    (sliceMap_positive d a α e dir (n _ z)).2
    (fun _ t _ r => sliceMap_injOn d a α (n _ t) (n _ r))

open Projection.RadialIsotopy in
omit α in
lemma exists_radial_extension {g : Space≃ₜSpace} (p : IsotopyExtension.CompactlyIsotopicToId g) :
    ∃N T : AmbientHomeomorph, RadialIsometry T ∧ PositiveExtension N T ∧
      ∀v : Space, T (1, v) = (euclideanRadius (1, v)/euclideanRadius (1, g v)) •
        ((1, g v) : SpaceTime) := by
  obtain ⟨f, b, u, w, R, k, m⟩ := p
  have i := rayFamily_conicalLift b k m u
  have j := rayFamily_conicalLift b.back k (fun _ _ l => (b.invertible _).bijective.1
      ((b.invertible _).right_inv ..|>.trans (show f _ _ = _ from m _ _ l).symm))
    (funext fun x => (b.invertible 0).bijective.1 ((b.invertible 0).right_inv x |>.trans (congrFun u _).symm))
  obtain ⟨T, N, L, z, h, _⟩ := (InverseUpToScale.normalized_radialEquivalence i j
    (fun p x _ => ⟨1, one_pos, (conicalLift_inverse b p x).1.trans (one_smul _ _).symm⟩)
    (fun p x _ => ⟨1, one_pos, (conicalLift_inverse b p x).2.trans (one_smul _ _).symm⟩)).reach
  exact ⟨_, _, L, z, fun v => by simp [h, Projection.RadialIsotopy.normalize, conicalLift, w]⟩

lemma extension_on_slice {v : Space} (n : 0 < (H.symm (spherePoint d a v)).1) :
    H ((euclideanRadius (1, v)/euclideanRadius (1, sliceMap d a H v)) •
      ((1,sliceMap d a H v):SpaceTime))= liftedChart d a v := by
  have i := spherePoint_eq_smul d a α n
  have h := congrArg euclideanRadius i
  rw [radius_spherePoint, euclideanRadius.smul_of_nonneg n.le, α.radius] at h
  rw [α.ray _ (div_pos (radius_slice_pos _) (radius_slice_pos _))]
  unfold liftedChart
  conv_rhs => rw [i, smul_smul]
  rw [div_eq_mul_inv, show (H.symm (spherePoint d a v)).1 = _
    from (mul_right_cancel₀ (radius_slice_pos _).ne'
      (h.symm.trans (inv_mul_cancel₀ (radius_slice_pos _).ne').symm))]

omit α in
lemma exists_coneChart {C : Set Space} (k : IsCompact C) (u : Convex ℝ C) (z : (0 : Space) ∈ C)
    (dir : d.Positive) :
    ∃ N T : AmbientHomeomorph, RadialIsometry T ∧ PositiveExtension N T ∧ ∀ᶠ v in 𝓝ˢ C,
      T (1, v) = liftedChart d a v := by
  obtain ⟨F, H, b, e, n⟩ := exists_chart_on_compact d a k
  obtain ⟨g, w, y⟩ := exists_slice_extension d a b e dir k u z n
  obtain ⟨M, S, i, j, t⟩ := exists_radial_extension w
  have n' : ∀ᶠ v in 𝓝ˢ C, 0 < (H.symm (spherePoint d a v)).1 := by
    apply eventually_nhdsSet_iff.mpr
    intro p s
    exact ((H.symm.continuous.continuousAt.comp (continuous_spherePoint d
            a).continuousAt).fst).eventually
      (isOpen_Ioi.eventually_mem (n _ s))
  refine ⟨_, _, b.mul i, e.then j, ?_⟩
  filter_upwards [y, n'] with v p h
  rw [Homeomorph.mul_apply, t, p]
  exact extension_on_slice d a b h

end

end OAI.Geometry.Skein.SignedMovie.ConeChart
