import OAI.Geometry.ExoticSphere.BallOperations
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.SignedDisk.Homology
import OAI.Geometry.Skein.TangleCategory

/-!
Hemisphere charts and truncation along aligned cones identify skein evaluation with the graded movie
map.
-/

namespace OAI.Geometry.Skein.SignedDisk

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open _root_.OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord RealizedComplex)
open TangleMovie TangleMovie.Equivariant TangleMovie.ClosedWord

variable {F : Sectors} {D : WordModel F} {M : SignedDisk.MovieEvaluation D}

open Projection Skein
open _root_.OAI.Geometry.Skein.Lee.Khovanov
open _root_.OAI.Geometry.Skein.SignedMovie (LinkPresentation)

def PresentsFilm (r : List BallEvaluation.InputBall) (u : BallEvaluation.ConePresentation)
    (wall : BallEvaluation.FramedSheet)
    {x y : ClosedTangles.ClosedWord} {s : Box} (f : Film s x y) : Prop :=
  (∃ k l p, BallEvaluation.BallRepresentatives r k ∧ PositiveOrderedCones l u.link f.w ∧
    ConeEquivalence p (k.map EmbeddedBall.coneChart) (l.map LocatedLink.translatedChart)
      u.toConeChart (standardChart u.link)
      (BallEvaluation.coordinateSurface wall) f.w) ∧
  GenericEnds f.w s.a s.b ∧ Encloses f.w s.a s.b s.l s.r ∧ RegularSides f.w s.a s.b s.l s.r

lemma PresentsFilm.shows (M : SignedDisk.MovieEvaluation D)
    {r : List BallEvaluation.InputBall} {u : BallEvaluation.ConePresentation}
      {wall : BallEvaluation.FramedSheet}
    {x y : ClosedTangles.ClosedWord} {s : Box} {f : Film s x y} (h : PresentsFilm r u wall f) :
    EvaluatesDrawing u r wall (SignedDisk.movieMap M f) := by
  obtain ⟨⟨k, l, p, hk, hc, hr⟩, hs, hb, hw⟩ := h
  refine ⟨k, hk, l, f.w, p, hc, hr, s.a, s.b, hs, EvaluatesClosed.of_box ?_ hb⟩
  have hroll : RegularEnds.RepresentsOnBox f.w s.a s.b s.l s.r (SignedDisk.movieMap M f) :=
    M.represents f (M.graded f).representative
  exact (OAI.Geometry.Skein.TangleMovie.RegularEnds.RepresentsOnBox.iff_compact hw).mp hroll

def HomologyComparison.labelEquiv (T : HomologyComparison M) {L : FramedLink}
    (u : SignedMovie.LinkPresentation L) :
    D.State u.realization.word ≃ₗ[ℂ] TangleCategory.GradedLabel
      Khovanov.SignedOperations.ballOperations L :=
  (T.equiv u.realization.word).trans (ClosedWord.standardLabelEquiv u)

open scoped DirectSum

theorem HomologyComparison.eval_label (T : HomologyComparison M) {L : FramedLink}
    (d : TangleCategory.BallOperation Khovanov.SignedOperations.ballOperations L)
    (u : SignedMovie.LinkPresentation L)
    {r : List BallEvaluation.InputBall} {X : FilteredComplex} (p : ClosedTangles.RealizedComplex X)
      (z : D.State p.word)
    (i : ClosedWord.InputClasses SignedMovie.standardLabels
      (scriptWithLabels d.d d.g d.input).list.holes r p (T.equiv p.word z))
    {s : Box} (f : Film s p.word u.realization.word) (h : PresentsFilm r u.cone d.d.surface f) :
    totalFraming (r.map BallEvaluation.InputBall.genericLink) = u.cone.link.curve.framingNumber ∧
      DirectSum.of _ d.degree d.value = T.labelEquiv u (M.reduced f ⋄ z) := by
  have hw := h.shows M
  refine ⟨ClosedWord.framing_eq_sum hw, ?_⟩
  have h1 := OAI.Geometry.Skein.TangleMovie.ClosedWord.enclosure_eq i hw
  have e := ExoticSphere.BallOperations.Comparison.ballOperation_eq d.d d.g d.input
  change _ = ClosedWord.standardLabelEquiv u (T.equiv _ _)
  rw [T.film]
  exact (congrArg _ e.symm).trans h1

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open _root_.OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord RealizedComplex)
open TangleMovie TangleMovie.Equivariant TangleMovie.ClosedWord

variable {F : Sectors} {D : WordModel F} {M : SignedDisk.MovieEvaluation D}

open Projection Skein
open _root_.OAI.Geometry.Skein.Lee.Khovanov
open _root_.OAI.Geometry.Skein.SignedMovie (LinkPresentation)

structure NormalizedDiagram (L : FramedLink) where
  u : SignedMovie.LinkPresentation L
  id : u.cone.chart = 1

def NormalizedDiagram.linkLabel {L : FramedLink} (p : NormalizedDiagram L) := p.u.cone.link

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk.ConeMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

open scoped ContDiff _root_.Manifold _root_.Topology
open Set Filter Function Skein
open Projection
open SignedDisk

lemma ambientSpaceDim : Module.finrank ℝ Space = 1+2 := by simp [Space, TransversePlane]

abbrev ambientSpace := FramedFamily.flat Space ambientSpaceDim Space

def link (u : GenericLink) : TangleCategory.Frame ambientSpace :=
  fun x => planeEquiv.toContinuousLinearMap ∘L u.curve.conormal x

lemma surj_link (u : GenericLink) (x : Space) (hx : x ∈ u.curve.support) :
    Surjective (link u x) :=
  planeEquiv.surjective.comp ((u.regular.2 x).rank hx)

lemma mem_link (u : GenericLink) (x : Space) :
    x ∈ TangleCategory.support (link u) ↔ x ∈ u.curve.support := by
  constructor
  · intro h
    by_contra k
    apply h
    rw [link, u.zeroOffSupport x k, ContinuousLinearMap.comp_zero]
  · intro hx h
    obtain ⟨q, hq⟩ := exists_ne (0 : Euclidean 2)
    obtain ⟨y, e⟩ := surj_link u x hx q
    rw [h] at e
    exact hq e.symm

lemma neat_link (u : GenericLink) : TangleCategory.Neat ambientSpace (link u) := by
  apply FramedFamily.neat_iff.mpr
  intro x hx
  obtain ⟨g, s, m, d⟩ := (u.regular.2 x).form ((mem_link u x).mp hx)
  let f : Space → TransversePlane := g ∘ Prod.mk 0
  have c (y : Space) : ContDiffAt ℝ ∞ (Prod.mk (0 : ℝ)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  have sf : ∀ᶠ y in 𝓝 (x : Space), ContDiffAt ℝ ∞ f y :=
    ((c x).continuousAt.eventually s).mono fun y h => h.comp _ (c y)
  refine ⟨planeEquiv ∘ f, sf.mono (fun y h =>
    (planeEquiv.contDiff.contDiffAt.comp _ h).contMDiffAt), ?_⟩
  refine (sf.and ((c x).continuousAt.eventually (m.and d))).mono ?_
  rintro y ⟨a, b, e⟩
  rw [mem_link]
  refine ⟨(map_eq_zero_iff planeEquiv planeEquiv.injective).trans b.symm,
    fun h => ⟨surj_link u y h, ?_⟩⟩
  change mfderiv 𝓘(ℝ, Space) (𝓡 2) _ y = _
  erw [mfderiv_eq_fderiv,
    fderiv_comp _ planeEquiv.differentiableAt (a.differentiableAt (by simp)), planeEquiv.fderiv]
  exact congrArg _ (e h)

def framedCurve (u : GenericLink) : FramedSubmanifold Space Space 1 :=
  FramedFamily.toSheet (neat_link u)

lemma framedCurve_support (u : GenericLink) : (framedCurve u).support = u.curve.support :=
  Set.ext (mem_link u)

open RadialCoordinates

def toSphere (v : Space) : ThreeSphere := direction (euclideanEquiv (1, v))

def toPlane (u : ThreeSphere) : Space :=
  GenericLink.radialCoordinate 0 (euclideanEquiv.symm (u : AmbientSpace))

def hemisphere : Set ThreeSphere := {u | 0 < (euclideanEquiv.symm (u : AmbientSpace)).1}

lemma seq4_ne {x : SpaceTime} (h : 0 < x.1) : euclideanEquiv x ≠ 0 :=
  (map_ne_zero_iff euclideanEquiv euclideanEquiv.injective).mpr fun e => h.ne' (congrArg Prod.fst e)

lemma on_hemisphere (x : SpaceTime) (h : euclideanEquiv x ≠ 0) :
    direction (euclideanEquiv x) ∈ hemisphere ↔ 0 < x.1 := by
  change 0 < (euclideanEquiv.symm _).1 ↔ _
  rw [direction_val h, map_smul, euclideanEquiv.symm_apply_apply]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr h))

lemma toPlane_dir (x : SpaceTime) (h : 0 < x.1) :
    toPlane (direction (euclideanEquiv x)) = GenericLink.radialCoordinate 0 x := by
  rw [toPlane, direction_val (seq4_ne h), map_smul, euclideanEquiv.symm_apply_apply]
  simp [GenericLink.radialCoordinate, smul_smul, seq4_ne h]

lemma toSphere_toPlane (u : ThreeSphere) (h : u ∈ hemisphere) :
    toSphere (toPlane u) = u := by
  let x := euclideanEquiv.symm (u : AmbientSpace)
  change 0 < x.1 at h
  apply Subtype.ext
  have e : (1, toPlane u) = x.1⁻¹ • x := Prod.ext
    (inv_mul_cancel₀ h.ne').symm (by change GenericLink.radialCoordinate 0 x = _; simp [GenericLink.radialCoordinate])
  rw [toSphere, direction_val (seq4_ne one_pos), e, map_smul, show euclideanEquiv x =
      u from euclideanEquiv.apply_symm_apply _]
  simp [norm_smul, abs_of_pos h, h.ne']

def hemisphereChart : Manifold.SmoothPartialEquiv Space (Euclidean 3) Space ThreeSphere where
  toFun := toSphere
  invFun := toPlane
  source := univ
  target := hemisphere
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (euclideanEquiv.symm.continuous.comp continuous_subtype_val).fst
  map_source' _ _ := (on_hemisphere _ (seq4_ne one_pos)).mpr one_pos
  map_target' _ _ := trivial
  left_inv' v _ := (toPlane_dir (1, v) one_pos).trans (by simp [GenericLink.radialCoordinate])
  right_inv' := toSphere_toPlane
  contMDiffOn_toFun v _ :=
    ((smooth_direction (seq4_ne (x := (1,v)) one_pos)).comp v <|
      (euclideanEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt).contMDiffWithinAt
  contMDiffOn_invFun u h :=
    ((GenericLink.smoothAt_radialCoordinate h).contMDiffAt.comp u <|
      (euclideanEquiv.symm.contDiff.contMDiff.comp coe_smooth).contMDiffAt).contMDiffWithinAt

def boundaryLink (u : GenericLink) : FramedLink where
  sheet := (framedCurve u).pushforward hemisphereChart
  closed := by
    change IsClosed (hemisphereChart '' (univ ∩ (framedCurve u).support))
    rw [univ_inter, framedCurve_support]
    exact (u.regular.1.image (continuous_iff_continuousAt.mpr
      fun _ => hemisphereChart.continuousAt trivial)).isClosed

private lemma sndT (p : SphereCylinder) :
    mfderiv 𝓘(ℝ, CylinderModel) (𝓡 3) (Prod.snd : SphereCylinder → ThreeSphere) p =
    (show CylinderModel →L[ℝ] Euclidean 3 from ContinuousLinearMap.snd ℝ ℝ (Euclidean 3)) := by
  have h := mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := p)
  rw [← modelWithCornersSelf_prod] at h
  exact h

theorem frame_dir (L : FramedLink) (x : AmbientSpace) (p : x ≠ 0) :
    L.cone.frame x = (L.sheet.frame (direction x)).comp (mfderiv (𝓡 4) (𝓡 3) direction x) := by
  have t : x ∈ radial.target := p
  rw [FramedLink.cone, FramedSubmanifold.pushforward_frame _ _ t]
  apply Eq.symm
  rw [show direction = Prod.snd ∘ radial.symm from rfl,
    mfderiv_comp x ?_ (radial.symm.mdifferentiableAt (by simp) t), sndT]
  · ext v : 1; rfl
  apply ContMDiffAt.mdifferentiableAt _ (n:=∞) (by simp)
  change ContMDiffAt 𝓘(ℝ, CylinderModel) (𝓡 3) ∞ (Prod.snd : SphereCylinder → ThreeSphere) _
  suffices h :
      ContMDiff 𝓘(ℝ, CylinderModel) (𝓡 3) ∞ (Prod.snd : SphereCylinder →
          ThreeSphere) from h.contMDiffAt
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

lemma pin_deriv {x : SpaceTime} (hx : 0 < x.1) :
    fderiv ℝ (GenericLink.radialCoordinate 0) x =
      hemisphereChart.symm.tangent (direction (euclideanEquiv x)) ∘L
        mfderiv (𝓡 4) (𝓡 3) direction (euclideanEquiv x) ∘L
          euclideanEquiv.toContinuousLinearMap := by
  have e : (toPlane ∘ (direction ∘ euclideanEquiv)) =ᶠ[𝓝 x] GenericLink.radialCoordinate 0 :=
    (continuousAt_fst.eventually (lt_mem_nhds hx)).mono toPlane_dir
  have d : (direction ∘ euclideanEquiv) x ∈ hemisphereChart.target :=
    (on_hemisphere x (seq4_ne hx)).mpr hx
  have vi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Space) toPlane ((direction ∘ euclideanEquiv) x) :=
    hemisphereChart.symm.mdifferentiableAt (by simp) d
  have di := (smooth_direction (seq4_ne hx)).mdifferentiableAt (by simp)
  have s : MDifferentiableAt 𝓘(ℝ, SpaceTime) (𝓡 4) euclideanEquiv x :=
    euclideanEquiv.differentiableAt.mdifferentiableAt
  erw [← e.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp _ vi (di.comp _ s), mfderiv_comp _ di s,
    mfderiv_eq_fderiv, euclideanEquiv.fderiv]
  rfl

lemma copy_cone (u : GenericLink) (x : SpaceTime) :
    (BallEvaluation.coordinateSurface (boundaryLink u).cone).AgreeAt (u.Cone 0) x := by
  by_cases hx : 0 < x.1
  · have a := (on_hemisphere x (seq4_ne hx)).mpr hx
    refine FramedSurface.AgreeAt.trans ?_ (GenericLink.radial_pullback hx).symm
    constructor
    · change euclideanEquiv x ∈ (boundaryLink u).cone.support ↔ GenericLink.radialCoordinate 0 x ∈
        u.curve.support
      rw [(boundaryLink u).mem_cone (seq4_ne hx)]
      erw [(framedCurve u).mem_pushforward hemisphereChart a, framedCurve_support,
          ← toPlane_dir x hx]
      rfl
    · change planeEquiv.symm.toContinuousLinearMap ∘L
          (boundaryLink u).cone.frame (euclideanEquiv x) ∘L euclideanEquiv.toContinuousLinearMap =
        u.curve.conormal (GenericLink.radialCoordinate 0 x) ∘L fderiv ℝ (GenericLink.radialCoordinate 0) x
      erw [frame_dir _ _ (seq4_ne hx), (framedCurve u).pushforward_frame hemisphereChart a,
          ← toPlane_dir x hx, pin_deriv hx]
      refine ContinuousLinearMap.ext (fun v => ?_)
      exact planeEquiv.symm_apply_apply _
  · refine FramedSurface.AgreeAt.trans ((BallEvaluation.zeroOffSupport_coordinateSurface _).copy ?_)
      ((GenericLink.zeroOffSupport_cone _ _).copy (fun k => hx (GenericLink.shell k).1)).symm
    change euclideanEquiv x ∉ (boundaryLink u).cone.support
    by_cases h : euclideanEquiv x = 0
    · rw [h]
      exact (boundaryLink u).zero_not_mem_cone
    · rw [(boundaryLink u).mem_cone h]
      exact fun m => hx ((on_hemisphere _ h).mp ((framedCurve u).pushforward_sub_target
            hemisphereChart m))

def linkChart (u : GenericLink) : BallEvaluation.PresentsLink (boundaryLink u) where
  link := u
  chart := 1
  locallyInvertible _ _ := LocallyInvertible.id
  surface := BallEvaluation.coordinateSurface (boundaryLink u).cone
  regularCone := BallEvaluation.regularCone _
  radial := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => LocallyInvertible.id⟩
  positiveAtInfinity := positiveAtInfinity_id
  pullsBack x := PullsBackAt.make' (copy_cone u x)
  surface_eq := rfl

def normalizedDiagram (u : GenericLink) : NormalizedDiagram (boundaryLink u) where
  u := SignedMovie.LinkPresentation.ofCone (linkChart u)
  id := rfl

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

open scoped ContDiff _root_.Manifold _root_.Topology
open Set Filter Function Skein
open Projection
open SignedDisk

open Projection.BallEvaluation

def center (a : Port) : SpaceTime := euclideanEquiv.symm (a.chart 0)

def RadialPort (a : Port) : Prop :=
  (center a).1 = 0 ∧
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in 𝓝 (0 : AmbientSpace), a.chart x = a.chart 0 + r • x

def LeftOf (a b : Port) : Prop :=
  (center a).2.1 < (center b).2.1

def OrderedCones (ports : List Port) (S : FramedSheet) : Prop :=
  (∀ x ∈ S.support, 0 < x 0) ∧ ports.Pairwise LeftOf ∧ ∀ a ∈ ports, RadialPort a

lemma radialPort {a : Port} {c : SpaceTime} {r : ℝ} (t : c.1 = 0) (p : 0 < r)
    (chart : ∀ᶠ x in 𝓝 (0 : AmbientSpace), a.chart x = euclideanEquiv c + r • x) :
    RadialPort a ∧ center a = c := by
  have e : a.chart 0 = euclideanEquiv c := by rw [chart.self_of_nhds, smul_zero, add_zero]
  have f : center a = c := by rw [center,e,euclideanEquiv.symm_apply_apply]
  exact ⟨⟨by rw [f, t], _, p, e.symm ▸ chart⟩, f⟩

variable {n : ℕ} {l : Fin n → FramedLink} {L : FramedLink}

lemma input_chart_germ {t : InputBall} {g : Projection.EmbeddedBall} (a : t.Represents g)
    {r : ℝ} (f : ∀ᶠ x in 𝓝 (0 : AmbientSpace), t.port.chart x = t.port.chart 0 + r • x) :
    ∀ᶠ x in 𝓝 (0 : SpaceTime), g.chart x = center t.port + r • x := by
  have n : Tendsto euclideanEquiv (𝓝 0) (𝓝 0) := by
    simpa using! euclideanEquiv.continuous.tendsto 0
  have j : (g.chart : SpaceTime→SpaceTime) =ᶠ[𝓝 0] BallEvaluation.coordinateMap t.port.chart :=
    eventually_nhdsSet_iff.mp a.1 _ (euclideanRadius.zero.le.trans zero_le_one)
  exact (j.and (n.eventually f)).mono fun x ⟨i, k⟩ => by
    rw [i, BallEvaluation.coordinateMap, k, map_add, map_smul, euclideanEquiv.symm_apply_apply,
        center]

def inputCone (t : InputBall) : LocatedLink := (t.genericLink, (center t.port).2)

lemma matching {t : InputBall} {g : Projection.EmbeddedBall} (a : t.Represents g)
    (h : t.presentation.chart = 1) (b : RadialPort t.port) :
    ConeChart.Matches (1 : Projection.AmbientHomeomorph) g.coneChart
      (inputCone t).translatedChart := by
  obtain ⟨time, r, pos, f⟩ := b
  refine ⟨?_, _, inv_pos.mpr pos, ?_⟩
  · exact congrArg (fun c : ParametrizedCone => c.link) a.2
  refine ((tendsto_smul_zero r⁻¹).eventually (input_chart_germ a f)).mono ?_
  intro x e
  change x + GenericLink.vertex (center t.port).2 = g.chart (g.cone.chart (r⁻¹ • x))
  rw [a.2, h]
  change _ = g.chart (r⁻¹ • x)
  rw [e, smul_inv_smul₀ pos.ne', add_comm (center t.port)]
  exact congrArg (x + ·) (Prod.ext time.symm rfl)

lemma match_all {ts : List InputBall} {gs : List Projection.EmbeddedBall}
    (choices : BallRepresentatives ts gs) (a : ∀ t ∈ ts, t.presentation.chart = 1 ∧
        RadialPort t.port) :
    List.Forall₂ (ConeChart.Matches (1 : Projection.AmbientHomeomorph))
      (gs.map EmbeddedBall.coneChart) ((ts.map inputCone).map LocatedLink.translatedChart) := by
  induction choices with
  | nil => exact .nil
  | cons x _ ih =>
    obtain ⟨h, b⟩ := a _ List.mem_cons_self
    exact .cons (matching x h b) (ih (fun _ i => a _ (List.mem_cons_of_mem _ i)))

variable {ts : List InputBall} {u : ConePresentation} {S : FramedSheet}

lemma compatiblePorts (v : ValidSheet u ts S)
    (x : ∀ t ∈ ts, t.presentation.chart = 1) (y : u.chart = 1)
    (l : ConeMovie.OrderedCones (ts.map InputBall.port) S) :
    PositiveOrderedCones (ts.map inputCone) u.link (coordinateSurface S) ∧
      ∃ gs, BallRepresentatives ts gs ∧ ConeEquivalence 1 (gs.map EmbeddedBall.coneChart)
        ((ts.map inputCone).map LocatedLink.translatedChart)
        u.toConeChart (standardChart u.link) (coordinateSurface S) (coordinateSurface S) := by
  obtain ⟨gs, ch⟩ := exists_representatives ts
  have cuff :
      MatchesCharts 1 (gs.map EmbeddedBall.coneChart)
        ((ts.map inputCone).map LocatedLink.translatedChart)
      u.toConeChart (standardChart u.link) :=
    ⟨match_all ch (fun t i => ⟨x t i, l.2.2 _ (List.mem_map_of_mem i)⟩),
      rfl, by rw [y]; rfl, fun _ _ => LocallyInvertible.id⟩
  refine ⟨⟨?_, fun x i => l.1 (euclideanEquiv x) i⟩, gs, ch, cuff, PullsBackAt.refl _⟩
  have coat := cuff.conicalSurface (v.ballPresentation ch).1.conicalSurface
  rw [show (coordinateSurface S).pullback (1 : Projection.AmbientHomeomorph) =
      coordinateSurface S from FramedSurface.pullback_id _] at coat
  have order := List.pairwise_map.mp l.2.1
  exact coat.orderedCones (List.pairwise_map.mpr order)

def pair (t : InputBall) : Port × FramedLink := (t.port, t.link)

lemma ports (d : BallDiagram l L)
    (a : ts.map pair = List.ofFn fun i => (d.ball i, l i)) :
    ts.map InputBall.port = List.ofFn d.ball := by
  have e := congrArg (List.map Prod.fst) a
  rw [List.map_map, List.map_ofFn] at e
  exact e

lemma valid (d : BallDiagram l L)
    (a : ts.map pair = List.ofFn fun i => (d.ball i, l i)) (b : u.rimLink = L) :
    ValidSheet u ts d.surface := by
  subst L
  have e := ports d a
  have m {t : InputBall} (h : t ∈ ts) : ∃ i, t.port = d.ball i ∧ t.link = l i := by
    have k : pair t ∈ ts.map pair := List.mem_map_of_mem h
    rw [a] at k
    obtain ⟨i, w⟩ := List.mem_ofFn.mp k
    exact ⟨i, congrArg Prod.fst w.symm, congrArg Prod.snd w.symm⟩
  apply ValidSheet.holds
  · intro t h
    obtain ⟨i, p, q⟩ := m h
    apply Collar.ok
    · rw [p]; exact d.center_not_mem _
    · rw [p, q]; exact d.collar _
  · intro t h
    obtain ⟨i, p, _⟩ := m h
    rw [p]
    exact d.interior _
  · have d' : (ts.map InputBall.port).Pairwise (fun x y => Disjoint x.body y.body) := by
      rw [e]
      exact List.pairwise_ofFn.mpr fun _ _ z => d.disjoint_balls z.ne
    have pw := List.pairwise_map.mp d'
    exact pw
  · exact d.outer_collar
  · have f : InputBall.interiors ts = ⋃ p ∈ ts.map InputBall.port, p.inside := by
      ext; simp [InputBall.interiors]
    have z : InputBall.interiors ts = d.ballInteriors := by
      rw [f, e]
      ext; simp [PuncturedSurface.ballInteriors]
    rw [z]
    exact d.compact_exterior

end

/-! ## Finding `PresentsFilm` cuts -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped ContDiff _root_.Manifold _root_.Topology
open Set Filter Function Skein
open Projection
open SignedDisk

open TangleMovie TangleMovie.Equivariant TangleMovie.RegularEnds
open _root_.OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord RealizedComplex)
open Projection.BallEvaluation

variable {W : FramedSurface} {a b l r : ℝ}

lemma large (h : Projection.AdmissibleMovie W a b) :
    ∀ᶠ r in atTop, Encloses W a b (-r) r ∧ -r < r := by
  obtain ⟨l, t, i, s⟩ := Encloses.exists_bounds h.regularSlab
  filter_upwards [eventually_gt_atTop (-l), eventually_gt_atTop t] with r u v
  have k : -r < l := by linarith
  exact ⟨⟨fun x m => k.trans (s.1 x m), fun x m => (s.2 x m).trans v⟩,
    k.trans (i.trans v)⟩

lemma sideBound_edges (h : Projection.AdmissibleMovie W a b) (s : Encloses W a b l r) (w : l < r) :
    Equivariant.RegularSides W a b l r ∧ Projection.BoundaryReadings W a b l r
      (closedWord (W.slice a)) (closedWord (W.slice b)) := by
  have j := boundaryStrands_of_empty_fiber (vacancy_left s.1)
  have k := boundaryStrands_of_empty_fiber (vacancy_right s.2)
  have d : Equivariant.RegularSides W a b l r := ⟨h, w, j.regularSide, k.regularSide⟩
  refine ⟨d, ?_⟩
  obtain ⟨_, _, f, hf⟩ :=
    RepresentsOnBox.exists_representation (RegularSides.of_compact d).regularBox
  have o := hf.boundary
  cases j.boundary_eq o.west d.time_lt.le
  cases k.boundary_eq o.east d.time_lt.le
  have read (t) (m : t ∈ Icc a b) (x : Lee.Khovanov.ClosedTangles.ClosedWord)
      (y : HorizontalReading W t l r x) :
      x = closedWord (W.slice t) :=
    ClosedReading.eq_closedWord ⟨_, _, fun v i => ⟨s.1 (t, v) ⟨m, i⟩, s.2 (t, v) ⟨m, i⟩⟩, y⟩
  rw [← read _ (left_mem_Icc.mpr d.time_lt.le) _ o.south,
    ← read _ (right_mem_Icc.mpr d.time_lt.le) _ o.north]
  exact o

lemma timeRegular {stems : List LocatedLink} {m : GenericLink}
    (h : PositiveOrderedCones stems m W) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, GenericEnds W a b ∧ Projection.AdmissibleMovie W a b ∧
      LocatedLink.concatenatedWord stems = closedWord (W.slice a) ∧ closedWord m.curve =
        closedWord (W.slice b) := by
  obtain ⟨_, p⟩ := h.exists_limitingMap
  obtain ⟨_, _, _, _, q⟩ := h.exists_orderedFamily
  exact (q.genericEnds.and p).mono fun a ⟨left, right⟩ => (left.and right).mono fun b ⟨s, c⟩ =>
    ⟨s, s.still q.toConicalMovie.upperCompactAt,
      (h.ends p).1.symm.trans c.ends.1, (h.ends p).2.symm.trans c.ends.2⟩

variable {n : ℕ} {rims : Fin n → FramedLink} {L : FramedLink}
variable {ts : List InputBall} {x : Lee.Khovanov.ClosedTangles.ClosedWord}

lemma cut (d : BallDiagram rims L) (q : NormalizedDiagram L)
    (a : ts.map pair = List.ofFn fun i => (d.ball i, rims i))
    (t : ∀ c ∈ ts, c.presentation.chart = 1)
    (word : x = concatenatedWord (ts.map InputBall.genericLink))
    (line : ConeMovie.OrderedCones (List.ofFn d.ball) d.surface) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ r in atTop,
      ∃ f : Film ⟨a, b, -r, r⟩ x q.u.realization.word,
        f.w = coordinateSurface d.surface ∧ PresentsFilm ts q.u.cone d.surface f := by
  obtain ⟨h, gs, c, k⟩ := compatiblePorts (valid d a rfl) t q.id ((ports d a).symm ▸ line)
  refine (timeRegular h).mono fun a vb => vb.mono ?_
  rintro b ⟨s, st, g, j⟩
  refine (large st).mono ?_
  rintro r ⟨broad, wide⟩
  obtain ⟨si, o⟩ := sideBound_edges st broad wide
  rw [LocatedLink.concatenatedWord, List.map_map] at g
  have bot := word.trans g
  have top := q.u.word_eq.trans j
  rw [← bot, ← top] at o
  exact ⟨⟨_, (RegularSides.of_compact si).regularBox, o⟩, rfl, ⟨gs, _, _, c, h, k⟩, s, broad, si⟩

end

end

end

end OAI.Geometry.Skein.SignedDisk.ConeMovie

namespace OAI.Geometry.Skein.SignedDisk.ConeMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped ContDiff _root_.Manifold _root_.Topology
open Set Filter Function Skein
open Projection
open SignedDisk

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open TangleMovie TangleMovie.Equivariant
open _root_.OAI.Geometry.Skein.Lee.Khovanov
open _root_.OAI.Geometry.Skein.SignedMovie (LinkPresentation)
open Projection.BallEvaluation
open _root_.OAI.Geometry.Skein.Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord RealizedComplex)

variable {F : Sectors} {D : WordModel F} {M : SignedDisk.MovieEvaluation D}

structure PortLabel extends TangleCategory.Label Khovanov.SignedOperations.ballOperations where
  normalizedDiagram : NormalizedDiagram boundaryLink

structure LabeledWord (D : WordModel F) where
  word : ClosedTangles.ClosedWord
  state : D.State word

variable (T : HomologyComparison M)

def LabeledWord.unit : LabeledWord D := ⟨ClosedTangles.emptyWord, F.simple.one _⟩

def LabeledWord.stack (a b : LabeledWord D) : LabeledWord D :=
  ⟨a.word.cat b.word, tensorState T.link a.state b.state⟩

def PortLabel.labeledWord (a : PortLabel) : LabeledWord D :=
  ⟨a.normalizedDiagram.u.realization.word, (T.labelEquiv a.normalizedDiagram.u).symm
      (DirectSum.of _ a.g a.x)⟩

def fold (args : List PortLabel) : LabeledWord D :=
  (args.map (PortLabel.labeledWord T)).foldr (LabeledWord.stack T) LabeledWord.unit

def framedLink (a : PortLabel) : GenericLink := a.normalizedDiagram.linkLabel

variable {L : FramedLink}

def labels (d : TangleCategory.BallOperation Khovanov.SignedOperations.ballOperations L) :
    List (TangleCategory.Label Khovanov.SignedOperations.ballOperations) :=
  List.ofFn fun i => ⟨d.l i, d.g i, d.input i⟩

abbrev DecoratedPort := DiskReading.Slot (NormalizedEvaluation.ballData SignedMovie.standardLabels)

def label (t : DecoratedPort) : TangleCategory.Label Khovanov.SignedOperations.ballOperations :=
  ⟨t.link, t.deg, t.label⟩

def portLink (t : DecoratedPort) : Port × FramedLink := (t.port, t.link)

lemma bundle {tacks : List DecoratedPort} {args : List PortLabel}
    (e : tacks.map label = args.map PortLabel.toLabel) :
    ∃ ts X, ∃ p : ClosedTangles.RealizedComplex X, ∃ z : D.State p.word,
      ts.map pair = tacks.map portLink ∧
      ts.map InputBall.genericLink = args.map framedLink ∧
      (∀ t ∈ ts, t.presentation.chart = 1) ∧
      p.word = concatenatedWord (ts.map InputBall.genericLink) ∧
      fold T args = ⟨p.word, z⟩ ∧
      ClosedWord.InputClasses SignedMovie.standardLabels tacks ts p (T.equiv _ z) := by
  induction tacks generalizing args with
  | nil =>
    cases args with
    | nil =>
      refine ⟨[], _, ClosedTangles.RealizedComplex.vacuum, F.simple.one _, rfl,
          rfl, by simp, rfl, rfl, ?_⟩
      have u := T.unit
      change T.equiv ClosedTangles.RealizedComplex.vacuum.word (F.simple.one _) =
        ClosedWord.unit at u
      rw [u]
      exact .nil
    | cons => cases e
  | cons t tacks ih =>
    cases args with
    | nil => cases e
    | cons a args =>
      obtain ⟨eq, et⟩ := List.cons.inj e
      obtain ⟨ts, X, p, z, e1, e2, k, word, w, b⟩ := ih et
      obtain ⟨lab, u⟩ := a
      change label t = lab at eq
      subst lab
      let first := (PortLabel.mk _ u)
      let ts' := u.u.inputBall t.port :: ts
      let z' := tensorState T.link (first.labeledWord T).state z
      refine ⟨ts', _, u.u.realization.pair p, z', congrArg (List.cons _) e1,
        congrArg (List.cons _) e2, ?_, ?_, ?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨u.id, k⟩
      · exact congrArg₂ _ u.u.word_eq word
      · exact congrArg (LabeledWord.stack T (first.labeledWord T)) w
      · have solve := T.pair (first.labeledWord T).state z
        change T.equiv (u.u.realization.pair p).word z' = _ at solve
        rw [solve]
        exact .cons t u.u _ ((T.labelEquiv u.u).apply_symm_apply _).symm b

def TruncationFormula (d : TangleCategory.BallOperation Khovanov.SignedOperations.ballOperations L)
    (q : NormalizedDiagram L) (args : List PortLabel) (s : LabeledWord D) :
    Prop :=
  ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ r in atTop,
    ∃ f : Film ⟨a, b, -r, r⟩ s.word q.u.realization.word,
      f.w = coordinateSurface d.d.surface ∧ GenericEnds f.w a b ∧ Encloses f.w a b (-r) r ∧
      totalFraming (args.map framedLink) = q.linkLabel.curve.framingNumber ∧
      DirectSum.of _ d.degree d.value = T.labelEquiv q.u (M.reduced f ⋄ s.state)

def Formula : Prop :=
  ∀ {L} (d : TangleCategory.BallOperation Khovanov.SignedOperations.ballOperations L)
    (q : NormalizedDiagram L) (args : List PortLabel)
    (s : LabeledWord D), ConeMovie.OrderedCones (List.ofFn d.d.ball) d.d.surface →
    labels d = args.map PortLabel.toLabel → fold T args = s →
    TruncationFormula T d q args s

lemma formula : Formula T := by
  intro L d q args s hline e z
  have t : (scriptWithLabels d.d d.g d.input).list.holes.map label = labels d := List.map_ofFn
  obtain ⟨ts, _, p, y, e1, e2, id, w, u, k⟩ := bundle T (t.trans e)
  rw [← z, u]
  refine (cut d.d q (e1.trans List.map_ofFn) id w hline).mono fun _ m =>
    m.mono fun _ n => n.mono ?_
  rintro _ ⟨f, i, j⟩
  exact ⟨f, i, j.2.1, j.2.2.1, e2 ▸ T.eval_label d q.u p y k f j⟩

def Graded : Prop :=
  ∀ {L} (u : SignedMovie.LinkPresentation L) (g : Degree) (z : D.State u.realization.word),
    (∃ x, DirectSum.of _ g x = T.labelEquiv u z) ↔
      Morita.Homogeneous (g + (0, u.cone.link.curve.framingNumber)) z

lemma graded : Graded T := by
  intro L u g z
  rw [T.gr]
  have h := OAI.Geometry.Skein.TangleMovie.ClosedWord.homogeneous_labelEquiv_iff
    OAI.Geometry.Skein.SignedMovie.standardLabels (t := u) (j := g) (y := T.equiv _ z)
  refine h.trans ?_
  unfold ClosedWord.HasFramedDegree
  rw [quantumShift_zero, add_zero]
  rfl

open Lee.Diagram

private lemma gl_eq {x y : ClosedTangles.ClosedWord} {i j : Degree} (a : ClosedWord.cycles x i)
    (b : ClosedWord.cycles y j)
    (p : x = y) (q : i = j)
    (e : ∀ {u v}, Word.Similar u v → ∀ w, a.val u w = b.val v w) :
    ClosedWord.transport p (ClosedWord.cycleClass a) = ClosedWord.cycleClass b := by
  cases p
  cases q
  have eq : a=b := Subtype.ext <| Matrix.ext fun _ _ => e ⟨rfl,rfl⟩ _
  subst b
  rfl

lemma pair_stack_unit {x : ClosedTangles.ClosedWord} (g : ClosedWord.Kh x) :
    ClosedWord.transport (Word.cat_nil x) (ClosedWord.pair x ClosedTangles.emptyWord g
        ClosedWord.unit) = g := by
  let e := ClosedWord.transport (Word.cat_nil x)
  suffices h :
      e.toLinearMap.comp ((ClosedWord.pair x ClosedTangles.emptyWord).flip ClosedWord.unit) =
        LinearMap.id from
    LinearMap.congr_fun h g
  apply ClosedWord.ext_on_cycles
  intro i u
  change ClosedWord.transport _ (ClosedWord.pair x ClosedTangles.emptyWord (ClosedWord.cycleClass u)
      (ClosedWord.cycleClass ClosedWord.unitCycle)) = ClosedWord.cycleClass u
  rw [ClosedWord.pair_class]
  apply gl_eq _ _ _ (add_zero _)
  intro j k sim w
  have unique (a b : ClosedTangles.emptyWord.State) : a = b :=
    ClosedTangles.emptyWord.state_ext (Subsingleton.elim ..) rfl
  have h : ∀ i j, ClosedWord.unitCycle.val i j = 1 := by
    intro i j
    have eq : i = j := unique i j
    classical
    rw [eq]
    exact Matrix.one_apply_eq _
  change gradedTensor 0 u.val ClosedWord.unitCycle.val j w = _
  have second : ClosedTangles.emptyWord.firstState ClosedTangles.emptyWord w = w := unique _ _
  erw [gradedTensor_zero_apply, x.tail_same sim, h, second, mul_one]

private lemma labeledWord_eq {x y : ClosedTangles.ClosedWord} {a : D.State x} {b : D.State y}
    (p : x = y)
    (h : ClosedWord.transport p (T.equiv x a) = T.equiv y b) :
    LabeledWord.mk x a = LabeledWord.mk y b := by
  cases p
  exact congrArg _ ((T.equiv _).injective h)

lemma stack_unit (a : LabeledWord D) : LabeledWord.stack T a LabeledWord.unit = a := by
  obtain ⟨x, u⟩ := a
  apply labeledWord_eq T (Word.cat_nil x)
  change ClosedWord.transport _ (T.equiv _ (tensorState T.link u
        (F.simple.one (D.reduced ClosedTangles.emptyWord)))) = _
  erw [T.pair, T.unit]
  exact pair_stack_unit _

end

end OAI.Geometry.Skein.SignedDisk.ConeMovie
