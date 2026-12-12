import OAI.Geometry.Skein.DiskReading

/-!
Carry a sector into a spherical shell and transport its sheet and input balls to a ball diagram.
-/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink
open DiskReading RadialCoordinates
open scoped Arc
open OAI.Geometry.Skein.ProductCharts (prod)
variable {S : Ambient} (T : FramedTube S.X)
variable {R : ℝ} (h : R < 1)
variable (P : AxisChart) (l : ℝ) (a : Arc)
namespace AxisChart

/-- Computations are on a **single** embedded transverse solid torus on all spheres. -/
def rimLink (E : BoundaryLink R) : FramedLink where
  sheet := E.link.pushforward P.embedding
  closed := by
    let h : E.link.support ⊆ P.embedding.source := P.total.symm ▸ subset_univ _
    change IsClosed (P.embedding '' (_ ∩ _)); rw [Set.inter_eq_right.mpr h]; exact (E.compact.image_of_continuousOn (P.embedding.continuousOn.mono h)).isClosed

lemma rimLink_support (E : BoundaryLink R) :
    (P.rimLink E).sheet.support = P.embedding '' E.link.support := by
  change P.embedding '' (P.embedding.source ∩ _) = _; rw [P.total, univ_inter]

lemma rimLink_frame (E : BoundaryLink R) (x : OpenSolidTorus) (v) :
    (P.rimLink E).sheet.frame (P.embedding x) (P.embedding.tangent x v) = E.link.frame x v :=
  E.link.pushforward_frame_apply _ (P.total.symm ▸ Set.mem_univ _) v

def radialChart :
    Manifold.SmoothPartialEquiv (ℝ×SolidTorusModel) AmbientSpace (ℝ×OpenSolidTorus) AmbientSpace :=
  P.polarChart.trans (ofLinearEquiv (radialDilation l))

lemma radialChart_affine (p : ℝ × OpenSolidTorus) :
    P.radialChart l p = radialDilation l (P.polarChart p) := rfl

lemma radialChart_fun (p : ℝ × OpenSolidTorus) :
    P.radialChart l p = RadialCoordinates.radial (p.1+l, P.embedding p.2) :=
  radialDilation_radial l (p.1, P.embedding p.2)

@[simp] lemma radialChart_source : (P.radialChart l).source = univ := by simp [radialChart]

lemma radialChart_frame (E : BoundaryLink R) (x : ℝ×OpenSolidTorus) (v : ℝ×SolidTorusModel) :
    (P.rimLink E).cone.frame (P.radialChart l x) ((P.radialChart l).tangent x v) =
      E.link.frame x.2 v.2 := by
  rw [P.radialChart_affine]
  unfold radialChart
  rw [P.polarChart_apply, tangent_trans _ _ (show x ∈ (P.radialChart l).source by rw [P.radialChart_source]; trivial), tangent_ofLinearEquiv]
  have k :=
    DFunLike.congr_fun (cyl_pull (P.rimLink E) l (P.polarChart x)) (P.polarChart.tangent x v)
  refine k.trans ?_
  rw [polarChart, tangent_trans _ _ (show x ∈ P.polarChart.source by rw [P.polarChart_source]; trivial), ContinuousLinearMap.comp_apply,
    ProductCharts.tangent_prod (refl ℝ ℝ) P.embedding (p := x) (show _ from ⟨trivial, P.total.symm ▸ Set.mem_univ x.2⟩)]
  let f := prod (refl ℝ ℝ) P.embedding
  refine ((P.rimLink E).cone_frame (f x).1 _ _).trans (P.rimLink_frame E x.2 _)

/-- Incl lower, upper computed before grading. -/
def radialRegion (I : Set ℝ) (V : Set OpenSolidTorus) := P.radialChart l '' (I ×ˢ V)

lemma timeBlock_mem {I V} {u} : P.radialChart l u ∈ radialRegion P l I V ↔ u ∈ I×ˢ V :=
  (P.radialChart l).injOn_source.mem_image_iff (P.radialChart_source l|>.symm ▸ subset_univ _)
    (by simp)

-- The shifted coordinate map on an actual sector in X.
def sectorChart (u : Arc) := (P.sectorToBall T u.mid).trans (ofLinearEquiv (radialDilation l))

@[simp] lemma sectorChart_source :
    (P.sectorChart T l a).source = (restrictedChart T a.mid).target := by
  simp [sectorChart]

lemma sectorChart_pos (u : PreservesOrientation T P) :
    S.orientation.PreservesOrientation ℬ (P.sectorChart T l a) :=
  S.orientation.preservesOrientation_comp (u a.mid) (dilation_positive l)

lemma sectorChart_fun {z} (h : z ∈ chartDomain a.mid) :
    P.sectorChart T l a (restrictedChart T a.mid z) = P.radialChart l z := by
  rw [sectorChart, trans_apply, P.sectorToBall_apply T h]; rfl
include h
lemma product_subset_chart : a.extent ×ˢ closedTube R ⊆ chartDomain a.mid :=
  fun _x p => ⟨a.extent_subset_angleDomain p.1, lt_of_le_of_lt p.2 h⟩

lemma sectorChart_wall : a.closedSector T R ⊆ (P.sectorChart T l a).source := by
  rw [a.closedSector_eq_image T]; rintro x ⟨y, i, rfl⟩
  rw [sectorChart_source]; exact (restrictedChart T a.mid).mem_target (restrictedChart_coverage T a.mid _ (product_subset_chart h a i))

lemma image_closedSector :
    P.sectorChart T l a '' a.closedSector T R = P.radialRegion l a.extent (closedTube R) := by
  rw [a.closedSector_eq_image T, image_image]
  apply EqOn.image_eq
  intro z p; exact P.sectorChart_fun T l a (product_subset_chart h a p)

omit h in
lemma floor_charts : a.openSector T R = a.path T '' (a.interiorInterval ×ˢ openTube R) := by
  ext x; constructor
  · rintro ⟨⟨t, p⟩, ⟨i, q⟩, rfl⟩; change t ∈ a.openArc at i; obtain ⟨t, j, rfl⟩ := i; exact ⟨(t, p), ⟨j, q⟩, rfl⟩
  rintro ⟨⟨t, p⟩, ⟨i, q⟩, rfl⟩; exact ⟨(Circle.exp t, p), ⟨mem_image_of_mem _ i, q⟩, rfl⟩

lemma image_openSector :
    P.sectorChart T l a '' a.openSector T R = P.radialRegion l a.interiorInterval (openTube R) := by
  rw [floor_charts T a, image_image]; apply EqOn.image_eq; intro z p
  exact P.sectorChart_fun T l a (product_subset_chart h a ⟨Ioo_subset_Icc_self p.1,
        openTube_subset_closedTube _ p.2⟩)

omit h in
lemma product_frame (B : BoundaryLink R) {x} (u : x ∈ chartDomain a.mid) (v : ℝ × SolidTorusModel) :
    (B.torusSheet T).frame (restrictedChart T a.mid x) ((restrictedChart T a.mid).tangent x v) =
      B.link.frame x.2 v.2 :=
  B.read_angle (T := T) (s := a) (subset_chart_source T _ u) v

omit h in
lemma pullback_cone_frame (B : BoundaryLink R) {x} (u : x ∈ (restrictedChart T a.mid).target) :
    ((P.rimLink B).cone.frame (P.sectorChart T l a x)).comp ((P.sectorChart T l a).tangent x) =
      (B.torusSheet T).frame x := by
  rw [← (restrictedChart T a.mid).apply_symm_apply u]
  have j := (restrictedChart T a.mid).mem_source u
  generalize (restrictedChart T a.mid).symm x = z at *
  let D := restrictedChart T a.mid
  have v : (D.trans (P.sectorChart T l a)).tangent z=(P.radialChart l).tangent z := tangent_congr _ _ <|
    (D.open_source.eventually_mem j).mono fun x e => P.sectorChart_fun T l a (restrictedChart_source _ _ ▸ (show x ∈ _ from e))
  rw [tangent_trans D _ (show z ∈ (D.trans (P.sectorChart T l a)).source from ⟨j,
          (show D z ∈ (P.sectorChart T l a).source from
    (P.sectorChart_source T l a).symm ▸ D.mem_target j)⟩)] at v
  have hp := restrictedChart_source T a.mid ▸ j
  apply DFunLike.ext
  intro w; obtain ⟨p, rfl⟩ := (D.tangentIso j).surjective w
  have hz := DFunLike.congr_fun v p
  change (P.rimLink B).cone.frame _ _ = _
  rw [P.sectorChart_fun _ _ _ hp]; exact (congrArg _ hz).trans ((P.radialChart_frame l B z p).trans (product_frame T a B hp p).symm)

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink
open DiskReading RadialCoordinates
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable (a : Arc) (l : ℝ)
variable {x : AmbientSpace}

/-- Closed inner rim to closed outer rim. -/
def closedShell := (roundPort (a.hi+l)).body \ (roundPort (a.lo+l)).inside
/-- Free interior. -/
def openShell := (roundPort (a.hi+l)).inside \ (roundPort (a.lo+l)).body

lemma openShell_subset_closedShell : openShell a l ⊆ closedShell a l :=
  sdiff_subset_sdiff (roundPort _).inside_sub (roundPort _).inside_sub

lemma closedShell_ne_zero (p : x ∈ closedShell a l) : x ≠ 0 :=
  fun g => p.2 (g ▸ (roundPort_center (a.lo+l)) ▸ (roundPort (a.lo+l)).center_inside ℬ)

lemma closedShell_radial {p : SphereCylinder} :
    radial p ∈ closedShell a l ↔ p.1 ∈ Icc (a.lo+l) (a.hi+l) := by
  simp only [closedShell, Set.mem_sdiff, radial_mem_body, radial_mem_inside, not_lt, mem_Icc]; exact and_comm

lemma openShell_radial {p : SphereCylinder} :
    radial p ∈ openShell a l ↔ p.1 ∈ Ioo (a.lo+l) (a.hi+l) := by
  simp only [openShell, Set.mem_sdiff, radial_mem_body, radial_mem_inside, not_le, mem_Ioo]; exact and_comm

lemma innerBall_subset : (roundPort (a.lo+l)).body ⊆ (roundPort (a.hi+l)).inside := by
  rw [body_roundPort, inside_roundPort]; exact Metric.closedBall_subset_ball (Real.exp_lt_exp.mpr (by linarith [a.pos]))

variable (P : AxisChart)
namespace AxisChart

/-- Where the solid torus piece goes. -/
def closedImage (R : ℝ) := P.radialRegion l a.extent (closedTube R)

def openImage (R : ℝ) := P.radialRegion l a.interiorInterval (openTube R)

lemma closedImage_closed : IsClosed (P.closedImage a l R) :=
  ((isCompact_Icc.prod (compact_closedTube _)).image_of_continuousOn
      ((P.radialChart l).continuousOn.mono ((radialChart_source ..).symm ▸ subset_univ _))).isClosed

lemma isOpen_openImage : IsOpen (P.openImage a l R) :=
  (P.radialChart l).isOpen_image (isOpen_Ioo.prod (isOpen_openTube R))
    ((radialChart_source ..).symm ▸ subset_univ _)

lemma openImage_subset_closedImage : P.openImage a l R ⊆ P.closedImage a l R :=
  image_mono (Set.prod_mono Ioo_subset_Icc_self (openTube_subset_closedTube R))

lemma radialChartClosedShell {p} : P.radialChart l p ∈ closedShell a l ↔ p.1 ∈ a.extent := by
  rw [P.radialChart_fun, closedShell_radial]; simp

lemma radialChartOpenShell {p} : P.radialChart l p ∈ openShell a l ↔ p.1 ∈ a.interiorInterval := by
  rw [P.radialChart_fun, openShell_radial]; simp

lemma closedImage_closedShell : P.closedImage a l R ⊆ closedShell a l := by
  rintro _ ⟨q, i, rfl⟩; exact (P.radialChartClosedShell a l).mpr i.1

lemma openImage_openShell : P.openImage a l R ⊆ openShell a l := by
  rintro _ ⟨q, i, rfl⟩; exact (P.radialChartOpenShell a l).mpr i.1

lemma cone_frame_vanishes {x} (g : x ∈ closedShell a l) (E : BoundaryLink R)
    (u : x ∉ P.closedImage a l R) :
    (P.rimLink E).cone.frame x = 0 := (P.rimLink E).cone.frame_zero_off_support _ (by
  intro k
  let y := radial.symm x
  have j : y.1 ∈ Icc (a.lo+l) (a.hi+l) :=
    (closedShell_radial a l).mp ((radial.apply_symm_apply (y := x)
          (show _ from closedShell_ne_zero a l g)).symm ▸ g)
  have e : y.2∈ P.embedding '' E.link.support := by rw [← rimLink_support]; exact ((P.rimLink E).mem_cone (closedShell_ne_zero a l g)).1 k
  obtain ⟨v, t, V⟩ := e
  refine u ⟨(y.1-l, v), ⟨⟨by linarith [j.1], by linarith [j.2]⟩, openTube_subset_closedTube _
        (E.support_subset t)⟩, ?_⟩
  rw [P.radialChart_fun]; dsimp only; rw [sub_add_cancel, V]
  exact radial.apply_symm_apply (show x ∈ radial.target from closedShell_ne_zero a l g))

variable {E D : BoundaryLink R} {a} (f : Region.Filling (sector T h a E D))

def transportedSheet := f.sheet.pushforward (P.sectorChart T l a)

open Classical in
def choiceFrame (z : AmbientSpace) : AmbientSpace →L[ℝ] Euclidean 2 :=
  if z ∈ (roundPort (a.lo+l)).inside then (P.rimLink E).cone.frame z else
  if z ∉ (roundPort (a.hi+l)).body then (P.rimLink D).cone.frame z else
  if z ∈ P.closedImage a l R then (P.transportedSheet l f).frame z else 0

lemma frame_middle (y : AmbientSpace) (q : y ∈ P.closedImage a l R) :
    P.choiceFrame l f y = (P.transportedSheet l f).frame y := by
  have u := P.closedImage_closedShell a l q; rw [choiceFrame, ite_eq_right u.2, ite_eq_right (not_not.mpr u.1), ite_eq_left q]

lemma frame_zero (u : x ∈ closedShell a l) (q : x ∉ P.closedImage a l R) :
    P.choiceFrame l f x = 0 := by
  rw [choiceFrame, ite_eq_right u.2, ite_eq_right (not_not.mpr u.1), ite_eq_right q]

lemma frame_inner (p : x ∈ (roundPort (a.lo+l)).inside) :
    P.choiceFrame l f x = (P.rimLink E).cone.frame x :=
  ite_eq_left p

lemma frame_outer (p : x ∉ (roundPort (a.hi+l)).body) :
    P.choiceFrame l f x = (P.rimLink D).cone.frame x := by
  rw [choiceFrame, ite_eq_right fun q => p ((roundPort _).inside_sub
        (innerBall_subset a l ((roundPort _).inside_sub q))), ite_eq_left p]

variable {x' : S.X}

include h in
lemma agrees_with_cone (F : BoundaryLink R) (g : x' ∈ a.closedSector T R)
    (u : f.frame =ᶠ[𝓝 x'] (F.torusSheet T).frame) :
    (P.transportedSheet l f).frame =ᶠ[𝓝 (P.sectorChart T l a x')] (P.rimLink F).cone.frame := by
  have i := P.sectorChart_wall T h l a g
  apply ((P.sectorChart T l a).eventually_iff_comp i).2; filter_upwards [(P.sectorChart T l a).open_source.mem_nhds i, u] with y p q
  exact DFunLike.ext _ _ fun x => by
    obtain ⟨v, rfl⟩ := ((P.sectorChart T l a).tangentIso p).surjective x
    exact (f.sheet.pushforward_frame_apply _ p v).trans (DFunLike.congr_fun (q.trans
      (P.pullback_cone_frame T l a F ((P.sectorChart_source T l a) ▸ p)).symm) v)

lemma arrive (p : x ∈ (roundPort (a.lo+l)).body) :
    P.choiceFrame l f =ᶠ[𝓝 x] (P.rimLink E).cone.frame := by
  by_cases u : x ∈ (roundPort (a.lo+l)).inside
  · exact ((roundPort _).inside_open.eventually_mem u).mono fun _ => P.frame_inner l f
  have v := innerBall_subset a l p
  suffices e :
      ∀ᶠ y in 𝓝 x, y ∈ P.closedImage a l R → (P.transportedSheet l f).frame y =
        (P.rimLink E).cone.frame y by
    filter_upwards [(roundPort _).inside_open.mem_nhds v, e] with y i j
    by_cases w : y ∈ (roundPort (a.lo+l)).inside; exact P.frame_inner l f w
    have r : y ∈ closedShell a l := ⟨(roundPort _).inside_sub i, w⟩
    by_cases q : y ∈ P.closedImage a l R
    · exact (P.frame_middle l f y q).trans (j q)
    exact (P.frame_zero l f r q).trans (P.cone_frame_vanishes a l r E q).symm
  by_cases i : x ∈ P.closedImage a l R; swap
  · exact ((P.closedImage_closed a l).isOpen_compl.eventually_mem i).mono fun _ j q => (j q).elim
  obtain ⟨⟨t, v⟩, k, Z⟩ := i
  rw [← Z, P.radialChart_fun, radial_mem_body] at p
  have w : t=a.lo := by dsimp only at p; linarith [k.1.1]
  subst t
  let y := a.path T (a.lo, v)
  have s : y∈ a.closedSector T R := by rw [a.closedSector_eq_image T]; exact mem_image_of_mem _ k
  have j : faceAngle T y = a.endL :=
    faceAngle_standard T (product_subset_source T h ⟨trivial, (show v ∈ closedTube R from k.2)⟩)
  have p := f.collar y ⟨s, fun k => a.endL_notMem_openArc (j ▸ ((mem_openSector T h a).1 k).2)⟩
  rw [BoundaryLink.frame_left T h a E D j] at p
  rw [← Z, ← P.sectorChart_fun T l a (product_subset_chart h a k)]
  exact (P.agrees_with_cone l f E s p).mono fun _ d _ => d

lemma frame_near_outer (u : x ∉ (roundPort (a.hi+l)).inside) :
    P.choiceFrame l f =ᶠ[𝓝 x] (P.rimLink D).cone.frame := by
  by_cases p : x ∈ (roundPort (a.hi+l)).body; swap
  · exact ((roundPort _).body_closed.isOpen_compl.eventually_mem p).mono fun _ => P.frame_outer l f
  have v : x ∉ (roundPort (a.lo+l)).body := fun t => u (innerBall_subset a l t)
  suffices e :
      ∀ᶠ y in 𝓝 x, y ∈ P.closedImage a l R → (P.transportedSheet l f).frame y =
        (P.rimLink D).cone.frame y by
    filter_upwards [(roundPort _).body_closed.isOpen_compl.mem_nhds v, e] with y i j
    by_cases w : y ∈ (roundPort (a.hi+l)).body; swap; exact P.frame_outer l f w
    have r : y ∈ closedShell a l := ⟨w, fun e => i ((roundPort _).inside_sub e)⟩
    by_cases q : y ∈ P.closedImage a l R
    · exact (P.frame_middle l f y q).trans (j q)
    exact (P.frame_zero l f r q).trans (P.cone_frame_vanishes a l r D q).symm
  by_cases i : x ∈ P.closedImage a l R; swap
  · exact ((P.closedImage_closed a l).isOpen_compl.eventually_mem i).mono fun _ j q => (j q).elim
  obtain ⟨⟨t, v⟩, k, Z⟩ := i
  rw [← Z, P.radialChart_fun, radial_mem_inside, not_lt] at u
  have w : t=a.hi := by dsimp only at u; linarith [k.1.2]
  subst t
  let y := a.path T (a.hi, v)
  have s : y∈ a.closedSector T R := by rw [a.closedSector_eq_image T]; exact mem_image_of_mem _ k
  have j : faceAngle T y = a.endR :=
    faceAngle_standard T (product_subset_source T h ⟨trivial, (show v ∈ closedTube R from k.2)⟩)
  have p := f.collar y ⟨s, fun k => a.endR_notMem_openArc (j ▸ ((mem_openSector T h a).1 k).2)⟩
  rw [BoundaryLink.frame_right T h a E D j] at p
  rw [← Z, ← P.sectorChart_fun T l a (product_subset_chart h a k)]
  exact (P.agrees_with_cone l f D s p).mono fun _ d _ => d

lemma mem_openImage (q : x ∈ openShell a l) (w : P.choiceFrame l f x ≠ 0) :
    x ∈ P.openImage a l R := by
  have i : x∈P.closedImage a l R := by by_contra u; exact w (P.frame_zero l f (openShell_subset_closedShell a l q) u)
  rw [P.frame_middle l f _ i, (P.transportedSheet l f).frame_ne] at w
  obtain ⟨p, i, rfl⟩ := i
  have t := (P.radialChartOpenShell a l).mp q
  refine mem_image_of_mem _ ⟨t, ?_⟩
  by_contra v
  let x := restrictedChart T a.mid p
  have u : x∈ a.closedSector T R := by rw [a.closedSector_eq_image T]; exact mem_image_of_mem _ i
  have k : x ∉ openRegion T R :=
    fun q => v ((mem_openRegion_iff (p := (Circle.exp p.1, p.2)) T h
          (product_subset_source T h ⟨trivial, i.2⟩)).1 q)
  have m := f.collar x ⟨u, fun t => k (a.openSector_subset_openRegion T t)⟩
  rw [← P.sectorChart_fun T l a (product_subset_chart h a i)] at w
  exact (f.sheet.frame_ne.mpr ((f.sheet.mem_pushforward_apply _ (P.sectorChart_wall T h l a u)).1
        w)) (m.trans (BoundaryLink.boundaryFrame_vanishes T h a E D k)).self_of_nhds

lemma transportedSheet_germ (p : x ∈ P.openImage a l R) :
    P.choiceFrame l f =ᶠ[𝓝 x] (P.transportedSheet l f).frame :=
  ((P.isOpen_openImage a l).eventually_mem p).mono fun y i => P.frame_middle l f y
    (P.openImage_subset_closedImage a l i)

def shellSheet := FramedSubmanifold.ofLocalFrames (d := 2) (P.choiceFrame l f) fun x w => by
  by_cases p : x ∈ (roundPort (a.lo+l)).body
  · exact ⟨(P.rimLink E).cone, P.arrive l f p⟩
  by_cases u : x ∈ (roundPort (a.hi+l)).inside
  · exact ⟨P.transportedSheet l f, P.transportedSheet_germ l f (P.mem_openImage l f ⟨u, p⟩ w)⟩
  exact ⟨(P.rimLink D).cone, P.frame_near_outer l f u⟩

lemma closedImage_frame (y : AmbientSpace) (p : y ∈ P.closedImage a l R) :
    (P.shellSheet l f).frame y = (P.transportedSheet l f).frame y :=
  P.frame_middle l f y p

lemma closedShell_support :
    ((P.shellSheet l f).support ∩ closedShell a l) = P.sectorChart T l a '' (f.sheet.support ∩
        a.closedSector T R) := by
  ext x; constructor
  · rintro ⟨p, g⟩
    have i : x ∈ P.closedImage a l R := by by_contra i; exact p (P.frame_zero l f g i)
    have j := (P.shellSheet l f).frame_ne.mpr p; rw [P.closedImage_frame l f x i, (P.transportedSheet l f).frame_ne] at j
    obtain ⟨x, k, rfl⟩ :=
      (P.image_closedSector T h l a).symm ▸ (show x ∈ P.radialRegion l a.extent
          (closedTube R) from i)
    exact ⟨x, ⟨(f.sheet.mem_pushforward_apply _ (P.sectorChart_wall T h l a k)).1 j, k⟩, rfl⟩
  rintro ⟨x, i, rfl⟩; have p : P.sectorChart T l a x ∈ P.closedImage a l R := (show _ ∈ P.radialRegion l a.extent (closedTube R) from (P.image_closedSector T h l a) ▸ (Set.mem_image_of_mem _ i.2))
  refine ⟨(P.shellSheet l f).frame_ne.mp ?_, P.closedImage_closedShell a l p⟩
  rw [P.closedImage_frame l f _ p, (P.transportedSheet l f).frame_ne]; exact (f.sheet.mem_pushforward_apply _ (P.sectorChart_wall T h l a i.2)).2 i.1

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink
open DiskReading RadialCoordinates
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1}
variable (a : Arc) (l : ℝ)
variable (P : AxisChart) (q : P.PreservesOrientation T)
namespace AxisChart

open Classical in
def transportPort (p : EmbeddedBall S.orientation) : EmbeddedBall ℬ :=
  if ok : p.body ⊆ (P.sectorChart T l a).source then p.place (P.sectorChart T l a)
    (P.sectorChart_pos T l a q) ok else roundPort (a.lo+l)

lemma transportPort_eq (p : EmbeddedBall S.orientation)
    (ok : p.body ⊆ (P.sectorChart T l a).source) :
    (P.transportPort a l q p) = p.place (P.sectorChart T l a) (P.sectorChart_pos T l a q) ok :=
      dite_eq_left ok

def transportSlot (p : SeparatingCut.Slot S) : DiskReading.Slot S.ballData :=
  ⟨P.transportPort a l q p.port, p.link, p.deg, p.label⟩

@[simp] lemma transportSlot_port (p : SeparatingCut.Slot S) :
    (P.transportSlot a l q p).port = P.transportPort a l q p.port := rfl

lemma transportSlot_part {p p' : SeparatingCut.Slot S} (u : p.port.body ⊆
      (P.sectorChart T l a).source)
    (v : p'.port.body ⊆ (P.sectorChart T l a).source) (e : p.Apart p') :
    (P.transportSlot a l q p).Apart (P.transportSlot a l q p') := by
  rw [DiskReading.Slot.Apart, transportSlot_port, transportSlot_port,
      P.transportPort_eq a l q p.port u, P.transportPort_eq a l q p'.port v,
    EmbeddedBall.place_body, EmbeddedBall.place_body]; apply Set.disjoint_left.mpr
  rintro x ⟨s, i, rfl⟩ ⟨t, k, E⟩; cases (P.sectorChart T l a).injOn_source (v k) (u i) E; exact Set.disjoint_left.mp e i k

variable {E D : BoundaryLink R} {a} (f : Region.Filling (sector T h a E D))

lemma transportSlot_sub {p : SeparatingCut.Slot S} (k : p ∈ f.slots) :
    p.port.body ⊆ (P.sectorChart T l a).source :=
  (f.slots_in k).trans ((a.openSector_subset_closedSector T).trans (P.sectorChart_wall T h l a))

lemma transportSlot_closedImage {p : SeparatingCut.Slot S} (k : p ∈ f.slots) :
    (P.transportSlot a l q p).port.body ⊆ P.openImage a l R := by
  rw [transportSlot_port, P.transportPort_eq a l q _ (P.transportSlot_sub l f k), EmbeddedBall.place_body, openImage, ← P.image_openSector T h l a]; exact image_mono (f.slots_in k)

lemma transportSlot_matches {p : SeparatingCut.Slot S} (k : p ∈ f.slots) :
    (P.transportSlot a l q p).Matches (P.shellSheet l f) := by
  refine DiskReading.Slot.Matches.congr _ ?_ fun _ i => (P.transportedSheet_germ l f
      (P.transportSlot_closedImage l q f k i)).symm
  have u := P.transportSlot_sub l f k

  have pport :
      (P.transportSlot a l q p).port = p.port.place (P.sectorChart T l a)
        (P.sectorChart_pos T l a q) u :=
    P.transportPort_eq a l q _ u
  let m := f.matchSlots p k
  constructor
  · rw [pport]
    exact fun e => m.omitted ((f.sheet.mem_pushforward_apply _
          (u (EmbeddedBall.center_body S.orientation p.port))).mp e)
  · intro z hz hn
    have i :=
      (P.transportSlot a l q p).port.chart.open_source.mem_nhds
        ((P.transportSlot a l q p).port.disk_subset_source hz)
    rw [pport] at i ⊢
    filter_upwards [i, m.collar z hz hn] with w k j
    exact (PuncturedSurface.ball_comp _ _ _ (show w ∈ (p.port.chart.trans _).source from k)).trans j

lemma transportSlot_many :
    (f.slots.map (P.transportSlot a l q)).Pairwise DiskReading.Slot.Apart := by
  apply List.pairwise_map.mpr
  exact f.apart.imp_of_mem fun v w p => P.transportSlot_part a l q (P.transportSlot_sub l f v)
    (P.transportSlot_sub l f w) p

-- The opening slot.
def inputBall (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j) : DiskReading.Slot S.ballData :=
  ⟨roundPort l, P.rimLink E, j, x⟩

variable (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j)

lemma inputBall_matches :
    (P.inputBall (S := S) (E := E) (a.lo+l) j x).Matches (P.shellSheet l f) := by
  constructor
  · change (roundPort (a.lo+l)).center ℬ ∉ _
    rw [roundPort_center]; change ¬ P.choiceFrame l f 0 ≠ 0; rw [P.frame_inner l f (by rw [inside_roundPort]; simp [Real.exp_pos])]
    exact mt ((P.rimLink E).cone.frame_ne.mp) (P.rimLink E).zero_not_mem_cone
  · intro z hz hn
    let p := roundPort (a.lo+l)
    have g :=
      (p.chart.continuousAt (p.disk_subset_source hz)).eventually
        (P.arrive l f (mem_image_of_mem _ hz))
    filter_upwards [g] with w ew
    change (P.choiceFrame l f (radialDilation _ w)).comp (tangent (ofLinearEquiv _) w) = _
    rw [show P.choiceFrame l f (radialDilation (a.lo+l) w) = (P.rimLink E).cone.frame
        (radialDilation (a.lo+l) w) from ew,
      tangent_ofLinearEquiv]; exact cyl_pull (P.rimLink E) _ w

def inputBalls : List (DiskReading.Slot S.ballData) :=
  f.slots.map (P.transportSlot a l q) ++ [P.inputBall (S := S) (E := E) (a.lo+l) j x]

lemma inputBalls_apart : (P.inputBalls l q f j x).Pairwise DiskReading.Slot.Apart := by
  apply List.pairwise_append.mpr
  refine ⟨P.transportSlot_many l q f, by simp, ?_⟩; intro p i z k; replace k := List.mem_singleton.mp k; subst z
  obtain ⟨p, u, rfl⟩ := List.mem_map.mp i
  exact Set.disjoint_left.mpr fun y t => (P.openImage_openShell a l
      (P.transportSlot_closedImage l q f u t)).2

lemma inputBalls_body {p} (i : p ∈ P.inputBalls l q f j x) :
    p.port.body ⊆ (roundPort (a.hi+l)).inside := by
  rcases List.mem_append.mp i with k|k
  · obtain ⟨p, u, rfl⟩ := List.mem_map.mp k; exact fun x t => (P.openImage_openShell a l (P.transportSlot_closedImage l q f u t)).1
  replace k := List.mem_singleton.mp k; subst p; exact innerBall_subset a l

lemma inputBalls_match {p} (i : p ∈ P.inputBalls l q f j x) : p.Matches (P.shellSheet l f) := by
  rcases List.mem_append.mp i with k|k
  · obtain ⟨p, u, rfl⟩ := List.mem_map.mp k; exact P.transportSlot_matches l q f u
  exact (List.mem_singleton.mp k).symm ▸ P.inputBall_matches l f j x

lemma holes_transportSlot :
    slotInteriors (f.slots.map (P.transportSlot a l q)) = P.sectorChart T l a '' SeparatingCut.holes
      f.slots := by
  ext y; rw [slotInteriors_mem]; constructor
  · rintro ⟨z, i, g⟩; obtain ⟨p, t, rfl⟩ := List.mem_map.mp i
    rw [P.transportSlot_port, P.transportPort_eq _ _ q _ (P.transportSlot_sub l f t),
        EmbeddedBall.place_inside] at g
    obtain ⟨x, s, rfl⟩ := g; exact ⟨x, (mem_holes _).2 ⟨p, t, s⟩, rfl⟩
  rintro ⟨x, q', rfl⟩; obtain ⟨p, t, g⟩ := (mem_holes _).1 q'
  refine ⟨P.transportSlot a l q p, List.mem_map.mpr ⟨_, t, rfl⟩, ?_⟩
  rw [P.transportSlot_port, P.transportPort_eq _ _ q _ (P.transportSlot_sub l f t), EmbeddedBall.place_inside]; exact mem_image_of_mem _ g

lemma holes_inputBalls :
    slotInteriors (P.inputBalls l q f j x) = P.sectorChart T l a '' SeparatingCut.holes f.slots ∪
      (roundPort (a.lo+l)).inside := by
  rw [inputBalls, slotInteriors_append, slotInteriors_one, P.holes_transportSlot]; rfl

lemma puncturedSheet_image :
    ((P.shellSheet l f).support ∩ (slotInteriors (P.inputBalls l q f j x))ᶜ) ∩
      (roundPort (a.hi+l)).body = P.sectorChart T l a '' (f.sheet.support ∩ f.puncturedRegion) := by
  have w : ∀ {y}, y ∈ a.closedSector T R →
      (P.sectorChart T l a y ∈ P.sectorChart T l a '' SeparatingCut.holes f.slots ↔ y ∈ SeparatingCut.holes f.slots) :=
    fun {_} p => (P.sectorChart T l a).injOn_source.mem_image_iff ((holes_subset _).trans (f.bodies.trans ((a.openSector_subset_closedSector T).trans (P.sectorChart_wall T h l a))))
      (P.sectorChart_wall T h l a p)
  ext y; rw [P.holes_inputBalls]
  constructor
  · rintro ⟨⟨i, t⟩, g⟩
    obtain ⟨x, k, rfl⟩ :=
      P.closedShell_support l f ▸ (show y ∈ (P.shellSheet l f).support ∩
          closedShell a l from ⟨i, g, t ∘ Or.inr⟩)
    exact mem_image_of_mem _ ⟨k.1, k.2, fun e => t (.inl ((w k.2).2 e))⟩
  rintro ⟨x, p, rfl⟩; have u : P.sectorChart T l a x ∈ (P.shellSheet l f).support ∩ closedShell a l := (P.closedShell_support l f).symm ▸ mem_image_of_mem _ ⟨p.1, p.2.1⟩
  exact ⟨⟨u.1, fun t => t.elim (fun g => p.2.2 ((w p.2.1).1 g)) u.2.2⟩, u.2.1⟩

lemma compact_puncturedSheet :
    IsCompact (((P.shellSheet l f).support ∩ (slotInteriors (P.inputBalls l q f j x))ᶜ) ∩
        (roundPort (a.hi+l)).body) := by
  rw [P.puncturedSheet_image]; exact f.bound.image_of_continuousOn ((P.sectorChart T l a).continuousOn.mono
    ((Set.inter_subset_right.trans sdiff_subset).trans (P.sectorChart_wall T h l a)))

variable (a) in
lemma finalBody : (roundPort (a.hi + -a.hi)).body = closedDisk 4 := by
  rw [body_roundPort, add_neg_cancel, Real.exp_zero]

variable (a) in
lemma finalInside : (roundPort (a.hi + -a.hi)).inside = disk 4 := by
  rw [inside_roundPort, add_neg_cancel, Real.exp_zero]

lemma valid_ballDiagram :
    IsFilling (P.rimLink D) (P.inputBalls (-a.hi) q f j x) (P.shellSheet (-a.hi) f) where
  apart := P.inputBalls_apart _ q f ..
  compact := by rw [← finalBody a]; exact P.compact_puncturedSheet _ q f ..
  matching _ i := P.inputBalls_match _ q f j x i
  outerCollar z t := P.frame_near_outer (-a.hi) f ((finalInside a).symm ▸ t)
  fits t i := finalInside a ▸ P.inputBalls_body (-a.hi) q f j x i

def ballDiagram : DiskReading.Filling S.ballData (P.rimLink D) :=
  ⟨P.inputBalls (-a.hi) q f j x, P.shellSheet (-a.hi) f, P.valid_ballDiagram q f j x⟩

lemma ballDiagram_sheet : (P.ballDiagram q f j x).sheet = P.shellSheet (-a.hi) f := rfl

lemma ballDiagram_inputs : (P.ballDiagram q f j x).holes = P.inputBalls (-a.hi) q f j x := rfl

end AxisChart

end

end OAI.Geometry.Skein.Sector.Meridian.Transport
