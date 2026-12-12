import OAI.Geometry.ExoticSphere.Disk.RegularRadii

/-!
Adapted time coordinates and axial rescalings control the local charts around coupons.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

abbrev pairWind := tubular Manifold.Orientation.realOrientation

def axialCoordinates (p : Solid) := (axisCoord p, radial p)

lemma axisCoordRadial_zero : axialCoordinates 0 = ((0 : ℝ), (0 : Skein.Euclidean 2)) :=
  Prod.ext rfl radial_zero

lemma axisCoordRadial_pos :
    Manifold.Orientation.PreservesOrientation spaceOrientation pairWind axialCoordinates := by
  have h := (doubleBoundary.plus_det _).mp (doubleBoundary_plus (0 : Fin 2))
  rw [show doubleBoundary.frame (0 : Fin 2) = Boundary.signedFrame
      true from Boundary.pins_frame ..] at h
  have p := Manifold.Orientation.positive_axis_signed
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _ rfl h.ne'
  rw [Manifold.Orientation.withSign_yes _ h] at p
  rw [show axialCoordinates = _ from funext fun x =>
    show axialCoordinates x = (axisCoord x, Boundary.signedFrame true (normalCoords x)) from
      Prod.ext rfl (radial_baton x),
      pairWind,tubular,Manifold.Orientation.leftFirst,Manifold.Orientation.withSign_yes _ (by decide)]
  exact positive_assoc_xyz.comp
    ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.realOrientation).prod (positive_zip2.comp p))

lemma axisCoordRadial_injective : Injective axialCoordinates := by
  intro x y h
  apply splitCoords.injective
  have k := congrArg Prod.fst h; have l := congrArg Prod.snd h
  refine Prod.ext ?_ k
  exact (Boundary.signedFrame true).injective
    ((radial_baton x).symm.trans (l.trans (radial_baton y)))

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

abbrev pairRead (g : M.X → Skein.Euclidean 2) (a : M.X → ℝ) (y : M.X) :=
  (a y, g y)

def TimeAt (o : Orientation.Field M) (g : M.X → Skein.Euclidean 2) (a : M.X → ℝ) (x : M.X) :=
  Manifold.Orientation.PreservesOrientationAt o pairWind (pairRead g a) x ∧ pairRead g a x =
    axialCoordinates 0

structure AdaptedChart (o : Orientation.Field M) (g : M.X → Skein.Euclidean 2) (x : M.X)
    (f : Solid → M.X) : Prop where
  center : f 0 = x
  pos : Manifold.Orientation.PreservesOrientationAt spaceOrientation o f (0 : Solid)
  read : g ∘ f =ᶠ[𝓝 0] radial

variable {x : M.X} {f : Solid → M.X} {a : M.X → ℝ}

lemma headed_axis [T2Space M.X] (o : Orientation.Field M) (w : Frame M)
    (t : CompactFraming M w) (k : x ∈ TangleCategory.support w) :
    ∃ f : ℝ → M.X, f 0 = x ∧ SmoothAt R M f 0 ∧ CompatibleOrientation
      Manifold.Orientation.realOrientation o w f 0 := by
  obtain ⟨F, h, p, rfl⟩ := t.orientedLoop o k
  obtain ⟨s, _, rfl⟩ := spin_bij.surjOn (mem_univ p)
  let e := ((Manifold.Orientation.positive_real_add s).comp spin_positive).pointwise (0 : ℝ)
  refine ⟨_, ?_, (LocalDiffeoAt.smoothAt e.regular).comp_smoothMap (h.smoothAt _),
      (h.head _).pre (h.smoothAt _) e⟩
  simp

lemma timeAt [T2Space M.X] (o : Orientation.Field M)
    (k : x ∈ TangleCategory.support m.red) (q : DefiningMap M m.red g) :
    ∃ a, TimeAt o g a x := by
  obtain ⟨f, rfl, s, h⟩ := headed_axis o _ m.compactFramingRed k
  obtain ⟨a, t, e⟩ := (h.imm s).ret
  have j := q _ k
  refine ⟨a, (CompatibleOrientation.leftInverse_iff t s e j.smoothAt j.jet h.ribbonFamily.kill).mp
      h, ?_⟩
  rw [axisCoordRadial_zero]
  exact Prod.ext e.eq_of_nhds j.zero

lemma TimeAt.adaptedChart (t : TimeAt o g a x) :
    ∃ f, AdaptedChart o g x f ∧ a ∘ f =ᶠ[𝓝 0] axisCoord := by
  have h : LocalDiffeoAt M (R.prod (TangleCategory.Euclidean 2)) (pairRead g a) x := t.1.regular
  let f := h.inv ∘ axialCoordinates
  have p : Manifold.Orientation.PreservesOrientationAt pairWind o h.inv (axialCoordinates 0) :=
    t.2 ▸ (t.1.of_comp_right (((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ h.left.symm))
  have yin : pairRead g a ∘ h.inv =ᶠ[𝓝 (axialCoordinates 0)] id := t.2 ▸ h.right
  have e : pairRead g a ∘ f =ᶠ[𝓝 0] axialCoordinates :=
    yin.comp_tendsto (LocalDiffeoAt.smoothAt (axisCoordRadial_pos.regular (0 : Solid))).continuous
  exact ⟨f, ⟨(congrArg h.inv t.2.symm).trans h.left.eq_of_nhds,
    (axisCoordRadial_pos.pointwise (0 : Solid)).comp p, e.fun_comp Prod.snd⟩,
    e.fun_comp Prod.fst⟩

lemma adaptedChart [T2Space M.X] (o : Orientation.Field M)
    (k : x ∈ TangleCategory.support m.red) (q : DefiningMap M m.red g) :
    ∃ f, AdaptedChart o g x f :=
  let ⟨_, t⟩ := timeAt o k q; let ⟨_, s, _⟩ := t.adaptedChart; ⟨_, s⟩

namespace AdaptedChart
variable (s : AdaptedChart o g x f)
include s

lemma regular : LocalDiffeoAt ambientSpace M f (0 : Solid) := s.pos.regular

lemma smoothAt : SmoothAt ambientSpace M f (0 : Solid) := s.regular.smoothAt

lemma pair_eq (k : a ∘ f =ᶠ[𝓝 0] axisCoord) :
    pairRead g a ∘ f =ᶠ[𝓝 0] axialCoordinates := by
  filter_upwards [k, s.read] with y d e using Prod.ext d e

lemma time_of (k : a ∘ f =ᶠ[𝓝 0] axisCoord) :
    TimeAt o g a x := by
  rw [← s.center]
  exact ⟨s.pos.of_comp_right ((axisCoordRadial_pos.pointwise (0 : Solid)).germ (s.pair_eq k).symm),
    (s.pair_eq k).eq_of_nhds⟩

lemma time : ∃ a, TimeAt o g a x ∧ a ∘ f =ᶠ[𝓝 0] axisCoord :=
  let k := s.regular.left.fun_comp axisCoord
  ⟨axisCoord ∘ s.regular.inv, s.time_of k, k⟩

lemma tendsto : Tendsto f (𝓝 0) (𝓝 x) :=
  s.center ▸ s.smoothAt.continuous

lemma unique (k : a ∘ f =ᶠ[𝓝 0] axisCoord)
    {f' : Solid → M.X} (u : AdaptedChart o g x f') (l : a ∘ f' =ᶠ[𝓝 0] axisCoord) :
    f =ᶠ[𝓝 0] f' := by

  have h : LocalDiffeoAt M (R.prod (TangleCategory.Euclidean 2)) (pairRead g a) x :=
    (s.time_of k).1.regular
  exact (h.left.comp_tendsto s.tendsto).symm.trans
    ((((s.pair_eq k).trans (u.pair_eq l).symm).fun_comp h.inv).trans
      (h.left.comp_tendsto u.tendsto))

end AdaptedChart

structure PositiveCoordinate (o : Orientation.Field M) (m : ColoredLink M) (a : M.X → ℝ) (x : M.X) :
    Prop where
  smoothAt : SmoothAt M R a x
  zero : a x = 0
  positiveFrame : OrientedIso (o.field x) (pairWind.field (axialCoordinates 0))
    ((derivAt M R a x).prod (m.red x))

lemma positiveCoordinate_iff (q : DefinesAt M m.red g x) :
    PositiveCoordinate o m a x ↔ TimeAt o g a x := by
  constructor
  · intro h
    have e : pairRead g a x = axialCoordinates 0 := by
      rw [axisCoordRadial_zero]; exact Prod.ext h.zero q.zero
    refine ⟨(h.smoothAt.pair q.smoothAt).positive_iff.mpr ?_, e⟩
    erw [h.smoothAt.d_pair q.smoothAt, q.jet, show (a x, g x) = _ from e]
    exact h.positiveFrame
  rintro ⟨p, e⟩
  have u : SmoothAt M (R.prod (TangleCategory.Euclidean 2)) (fun y => (a y, g y)) x :=
    LocalDiffeoAt.smoothAt p.regular
  have w := u.positive_iff.mp p
  have s : SmoothAt M R a x := u.fst
  erw [s.d_pair q.smoothAt, q.jet, show (a x, g x) = _ from e] at w
  have z := congrArg Prod.fst (e.trans axisCoordRadial_zero)
  exact ⟨s, z, w⟩

lemma PositiveCoordinate.mix (h : PositiveCoordinate o m a x)
    {b : M.X → ℝ} (k : PositiveCoordinate o m b x) (j : r ∈ seg) :
    PositiveCoordinate o m (fun y => (1-r) • a y + r • b y) x := by
  have u := (smoothAt_const (B := R) (1-r)).smul h.smoothAt

  have v := (smoothAt_const (B := R) r).smul k.smoothAt
  refine ⟨u.add v, by simp [h.zero, k.zero], ?_⟩
  have da := u.d_add v
  erw [(smoothAt_const (B := R) (1-r)).d_smul h.smoothAt, (smoothAt_const (B := R) r).d_smul
      k.smoothAt,
    d_const, d_const] at da
  simp only [h.zero, k.zero, ContinuousLinearMap.smulRight_zero, add_zero] at da
  erw [da]
  have e : 1-r+r = 1 := sub_add_cancel _ _
  have w := h.positiveFrame.blend M.atlas.dim k.positiveFrame
    (derivAt M R b x - derivAt M R a x) ((1 : ℝ), (0 : Skein.Euclidean 2)) (by
      intro y
      refine Prod.ext ?_ ?_
      · exact (show (show ℝ from derivAt M R a x y) + ((show ℝ from derivAt M R b x y) - (show ℝ from derivAt M R a x y)) * 1 = _ from by rw [mul_one, add_sub_cancel]; rfl).symm
      · exact (show m.red x y + _ • (0 : Skein.Euclidean 2) = _ from by rw [smul_zero,add_zero]; rfl).symm)
    _ _ (sub_nonneg.mpr j.2) j.1 e
  obtain ⟨_, d, p⟩ := w
  refine ⟨_, Eq.trans ?_ d, p⟩
  refine DFunLike.ext _ _ fun y => Prod.ext rfl ?_
  change m.red x y = (1-r) • m.red x y + r • m.red x y
  rw [← add_smul, e, one_smul]

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

/-- An axial box map. -/
def rescaling (a t r : ℝ) (p : Solid) : Solid :=
  ((a + t * p.1.1, r * p.1.2), r * p.2)

variable {a t r : ℝ}

lemma rescaling_radial (p : Solid) :
    radial (rescaling a t r p) = r • radial p := by
  simp [radial, rescaling, ← map_smul]

lemma normalCoords_rescaling (p : Solid) :
    normalCoords (rescaling a t r p) = r • normalCoords p := by
  simp [normalCoords, rescaling, ← map_smul]

lemma rescaling_axisCoord_le (h : 0 ≤ t) {p} (p₀ : p ∈ barrel) :
    |axisCoord (rescaling a t r p)| ≤ |a| + t := by
  change |a + t * axisCoord p| ≤ _
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg h]; exact mul_le_of_le_one_right h p₀.1

lemma norm_normalCoords_rescaling_le (h : 0 ≤ r) {p} (p₀ : p ∈ barrel) :
    ‖normalCoords (rescaling a t r p)‖ ≤ r := by
  rw [normalCoords_rescaling, norm_smul, Real.norm_of_nonneg h]
  exact mul_le_of_le_one_right h p₀.2

lemma rescaling_pos (ht : 0 < t) (hr : 0 < r) :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation
      (rescaling a t r) := by
  have x := Manifold.Orientation.positive_real_scale ht.ne'
  have z := Manifold.Orientation.positive_real_scale hr.ne'
  rw [Manifold.Orientation.withSign_yes _ ht] at x
  rw [Manifold.Orientation.withSign_yes _ hr] at z
  rw [spaceOrientation, xyWind_eq]
  exact ((x.comp (Manifold.Orientation.positive_real_add a)).leftProd z).prod z

lemma rescaling_inj (ht : t ≠ 0) (hr : r ≠ 0) :
    Injective (rescaling a t r) := by
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp [rescaling, ht, hr]

lemma rescaling_scale (r : ℝ) :
    rescaling 0 r r = (r • ·) := by
  funext p; rw [rescaling, zero_add]; rfl

lemma rescaling_id : rescaling 0 1 1 = id := by simp [rescaling_scale]; rfl

lemma pos_scale (hr : 0 < r) :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation
      (fun p : Solid => r • p) :=
  rescaling_scale r ▸ rescaling_pos hr hr

lemma rescaling_barrel (ht : 0 ≤ t) (hr : 0 ≤ r) (h : |a| + t ≤ 1) (s : r ≤ 1) :
    MapsTo (rescaling a t r) barrel barrel :=
  fun _ p => ⟨(rescaling_axisCoord_le ht p).trans h, (norm_normalCoords_rescaling_le hr p).trans s⟩

lemma rescaling_bore (ht : 0 ≤ t) (hr : 0 ≤ r) (h : |a| + t < 1) (s : r < 1) :
    MapsTo (rescaling a t r) barrel bore :=
  fun _ p => ⟨(rescaling_axisCoord_le ht p).trans_lt h, (norm_normalCoords_rescaling_le hr p).trans_lt s⟩

section
variable {k : ℕ} {P : OpenManifold k} {x : P.X} {a t r : P.X → ℝ} {p : P.X → Solid}

lemma smoothAt_rescaling (u : SmoothAt P R a x) (v : SmoothAt P R t x) (w : SmoothAt P R r x)
    (s : SmoothAt P ambientSpace p x) :
    SmoothAt P ambientSpace (fun y => rescaling (a y) (t y) (r y) (p y)) x :=
  ((u.add (v.mul s.fst.fst)).pair (w.mul s.fst.snd)).pair (w.mul s.snd)

lemma smoothAt_scale (w : SmoothAt P R r x) (s : SmoothAt P ambientSpace p x) :
    SmoothAt P ambientSpace (fun y => r y • p y) x := by
  simpa only [rescaling_scale] using smoothAt_rescaling (smoothAt_const (0 : ℝ)) w w s

end

lemma concentrate {P : Solid → Prop} (h : ∀ᶠ q in 𝓝 (0 : Solid), P q) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᶠ p in 𝓝ˢ barrel, P (r • p) := by
  obtain ⟨U, u, e⟩ := expand (a := (0 : ℝ)) (P := fun r p => P (r • p))
    compact_barrel (fun p _ => by
      refine (continuousAt_fst.smul continuousAt_snd).eventually ?_
      simpa)
  filter_upwards [e] with r i using mem_of_superset u i

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

variable {f : Solid → M.X} {c : Chart o} {x : M.X}

/-- Exact scaled slot branch. -/
abbrev Casts (r : ℝ) (f : Solid → M.X) (c : Chart o) :=
  c.f = fun p => f (r • p)

lemma Casts.center (t : Casts r f c) : midpoint c = f 0 := by
  rw [midpoint, t]; simp

lemma casts (p : Manifold.Orientation.PreservesOrientationAt spaceOrientation o f (0 : Solid)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c : Chart o, Casts r f c := by
  obtain ⟨s, i, j⟩ := (LocalDiffeoAt.immersionAt p.regular).local_inj
  have e := concentrate (p.eventually.and (show ∀ᶠ x in 𝓝 (0 : Solid), x ∈ s from i))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r h (b : 0 < r)
  refine ⟨⟨fun p => f (r • p), ?_, ?_⟩, rfl⟩
  · exact fun q k => ((pos_scale b).pointwise q).comp ((subset_of_mem_nhdsSet h k).1)
  · exact fun _ i _ k d => smul_right_injective _ b.ne'
      (j (subset_of_mem_nhdsSet h i).2 (subset_of_mem_nhdsSet h k).2 d)

lemma casts_area (t : Tendsto f (𝓝 0) (𝓝 x)) {U : Set M.X} (u : U ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c : Chart o, Casts r f c → c.area ⊆ U := by
  filter_upwards [concentrate (t.eventually u)] with r h c k
  rw [Chart.area, k]; exact image_subset_iff.mpr (subset_of_mem_nhdsSet h)

lemma AdaptedChart.alignedChart (s : AdaptedChart o g x f) (j : x ∈ interior K) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c : Chart o, Casts r f c → AlignedChart g K r c := by
  filter_upwards [casts_area (o := o) s.tendsto (isOpen_interior.mem_nhds j),
      concentrate s.read]
    with r h e c k
  exact ⟨h c k, e.mono (fun p q => by rw [k]; exact q.trans (radial_smul ..))⟩

variable {I : Type} [Finite I]

lemma casts_apart [T2Space M.X] {f : I → Solid → M.X} {x : I → M.X}
    (t : ∀ i, Tendsto (f i) (𝓝 0) (𝓝 (x i))) (inj : Injective x) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c : I → Chart o,
      (∀ i, Casts r (f i) (c i)) → Pairwise fun i j => Disjoint (c i).area (c j).area := by
  have e : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → ∀ c d : Chart o,
      Casts r (f i) c → Casts r (f j) d → Disjoint c.area d.area := by

    simp only [eventually_all]
    intro i j ij
    obtain ⟨u, v, a, b, p, q, d⟩ := t2_separation (inj.ne ij)
    filter_upwards [casts_area (o := o) (t i) (a.mem_nhds p),
        casts_area (o := o) (t j) (b.mem_nhds q)]
      with r s t' _ _ c e using d.mono (s _ c) (t' _ e)
  exact e.mono fun _ h c k i j ij => h _ _ ij _ _ (k _) (k _)

structure DistinctCenters (m : ColoredLink M) (x : I → M.X) : Prop where
  mem (i) : x i ∈ TangleCategory.support m.red
  inj : Injective x

structure LocalCharts (o : Orientation.Field M) (m : ColoredLink M) (g : M.X → Skein.Euclidean 2)
    (x : I → M.X) (f : I → Solid → M.X) : Prop extends DistinctCenters m x where
  adaptedChart (i) : AdaptedChart o g (x i) (f i)

variable [T2Space M.X] {f : I → Solid → M.X} {x : I → M.X}

lemma LocalCharts.separatedCharts (h : LocalCharts o m g x f) (w : TubularNeighborhood m g K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : I → Chart o, (∀ i, Casts r (f i) (c i)) →
      SeparatedCharts m g K r c := by
  have u := casts_apart (o := o) (fun i => (h.adaptedChart i).tendsto) h.inj
  have e := eventually_all.mpr (fun i => (h.adaptedChart i).alignedChart (w.inside (h.mem i)))
  filter_upwards [w.regularRadius, u.filter_mono nhdsWithin_le_nhds,
      e.filter_mono nhdsWithin_le_nhds]
    with r k a b c t
  exact ⟨k, a c t, fun i => b i _ (t i)⟩

omit [Finite I] [T2Space M.X] in
lemma LocalCharts.centers (h : LocalCharts o m g x f) {c : I → Chart o}
    (t : ∀ i, Casts r (f i) (c i)) : centers c = x :=
  funext fun i => (t i).center.trans (h.adaptedChart i).center

lemma LocalCharts.casts (h : LocalCharts o m g x f) (w : TubularNeighborhood m g K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c : I → Chart o,
      SeparatedCharts m g K r c ∧ CouponChart.centers c = x ∧ ∀ i, Casts r (f i) (c i) := by
  filter_upwards [h.separatedCharts w, eventually_all.mpr (fun i => CouponChart.casts (h.adaptedChart i).pos)]
    with r e a
  choose c t using a
  exact ⟨c, e c t, h.centers t, t⟩

omit [Finite I] in
lemma DistinctCenters.localCharts (s : DistinctCenters m x) (o : Orientation.Field M)
    (q : DefiningMap M m.red g) :
    ∃ f, LocalCharts o m g x f :=
  let h i := adaptedChart o (s.mem i) q
  ⟨_, s, fun i => (h i).choose_spec⟩

lemma DistinctCenters.separatedCharts (s : DistinctCenters m x) (o : Orientation.Field M)
    (w : TubularNeighborhood m g K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c : I → Chart o,
      SeparatedCharts m g K r c ∧ centers c = x :=
  let ⟨_, p⟩ := s.localCharts o w.definingMap
  (p.casts w).mono fun _ ⟨_, a, b, _⟩ => ⟨_, a, b⟩

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}
variable {I : Type}

structure MarkedFrame (c : I → Chart o) (w : Frame M) : Prop where
  tidy : CompactFraming M w
  germ_eq : DisjointSlots (fun _ => doubleEnds) c w
  line (i) : (c i).read w =ᶠ[𝓝ˢ barrel] doubleBoundary.line

structure ChartFamily (c : ℝ → I → Chart o) (w : ℝ → Frame M) : Prop where
  markedFrame (t) : t ∈ seg → MarkedFrame (c t) (w t)
  charts (t) : t ∈ seg → ∀ i p, p ∈ barrel →
    SmoothGermWithin (R.prod ambientSpace) M (fun z => (c z.1 i).f z.2) (Prod.fst ⁻¹' seg) (t, p)
  compactFamily : CompactFamily R M seg w

inductive ChartEquivalence : (I → Chart o) → Frame M → (I → Chart o) → Frame M → Prop
  | germ {c d w} : MarkedFrame c w → MarkedFrame d w →
      (∀ i, (c i).f =ᶠ[𝓝ˢ barrel] (d i).f) → ChartEquivalence c w d w
  | chartFamily {c w} : ChartFamily c w → ChartEquivalence (c 0) (w 0) (c 1) (w 1)
  | symm {c w d v} : ChartEquivalence c w d v → ChartEquivalence d v c w
  | trans {c w d v f u} : ChartEquivalence c w d v → ChartEquivalence d v f u → ChartEquivalence c w f u

variable {c d : I → Chart o} {w v : Frame M} {x : I → M.X}

lemma equivalent_endpoints (f : ℝ → I → Solid → M.X) {w : ℝ → Frame M}
    (tkt : ∀ t ∈ seg, ∃ c : I → Chart o, MarkedFrame c (w t) ∧ ∀ i, (c i).f = f t i)
    (s : ∀ t ∈ seg, ∀ i p, p ∈ barrel →
      SmoothGermWithin (R.prod ambientSpace) M (fun z => f z.1 i z.2) (Prod.fst ⁻¹' seg) (t, p))
    (wde : CompactFamily R M seg w) :
    ∃ c d : I → Chart o, ChartEquivalence c (w 0) d (w 1) ∧ (∀ i, (c i).f = f 0 i) ∧
      (∀ i, (d i).f = f 1 i) := by
  have : Nonempty (I → Chart o) := let ⟨c, _⟩ := tkt _ seg_zero; ⟨c⟩
  choose! c p q using tkt
  refine ⟨_, _, .chartFamily ⟨p, ?_, wde⟩, q _ seg_zero, q _ seg_one⟩
  intro t h i x m
  exact (s t h i x m).congr (eventually_of_mem self_mem_nhdsWithin fun _ k =>
    congrFun (q _ k i).symm _)

lemma chart_ext (e : ∀ i, (c i).f = (d i).f) : c = d := by
  funext i; specialize e i
  generalize c i = c' at *; generalize d i = d' at *
  cases c'; cases d'; cases e; rfl

variable [T2Space M.X]

def CenteredPresentation (m : ColoredLink M) (x : I → M.X) (c : I → Chart o) (w : Frame M) : Prop :=
  centers c = x ∧ ∃ g K r, SeparatedCharts m g K r c ∧ parallelFrame m g K r = w

omit [T2Space M.X] in
lemma CenteredPresentation.distinctCenters (s : CenteredPresentation m x c w) :
    DistinctCenters m x := by
  obtain ⟨rfl, _, _, _, t, _⟩ := s; exact ⟨t.center, t.injective⟩

omit [T2Space M.X] in
lemma SeparatedCharts.centeredPresentation (h : SeparatedCharts m g K r c) :
    CenteredPresentation m (centers c) c (parallelFrame m g K r) :=
  ⟨rfl, _, _, _, h, rfl⟩

lemma CenteredPresentation.markedFrame (s : CenteredPresentation m x c w) : MarkedFrame c w := by
  obtain ⟨_, _, _, _, t, rfl⟩ := s
  exact ⟨t.toRegularRadius.tidy, t.realizesFrame, fun i => (t.alignedChart i).line
      t.toRegularRadius⟩

omit [T2Space M.X] in
lemma CompletePresentation.centeredPresentation (s : CompletePresentation m c w) :
    CenteredPresentation m (centers c) c w :=
  ⟨rfl, s.2⟩

omit [T2Space M.X] in
lemma CenteredPresentation.completePresentation (s : CenteredPresentation m x c w) (h : Hits m x) :
    CompletePresentation m c w :=
  ⟨s.1.symm ▸ h, s.2⟩

variable [Finite I] [SecondCountableTopology M.X]

lemma DistinctCenters.centeredPresentation (s : DistinctCenters m x) (o : Orientation.Field M) :
    ∃ (c : I → Chart o) (w : Frame M), CenteredPresentation m x c w := by
  obtain ⟨_, q⟩ := m.compactFramingRed.definingMap
  obtain ⟨_, _, k⟩ := tubularNeighborhood q Filter.univ_mem
  obtain ⟨_, _, t, rfl⟩ := (s.separatedCharts o k).exists
  exact ⟨_, _, t.centeredPresentation⟩

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere
