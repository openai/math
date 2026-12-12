import OAI.Geometry.ExoticSphere.PlanarTrace.AxialGraph

/-!
Rescaling in the vertical direction puts a two-color crossing in an axial chart and determines its
writhe contribution.
-/

/-! Setup in barrel coordinates. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

structure CrossingGraph extends Graph where
  spur : TransverseGraph y
  level (s) : ∀ᶠ t in 𝓝 (PlanarTrace.sign s), z t = 0
  height_ne_zero : z 0 ≠ 0

namespace CrossingGraph
variable (g : CrossingGraph)

lemma ends (s) : ∀ᶠ t in 𝓝 (PlanarTrace.sign s), g.center t = (PlanarTrace.sign s / 2, 0) := by
  refine Eventually.mono (Eventually.and ?_ (g.level s))
    (fun _ h => Prod.ext h.1 h.2)
  cases s
  · exact g.spur.left
  exact g.spur.right

lemma constant_near_end (s) :
    ∀ᶠ t in 𝓝 (PlanarTrace.sign s), g.center t = g.center (PlanarTrace.sign s) :=
  (g.ends s).mono fun _ e => e.trans (g.ends _).self_of_nhds.symm

lemma axis_agree (f : CrossingGraph) (s) : g.axis =ᶠ[𝓝 (PlanarTrace.sign s)] f.axis :=
  ((g.ends s).and (f.ends s)).mono fun _ e => congrArg (axisPoint _) (e.1.trans e.2.symm)

lemma normalCoords_agree (f : CrossingGraph) {x} {s} (e : axisCoord x = PlanarTrace.sign s) :
    g.normalCoords =ᶠ[𝓝 x] f.normalCoords := by
  have h := g.axis_agree f s
  rw [← e] at h
  filter_upwards [continuous_axisCoord.continuousAt.eventually h] with _ i
  exact congrArg (fun a => radial _ - radial a) i

end CrossingGraph

variable {M : OpenManifold 3} {o : Orientation.Field M} {m n : ColoredLink M}

structure CrossingPair (c : Chart o) (m n : ColoredLink M) (g f : CrossingGraph) : Prop where
  left : SupportedOnGraph g.toGraph (c.read m.red)
  right : SupportedOnGraph f.toGraph (c.read n.red)
  center : SupportedOnGraph axisGraph (c.read m.blue)
  blue_eq : m.blue = n.blue
  outside : m.red =ᶠ[𝓝ˢ c.slotᶜ] n.red

namespace CrossingRescaling

open Real

def boundedProfile (x : ℝ) := arctan x / (π/2)

def inverseProfile (x : ℝ) := tan (x * (π/2))

lemma bound (x) : boundedProfile x ∈ Ioo (-1) 1 :=
  ⟨(lt_div_iff₀ pi_div_two_pos).mpr (by simpa using neg_pi_div_two_lt_arctan x),
   (div_lt_iff₀ pi_div_two_pos).mpr (by simpa using arctan_lt_pi_div_two x)⟩

lemma pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation boundedProfile :=
  Manifold.Orientation.positive_real (contDiff_arctan.div_const _) fun x => by
    unfold boundedProfile
    rw [((hasDerivAt_arctan x).div_const _).deriv]
    positivity

lemma lift_boundedProfile (x) : inverseProfile (boundedProfile x) = x := by
  rw [inverseProfile, boundedProfile, div_mul_cancel₀ _ pi_div_two_pos.ne', tan_arctan]

lemma boundedProfile_lift {x} (i : x ∈ Ioo (-1) 1) : boundedProfile (inverseProfile x) = x := by
  have a := mul_lt_mul_of_pos_right i.1 pi_div_two_pos
  have b := mul_lt_mul_of_pos_right i.2 pi_div_two_pos
  rw [neg_one_mul] at a
  rw [one_mul] at b
  rw [boundedProfile, inverseProfile, arctan_tan a b, mul_div_cancel_right₀ _ pi_div_two_pos.ne']

lemma smooth {x : ℝ} (i : x ∈ Ioo (-1) 1) : SmoothAt R R inverseProfile x := by
  rw [← boundedProfile_lift i]
  exact drop_smooth (pos.regular _) (by rw [show inverseProfile ∘ boundedProfile = id from funext lift_boundedProfile]; exact smoothAt_id)

variable {r : ℝ}

def v (r x : ℝ) := boundedProfile (x/r)

lemma v_zero (r) : v r 0 = 0 := by simp [v, boundedProfile]

lemma v_inj (h : 0 < r) : Injective (v r) :=
  fun _ _ e => (div_left_inj' h.ne').mp
    (LeftInverse.injective lift_boundedProfile e)

def rescaleHeight (r : ℝ) : Solid → Solid := Prod.map id (v r)

lemma rescaleHeight_pos (h : 0 < r) :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation
      (rescaleHeight r) := by
  have a :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun t : ℝ => t / r) :=
    Manifold.Orientation.positive_real (contDiff_id.div_const _) fun x => by
      simpa using h
  exact (Manifold.Orientation.PreservesOrientation.identity planeOrientation).prod (a.comp pos)

lemma mapsTo_cube (r) : MapsTo (rescaleHeight r) barrel cube.block :=
  fun _ i => ⟨(barrel_cube i).1, Ioo_subset_Icc_self (bound _)⟩

lemma through (h : 0 < r) : Tendsto (rescaleHeight r) (𝓝ˢ barrel) (𝓝ˢ cube.block) := by
  refine fun U m => mem_nhdsSet_iff_forall.mpr fun _ i =>
    (LocalDiffeoAt.continuous ((rescaleHeight_pos h).regular _)).preimage_mem_nhds
      (mem_nhdsSet_iff_forall.mp m _ (mapsTo_cube r i))

variable {p : CubeEmbedding o} {y z : ℝ → ℝ}

def rescaleChart (p : CubeEmbedding o) (h : 0 < r) : Chart o :=
  ⟨p.f ∘ rescaleHeight r, fun _ i => ((rescaleHeight_pos h).pointwise _).comp
      (p.positive _ (mapsTo_cube r i)),
    fun _ i _ j e =>
      have k := p.inj (mapsTo_cube r i) (mapsTo_cube r j) e
      Prod.ext (let j := congrArg Prod.fst k; j) (v_inj h (congrArg Prod.snd k))⟩

lemma blue_straight (h : 0 < r)
    (s : ∀ᶠ x in 𝓝ˢ cube.block, p.f x ∈ TangleCategory.support m.blue ↔ x.1.2 = 0 ∧ x.2 = 0) :
    SupportedOnGraph axisGraph ((rescaleChart p h).read m.blue) := by
  refine SupportedOnGraph.read m.compactFramingBlue ?_
  filter_upwards [(CrossingRescaling.through h).eventually s] with x k
  refine k.trans ?_
  change x.1.2 = 0 ∧ v r x.2 = 0 ↔ (x.1.2, x.2) = (0, 0)
  simp only [Prod.mk.injEq, and_congr_right_iff]
  intro _
  nth_rw 1 [← v_zero r]
  exact (v_inj h).eq_iff

def liftHeight (r : ℝ) (z : ℝ → ℝ) (t : ℝ) := r * inverseProfile (z t)

lemma rescale_liftHeight (h : 0 < r) {t} (i : z t ∈ sides.op) :
    v r (liftHeight r z t) = z t := by
  rw [v, liftHeight, mul_div_cancel_left₀ _ h.ne', boundedProfile_lift i]

lemma eventually_narrow (a : TransverseGraph y) (s : RedHeight p m y z) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ axialInterval, Narrow (y t, liftHeight r z t) := by
  refine eventually_uniform_on isCompact_Icc fun t i => ?_
  have k : ContinuousAt (inverseProfile ∘ z) t :=
    ((s.smoothAt t).comp_smoothMap (smooth (s.inner i))).continuous
  have u : ContinuousAt y t := (a.smoothAt t).continuous
  have snd : Tendsto Prod.snd (𝓝 ((0 : ℝ), t)) (𝓝 t) := continuousAt_snd
  have q : Tendsto (fun q : ℝ × ℝ => (y q.2, liftHeight q.1 z q.2)) (𝓝 (0, t))
      (𝓝 (y t, 0 * inverseProfile (z t))) :=
    (u.tendsto.comp snd).prodMk_nhds
      (continuousAt_fst.tendsto.mul (k.tendsto.comp snd))
  rw [zero_mul] at q
  refine q.eventually (zip2.continuous.norm.continuousAt.eventually (eventually_lt_nhds ?_))
  simp only [Boundary.norm_tip]
  exact abs_lt.mpr (a.inner i)

lemma exists_red_crossing (a : TransverseGraph y) (s : RedHeight p m y z) (e : z 0 ≠ 0) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ h : 0 < r,
      (∃ g : CrossingGraph, SupportedOnGraph g.toGraph ((rescaleChart p h).read m.red)) ∧
        (∀ x ∈ cube.center, p.f x ∈ TangleCategory.support m.red → p.f x ∈ (rescaleChart p h).slot) := by
  filter_upwards [eventually_narrow a s] with r n h
  have lvl (u) : ∀ᶠ t in 𝓝 (PlanarTrace.sign u), liftHeight r z t = 0 := by
    have k : ∀ᶠ t in 𝓝 (PlanarTrace.sign u), z t = 0 := by cases u; exact s.left; exact s.right
    filter_upwards [k] with _ k
    simp [liftHeight, inverseProfile, k]
  let g : CrossingGraph :=
    ⟨⟨y, liftHeight r z, fun t _ => a.smoothAt t,
      fun t i => (smoothAt_const _).mul ((s.smoothAt t).comp_smoothMap (smooth (s.inner i))), n⟩, a, lvl,
      fun k => e ((rescale_liftHeight h (s.inner zero_span)).symm.trans
        ((congrArg (v r) k).trans (v_zero r)))⟩
  constructor
  · refine ⟨g, SupportedOnGraph.read m.compactFramingRed ?_⟩
    refine eventually_nhdsSet_iff_forall.mpr fun x i => ?_
    filter_upwards [((CrossingRescaling.through h).eventually s.shape).filter_mono
        (nhds_le_nhdsSet i),
      ((show ContinuousAt z (axisCoord x) from (s.smoothAt _).continuous).comp (continuous_axisCoord.continuousAt (x := x))).eventually
        (isOpen_Ioo.eventually_mem (s.inner (axle_mem i)))] with q k j
    refine k.trans ?_
    change q.1.2 = y (axisCoord q) ∧ v r q.2 = z (axisCoord q) ↔
      (q.1.2, q.2) = (y (axisCoord q), liftHeight r z (axisCoord q))
    rw [← rescale_liftHeight h (t := axisCoord q) (z := z) j, (v_inj h).eq_iff, Prod.mk.injEq]
  rintro ⟨⟨t, w⟩, b⟩ i u
  obtain ⟨rfl, rfl⟩ : w = y t ∧ b = z t := (s.shape.filter_mono
    (nhds_le_nhdsSet (cube.sub i))).self_of_nhds.mp u
  have l : t ∈ axialInterval := (cube.sub i).1.1
  refine ⟨g.axis t, ⟨abs_lt.mpr i.1.1, n t l⟩, ?_⟩
  exact congrArg p.f (Prod.ext rfl (rescale_liftHeight h (s.inner l)))

lemma crossingPair (s : Switch o m n) : ∃ c : Chart o, ∃ g f, CrossingPair c m n g f := by
  obtain ⟨p, t, u, y, z, w, a, d1, d2, h⟩ := s
  obtain ⟨r, i, x, y⟩ := (eventually_mem_nhdsWithin.and
    (((exists_red_crossing a d1 (left_ne_zero_of_mul h.ne)).and
      (exists_red_crossing a d2 (right_ne_zero_of_mul h.ne))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  obtain ⟨⟨g, k⟩, d1⟩ := x i
  obtain ⟨⟨f, l⟩, d2⟩ := y i
  exact ⟨rescaleChart p i, g, f, k, l, blue_straight i u, t.blue_eq, catch_red t d1 d2⟩

end CrossingRescaling

namespace CrossingLevels

lemma norm (y z) : ‖zip2 (-y, z)‖ = ‖zip2 (y, z)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, zip2_fst, zip2_snd]

def half (x : Solid) : Solid := ((-x.1.1, -x.1.2), x.2)

lemma half_pos :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation half := by
  have h := backward_pos.prod backward_pos.negL
  rw [Manifold.Orientation.rightFirst_neg_left, Manifold.Orientation.rightFirst_neg_right] at h
  exact h.prod (Manifold.Orientation.PreservesOrientation.identity
      Manifold.Orientation.realOrientation)

lemma twice : Involutive half := fun _ => Prod.ext (Prod.ext (neg_neg _) (neg_neg _)) rfl

lemma barrel' : MapsTo half barrel barrel :=
  fun _ i => ⟨(abs_neg _).trans_le i.1, (norm ..).trans_le i.2⟩

lemma bore' : MapsTo half bore bore :=
  fun _ i => ⟨(abs_neg _).trans_lt i.1, (norm ..).trans_lt i.2⟩

lemma span' : MapsTo (fun t => -t) axialInterval axialInterval :=
  fun _ i => abs_le.mp ((abs_neg _).trans_le (abs_le.mpr i))

def turn (c : Chart o) : Chart o :=
  ⟨c.f ∘ half, fun _ i => (half_pos.pointwise _).comp (c.pos _ (barrel' i)),
    fun _ i _ j e => twice.injective (c.inj (barrel' i) (barrel' j) e)⟩

def graph (g : Graph) : Graph where
  y t := -g.y (-t)
  z t := g.z (-t)
  smoothY _ i := ((LocalDiffeoAt.smoothAt (backward_pos.regular _)).comp_smoothMap (g.smoothY _ (span' i))).neg
  smoothZ _ i := (LocalDiffeoAt.smoothAt (backward_pos.regular _)).comp_smoothMap (g.smoothZ _ (span' i))
  narrow _ i := (norm ..).trans_lt (g.narrow _ (span' i))

lemma center_near_end (g : CrossingGraph) (s) :
    ∀ᶠ t in 𝓝 (PlanarTrace.sign s), (graph g.toGraph).center t = (PlanarTrace.sign s / 2, 0) := by
  have h := g.ends (!s)
  rw [show PlanarTrace.sign (!s) = -PlanarTrace.sign s by cases s <;> norm_num [PlanarTrace.sign]] at h
  filter_upwards [continuous_neg.continuousAt.eventually h] with t e
  obtain ⟨a, b⟩ := Prod.mk.inj e
  refine Prod.ext ?_ b
  change -g.y (-t) = PlanarTrace.sign s / 2
  rw [a, neg_div, neg_neg]

def crossingGraph (g : CrossingGraph) : CrossingGraph where
  toGraph := graph g.toGraph
  level s := (center_near_end g s).mono fun _ e => (Prod.mk.inj e).2
  height_ne_zero := show g.z (-0) ≠ 0 from by rw [neg_zero]; exact g.height_ne_zero
  spur := {
    smoothAt := fun _ => ((LocalDiffeoAt.smoothAt (backward_pos.regular _)).comp_smoothMap (g.spur.smoothAt _)).neg
    left := (center_near_end g false).mono fun _ e => (Prod.mk.inj e).1
    right := (center_near_end g true).mono fun _ e => (Prod.mk.inj e).1
    inner := fun _ i => abs_lt.mp ((abs_neg _).trans_lt (abs_lt.mpr (g.spur.inner (span' i))))
    zero := fun _ => neg_eq_zero.trans ((g.spur.zero _).trans neg_eq_zero)
    deriv := by
      change 0 < deriv (fun t => -g.y (-t)) 0
      simpa [deriv_comp_neg] using g.spur.deriv
  }

variable {g : Graph} {c : Chart o} {w : Frame M}

lemma supportedOnGraph (h : SupportedOnGraph g (c.read w)) (t : CompactFraming M w) :
    SupportedOnGraph (graph g) ((turn c).read w) := by
  refine SupportedOnGraph.read t (eventually_nhdsSet_iff_forall.mpr fun x i => ?_)
  filter_upwards [(LocalDiffeoAt.continuous (half_pos.regular x)).eventually
    ((c.regular (barrel' i)).near.and
      (h.germ.filter_mono (nhds_le_nhdsSet (barrel' i))))] with y e
  refine e.1.supp_iff.symm.trans (e.2.trans ?_)
  change (-y.1.2, y.2) = (g.y (-axisCoord y), g.z (-axisCoord y)) ↔
    (y.1.2, y.2) = (-g.y (-axisCoord y), g.z (-axisCoord y))
  simp only [Prod.mk.injEq, neg_eq_iff_eq_neg]

lemma crossingPair {g f : CrossingGraph} (h : CrossingPair c m n g f) :
    CrossingPair (turn c) m n (crossingGraph g) (crossingGraph f) := by
  have k := supportedOnGraph h.center m.compactFramingBlue
  rw [show graph axisGraph = axisGraph by simp [graph, axisGraph]] at k
  have s : c.slot ⊆ (turn c).slot := by
    rintro _ ⟨x, i, rfl⟩
    exact ⟨half x, bore' i, congrArg c.f (twice x)⟩
  exact ⟨supportedOnGraph h.left m.compactFramingRed, supportedOnGraph h.right n.compactFramingRed,
      k, h.blue_eq,
    h.outside.filter_mono (nhdsSet_mono (compl_subset_compl.mpr s))⟩

lemma head (h : CompatibleOrientation (axisOrientation false) spaceOrientation
      (c.read w) g.axis 0) :
    CompatibleOrientation (axisOrientation true) spaceOrientation ((turn c).read w)
      (graph g).axis 0 := by
  have i : - (0 : ℝ) ∈ axialInterval := span' zero_span
  have a : CompatibleOrientation (axisOrientation false) spaceOrientation (c.read w) g.axis (- (0:ℝ)) := by rw [neg_zero]; exact h
  have j := g.axis_mem i
  have b := (CompatibleOrientation.post_iff _ w (g.smooth i) (c.pos _ j)).mpr a
  have d' := b.pre ((g.smooth i).comp_smoothMap (c.regular j).smoothAt) (backward_pos.pointwise 0)
  refine (CompatibleOrientation.post_iff _ w ((graph g).smooth zero_span)
    ((turn c).pos _ ((graph g).axis_mem zero_span))).mp (d'.congr ?_)
  exact Eventually.of_forall fun _ => congrArg c.f
    (Prod.ext (Prod.ext rfl (neg_neg _).symm) rfl)

end CrossingLevels

lemma oriented (s : Switch o m n) :
    ∃ c : Chart o, ∃ g f, CrossingPair c m n g f ∧
      CompatibleOrientation (axisOrientation true) spaceOrientation (c.read m.red) g.axis 0 := by
  obtain ⟨c, g, f, k⟩ := CrossingRescaling.crossingPair s
  obtain ⟨_ | _,h⟩ := k.left.heading zero_span
  · exact ⟨_, _, _, CrossingLevels.crossingPair k, CrossingLevels.head h⟩
  exact ⟨c, g, f, k, h⟩

structure FramedCrossing (c : Chart o) (m : ColoredLink M) (g : CrossingGraph) (p : Bool)
    (q : M.X → Skein.Euclidean 2) (K : Set M.X) : Prop extends TubularNeighborhood m q K where
  red : CanonicalFraming g.toGraph true (c.read m.red)
  blue : CanonicalFraming axisGraph p (c.read m.blue)
  color : ∀ t ∈ axialInterval, q ∘ c.f =ᶠ[𝓝 (g.axis t)] g.normalCoords

variable {c : Chart o} {g f : CrossingGraph}

lemma CrossingPair.red_oriented (h : CrossingPair c m n g f)
    (a : CompatibleOrientation (axisOrientation true) spaceOrientation (c.read m.red) g.axis 0) :
    CompatibleOrientation (axisOrientation true) spaceOrientation (c.read n.red) f.axis 0 := by
  have i := sign_mem true
  have j : g.axis (PlanarTrace.sign true) ∈ rim := by
    refine ⟨g.axis_mem i, fun n => ?_⟩
    exact (sign_abs true).not_lt n.1
  have e := ((congr_read h.outside).filter_mono (nhds_le_nhdsSet j)).eq_of_nhds
  exact h.right.all i
    (((h.left.all zero_span a _ i).frame e).congr (g.axis_agree f _))
    _ zero_span

variable [T2Space M.X] [SecondCountableTopology M.X]

lemma CrossingPair.exists_localReplacement (h : CrossingPair c m n g f)
    (a : CompatibleOrientation (axisOrientation true) spaceOrientation (c.read m.red) g.axis 0) :
    ∃ m' n' q q' K L p,
      LocalReplacement c m' n' q q' K L ∧ m'.blue = n'.blue ∧
      SameOrientation m.blue m'.blue ∧
      SameOrientation m.red m'.red ∧ SameOrientation n.red n'.red ∧
      FramedCrossing c m' g p q K ∧ FramedCrossing c n' f p q' L := by
  obtain ⟨q, q', u, b, b'⟩ :=
    (h.left.definesFrameNearCylinder zero_span a).pair
      (h.right.definesFrameNearCylinder zero_span (h.red_oriented a)) m.compactFramingRed h.outside (by
        intro x i k
        obtain ⟨_, s, e⟩ := h.left.coords_on_boundary i k
        exact g.normalCoords_agree f e)
  obtain ⟨p, v, t, e, z⟩ := h.center.exists_canonicalFraming m.compactFramingBlue
  obtain ⟨m', n', K, L, cost, i, i', k, k'⟩ := u.localReplacement h.blue_eq t e.supp
  have l := fun t (j : t ∈ axialInterval) => b.filter_mono (nhds_le_nhdsSet (h.left.mem j))
  have r := fun t (j : t ∈ axialInterval) => b'.filter_mono (nhds_le_nhdsSet (h.right.mem j))
  exact ⟨m', n', q, q', K, L, p, cost, i.trans i'.symm, i.symm ▸ e, k, k',
    ⟨cost.left, (h.left.congr m'.compactFramingRed k.supp).canonicalFraming cost.left.definingMap l, i.symm ▸ z, l⟩,
    ⟨cost.right, (h.right.congr n'.compactFramingRed k'.supp).canonicalFraming cost.right.definingMap r, i'.symm ▸ z, r⟩⟩

end PlanarTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PlanarTrace
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein hiding unitSphere
open Skein.FramedFamily Skein.TangleCategory Skein.FramedCurve

open Disk.Barrel Diagram
open Disk.CouponChart Disk.WritheRelations Disk.Matching
open OAI.Algebra.BigradedComplex (Degree)
open AnnularWords (writheShift)

namespace CrossingGraph
variable (g : CrossingGraph)

def below : Bool := if g.z 0 < 0 then true else false

def writheShift (p : Bool) := Disk.Matching.sign (if p then g.below else !g.below)

lemma low (n : g.z 0 < 0) : g.below = true := ite_eq_left n

lemma high (n : 0 < g.z 0) : g.below = false := ite_eq_right n.not_gt

lemma red_bore : g.axis 0 ∈ bore :=
  ⟨by change |(0:ℝ)| < 1; norm_num, g.narrow 0 zero_span⟩

lemma blue_bore : spine 0 ∈ bore :=
  ⟨by change |(0:ℝ)| < 1; norm_num, narrow_zero⟩

lemma equal : (g.axis 0).1 = (spine 0).1 :=
  Prod.ext rfl ((g.spur.zero _).mpr rfl)

end CrossingGraph

variable {M : OpenManifold 3} {o : Orientation.Field M} {c : Chart o} {m : ColoredLink M}

abbrev axisGraphRead (c : Chart o) (m : ColoredLink M) := c.read (combinedFrame m)

lemma at_red {x} (k : x ∈ trimmedSupport (c.read m.red)) :
    axisGraphRead c m =ᶠ[𝓝 x] c.read m.red ∧ weight m (c.f x) = 2 := by
  have u := (c.regular k.1).supp_iff.mp k.2
  refine ⟨?_, ite_eq_left u⟩
  filter_upwards [(c.regular k.1).continuous.eventually
    ((m.compactFramingBlue.frameRegularity _).off (disjoint_right.mp m.disjointSupports u))]
    with y j
  exact pullFrame_mono (by rw [combinedFrame, Pi.add_apply, zero_of_off j, zero_add])

lemma at_blue {x} (k : x ∈ trimmedSupport (c.read m.blue)) :
    axisGraphRead c m =ᶠ[𝓝 x] c.read m.blue ∧ weight m (c.f x) = 1 := by
  have u := disjoint_left.mp m.disjointSupports ((c.regular k.1).supp_iff.mp k.2)
  refine ⟨?_, ite_eq_right u⟩
  filter_upwards [(c.regular k.1).continuous.eventually ((m.compactFramingRed.frameRegularity _).off
        u)]
    with y j
  exact pullFrame_mono (by rw [combinedFrame, Pi.add_apply, zero_of_off j, add_zero])

lemma support_iff {x} (i : x ∈ barrel) : x ∈ TangleCategory.support (axisGraphRead c m) ↔
    x ∈ TangleCategory.support (c.read m.blue) ∨ x ∈ TangleCategory.support (c.read m.red) := by
  erw [(c.regular i).supp_iff, (c.regular i).supp_iff, (c.regular i).supp_iff,
    combinedFrame, supp_join m.disjointSupports]
  rfl

lemma straightAtEnds_both (a : TransverseBoundary (c.read m.red))
    (b : TransverseBoundary (c.read m.blue)) :
    TransverseBoundary (axisGraphRead c m) := by
  intro x i k
  obtain ⟨w, h, t, s⟩ :
      ∃ w : BarrelFrame, axisGraphRead c m =ᶠ[𝓝 x] w ∧ TransverseBoundary w ∧ x ∈ TangleCategory.support w := by
    rcases (support_iff i.1).mp k with m|m
    · exact ⟨_, (at_blue ⟨i.1, m⟩).1, b, m⟩
    exact ⟨_, (at_red ⟨i.1, m⟩).1, a, m⟩
  obtain ⟨j, z⟩ := t x i s
  refine ⟨j, ?_⟩
  filter_upwards [h, z] with y e u
  rw [e]
  exact u

namespace FramedCrossing
variable {g : CrossingGraph} {p : Bool} {q : M.X → Skein.Euclidean 2} {K : Set M.X}
  (h : FramedCrossing c m g p q K)
include h

lemma straightAtEnds : TransverseBoundary (axisGraphRead c m) :=
  straightAtEnds_both (h.red.straightAtEnds g.constant_near_end) (h.blue.straightAtEnds
      (fun _ => Eventually.of_forall fun _ => rfl))

lemma classify {x} (k : x ∈ trimmedSupport (axisGraphRead c m)) :
    x = spine (axisCoord x) ∨ x = g.axis (axisCoord x) :=
  ((support_iff k.1).mp k.2).imp
    (fun s => axisGraph.onGraph_eq ((h.blue.at_point k.1).mp s))
    (fun s => g.onGraph_eq ((h.red.at_point k.1).mp s))

lemma red_frame {t} (i : t ∈ axialInterval) (v) :
    axisGraphRead c m (g.axis t) v = radial v - axisCoord v • radial (g.velocity t) := by
  erw [(at_red (h.red.mem i)).1.eq_of_nhds, h.red.at_tip i,
    Graph.d_normalCoords (g.smooth i), g.velocity_eq i]

lemma blue_frame {t} (i : t ∈ axialInterval) (v) :
    axisGraphRead c m (spine t) v = Boundary.signedFrame p (normalCoords v) := by
  erw [(at_blue (h.blue.mem i)).1.eq_of_nhds, h.blue.at_tip i, axisGraph_d]

lemma clear : PositiveVertical (axisGraphRead c m) := by
  intro x i k
  have l := axle_mem i
  rcases h.classify ⟨i,k⟩ with e | e
  · rw [e, h.blue_frame l]
    simp [Boundary.signedFrame_apply, normalCoords, zip2_fst, zip2_snd, Diagram.vertical]
  rw [e, h.red_frame l]
  simp [Diagram.vertical, radial, axisCoord, zip2_fst]

lemma tie {x y} (b : Below (axisGraphRead c m) x y) :
    (g.z 0 < 0 ∧ x = g.axis 0 ∧ y = spine 0) ∨
    (0 < g.z 0 ∧ x = spine 0 ∧ y = g.axis 0) := by
  obtain ⟨i, s, j, w, u, a⟩ := b
  have k := h.classify ⟨j, w⟩
  rw [show axisCoord y = axisCoord x from congrArg Prod.fst u.symm] at k
  generalize ht : axisCoord x = t at k
  have e := h.classify ⟨i, s⟩
  rw [ht] at e
  rcases e with rfl|rfl <;> rcases k with rfl|rfl
  · exact (lt_irrefl _ a).elim
  · obtain rfl := (g.spur.zero t).mp (congrArg Prod.snd u.symm)
    exact .inr ⟨a, rfl, rfl⟩
  · obtain rfl := (g.spur.zero t).mp (congrArg Prod.snd u)
    exact .inl ⟨a, rfl, rfl⟩
  · exact (lt_irrefl _ a).elim

lemma red_mem : g.axis 0 ∈ trimmedSupport (axisGraphRead c m) :=
  have s := h.red.mem zero_span
  ⟨s.1, (support_iff s.1).mpr (.inr s.2)⟩

lemma blue_mem : spine 0 ∈ trimmedSupport (axisGraphRead c m) :=
  have s := h.blue.mem zero_span
  ⟨s.1, (support_iff s.1).mpr (.inl s.2)⟩

lemma wedge_red :
    wedge (axisGraphRead c m (g.axis 0) (spine (PlanarTrace.sign p)))
      (axisGraphRead c m (g.axis 0) Diagram.vertical)
      = -(PlanarTrace.sign p * deriv g.y 0) := by
  rw [h.red_frame zero_span, h.red_frame zero_span]
  simp [wedge, radial, axisCoord, Graph.velocity, axisPoint, Diagram.vertical, zip2_fst, zip2_snd]

lemma wedge_blue :
    wedge (axisGraphRead c m (spine 0) (g.velocity 0)) (axisGraphRead c m
        (spine 0) Diagram.vertical)
      = PlanarTrace.sign p * deriv g.y 0 := by
  rw [h.blue_frame zero_span, h.blue_frame zero_span]
  cases p <;> simp [wedge, Boundary.signedFrame_apply, normalCoords, Graph.velocity, axisPoint, Diagram.vertical, zip2_fst, zip2_snd, PlanarTrace.sign]

lemma evaluation_shift : WritheCount c m (2*g.writheShift p) := by
  refine Or.inl ⟨h.straightAtEnds, h.clear, ?_⟩
  have o := h.red_mem
  have b := h.blue_mem
  obtain ⟨orEq, gr⟩ := at_red (h.red.mem zero_span)
  obtain ⟨blEq, gb⟩ := at_blue (h.blue.mem zero_span)
  have d' := g.spur.deriv
  rcases g.height_ne_zero.lt_or_gt with n | n
  · have k := fun {x y} (i : Below (axisGraphRead c m) x y) =>
      (h.tie i).resolve_right (fun m => n.not_gt m.1)
    refine ⟨{g.axis 0}, fun _ => _, fun _ _ i =>
      Finset.mem_singleton.mpr (k i).2.1, ?_, (Finset.sum_singleton ..).symm⟩
    intro x m
    obtain rfl := Finset.mem_singleton.mp m
    refine ⟨_, ⟨o.1, o.2, b.1, b.2, g.equal, n⟩, fun _ j => (k j).2.2,
      g.red_bore, CrossingGraph.blue_bore, g.velocity 0, ?_, ?_⟩
    · exact tangent_rises ((h.red.head zero_span).frame orEq.eq_of_nhds.symm)
        (g.velocity_eq zero_span)
    dsimp only [Function.comp_apply]
    erw [h.wedge_blue, gr, gb, CrossingGraph.writheShift, g.low n]
    cases p <;> simp [PlanarTrace.sign, d'.ne', d', d'.not_gt, Disk.Matching.sign]
  · have k := fun {x y} (i : Below (axisGraphRead c m) x y) =>
      (h.tie i).resolve_left (fun m => n.not_gt m.1)
    refine ⟨{spine 0}, fun _ => _, fun _ _ i =>
      Finset.mem_singleton.mpr (k i).2.1, ?_, (Finset.sum_singleton ..).symm⟩
    intro x m
    obtain rfl := Finset.mem_singleton.mp m
    refine ⟨_, ⟨b.1, b.2, o.1, o.2, g.equal.symm, n⟩, fun _ j => (k j).2.2,
      CrossingGraph.blue_bore, g.red_bore, spine (PlanarTrace.sign p), ?_, ?_⟩
    · exact axisGraph_rises ((h.blue.head zero_span).frame blEq.eq_of_nhds.symm)
    dsimp only [Function.comp_apply]
    erw [h.wedge_red, gr, gb, CrossingGraph.writheShift, g.high n]
    cases p <;> simp [PlanarTrace.sign, d'.ne', d', d'.not_gt, Disk.Matching.sign]

end FramedCrossing

end PlanarTrace

end

end OAI.Geometry.ExoticSphere
