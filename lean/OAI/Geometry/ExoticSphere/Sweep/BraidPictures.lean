import OAI.Geometry.ExoticSphere.Sweep.LinkMotion
import OAI.Geometry.Skein.WeightedTangle.BraidRelations

/-!
Realize a braid in a box with room for the trace insertion and compare the resulting wire with the
braid diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

namespace BraidBox
open FramedLink Skein.WeightedTangle.Crossing Skein.FramedInsertion
open Manifold.Cutting

variable {V : Set M.inside.X} {r : ℝ} {f : BoxCoord → M.inside.X}

structure BoxChart (M : Manifold.Collars.CollaredPiece 2) (V : Set M.inside.X) where
  r : ℝ
  f : BoxCoord → M.inside.X
  fit : OrientedBoxIn M.inside V r f

/-- The box of near-radius coordinates for the chord. -/
def cylinderInclusion (x : Manifold.Collars.planeCylinder.inside.X) : BoxCoord := (x.1.val, x.2.val)

lemma cylinderInclusion_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      boxOrientation cylinderInclusion := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
      Manifold.Collars.planeDisk.orientation) _ _
  rw [Manifold.Orientation.withBand_eq]
  exact oval_positive.prod Manifold.Orientation.positive_band_val

lemma cylinderInclusion_inj : Injective cylinderInclusion :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

lemma cylinderInclusion_d (x) :
    derivAt (Inner Manifold.Collars.planeCylinder) smoothBox cylinderInclusion x = .id ℝ _ := by
  apply ContinuousLinearMap.ext; intro v
  have p := mapsTangent_id (DiskManifold.prod openBand) x v
  exact ((p.fst.comp ⟨(oval_here _).smoothAt, DFunLike.congr_fun (d_oval _) v.1⟩).pair
      p.snd.band).deriv_eq

lemma cylinderInclusion_cube (x) : cylinderInclusion x ∈ cube 1 :=
  ⟨mem_ball_zero_iff.mp x.1.prop, abs_lt.mpr x.2.prop⟩

lemma cylinderInclusion_range : range cylinderInclusion = cube 1 :=
  Subset.antisymm (range_subset_iff.mpr cylinderInclusion_cube) fun _ h =>
    ⟨(⟨_, mem_ball_zero_iff.mpr h.1⟩, ⟨_, abs_lt.mp h.2⟩), rfl⟩

def slab : Set BoxCoord := Metric.closedBall 0 1 ×ˢ Icc (-1) 1

lemma slab_cp : IsCompact slab := (isCompact_closedBall ..).prod isCompact_Icc

lemma cylinderInclusion_slab (x) : cylinderInclusion x ∈ slab :=
  ⟨mem_closedBall_zero_iff.mpr (cylinderInclusion_cube x).1.le,
      abs_le.mp (cylinderInclusion_cube x).2.le⟩

namespace BoxChart
variable (s : BoxChart M V)

lemma slab_cube : slab ⊆ cube s.r :=
  fun _ h => ⟨(mem_closedBall_zero_iff.mp h.1).trans_lt s.fit.one_lt_radius,
    (abs_le.mpr h.2).trans_lt s.fit.one_lt_radius⟩

lemma cylinderInclusion_large (x) : cylinderInclusion x ∈ cube s.r :=
  s.slab_cube (cylinderInclusion_slab x)

def slot : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeCylinder.inside M.inside where
  f := s.f ∘ cylinderInclusion
  preservesOrientation := Manifold.Orientation.positive_of fun x => (cylinderInclusion_pos.pointwise x).comp (s.fit.pos _ (s.cylinderInclusion_large x))
  inj := fun _ _ e => cylinderInclusion_inj (s.fit.inj (s.cylinderInclusion_large _) (s.cylinderInclusion_large _) e)

lemma slot_range : range s.slot.f = s.f '' cube 1 := by
  rw [← cylinderInclusion_range, ← range_comp]; rfl

lemma isCompact_image_slab : IsCompact (s.f '' slab) :=
  slab_cp.image_of_continuousOn fun _ h =>
    (LocalDiffeoAt.smoothAt (s.fit.pos _ (s.slab_cube h)).regular).continuous.continuousWithinAt

lemma outside {x} (h : x ∈ cube s.r) (n : 1 ≤ |x.2|) :
    s.f x ∉ range s.slot.f :=
  fun ⟨y, e⟩ => n.not_gt ((s.fit.inj (s.cylinderInclusion_large y) h e) ▸
      (cylinderInclusion_cube y).2)

end BoxChart

open Skein.FramedCurve

variable {I : Type} [Finite I] {ρ : EndpointConfig I}
  {s : BoxChart M V} {x : RegularTangle ρ.unitSite} {w : Frame (Inner M)}

structure BraidPicture (s : BoxChart M V) (x : RegularTangle ρ.unitSite) (w : Frame (Inner M)) :
    Prop where
  regular : CompactFraming (Inner M) w
  alone : SupportedAt 1 x.profile
  acts : ∃ u : Crossing.Braid I, Crossing.Realizes x.all u ∧ (∀ b, (u.endpoints b).spots = ρ.spots) ∧
    FramedStrands M.inside s.r s.f w u.path u.coframe

namespace BraidPicture

variable (h : BraidPicture s x w)
include h

lemma read :
    pullFrame (Inner Manifold.Collars.planeCylinder) s.slot.f w = x.profile 1 := by
  have val : x.profile 1 = frame x.all := calc
    _ = (RegularTangle.withWeight ρ.singleWeight x.all).profile 1 := by rw [RegularTangle.withWeight_all ρ.singleWeight x h.alone]
    _ = _ := RegularTangle.withWeight_w ..
  obtain ⟨u, k, _, card⟩ := h.acts
  funext p
  have eq :
      pullFrame (Inner Manifold.Collars.planeCylinder) s.slot.f w p = pullFrame smoothBox s.f w
        (cylinderInclusion p) := by
    refine ((LocalDiffeoAt.smoothAt (cylinderInclusion_pos.regular p)).pullFrame_comp
      (LocalDiffeoAt.smoothAt (s.fit.pos _ (s.cylinderInclusion_large p)).regular) w).symm.trans ?_
    erw [pullFrame_eq, cylinderInclusion_d]; rfl
  rw [val, k, eq]
  exact frame_eq u card (p.1, p.2.val) (s.cylinderInclusion_large p)

def sample : Sample (fun _ : Unit => ρ.unitSite) (vac M) where
  e _ := s.slot
  disjoint_ranges := fun _ _ n => (n (Subsingleton.elim ..)).elim
  nondegenerateInputs _ := .inl ⟨(⟨0, mem_ball_zero_iff.mpr (by simp)⟩, 0)⟩
  x _ := x.toColoredTangle
  z := (RegularTangle.withWeight (vac_hue M 1) (linkWire M w)).toColoredTangle
  read _ c := by
    rcases eq_or_ne c 1 with rfl|n
    · rw [RegularTangle.withWeight_w, linkWire_lays h.regular]
      exact h.read
    rw [RegularTangle.withWeight_supportedAt _ _ c n, h.alone c n]
    exact pullFrame_zero ..

abbrev draft := h.sample.coloredOp

lemma draft_alone : SupportedAt 1 h.draft.profile :=
  h.sample.coloredOp_supportedAt (RegularTangle.withWeight_supportedAt (vac_hue M 1) _)

lemma frame_eq_on_exterior {p} (m : p ∈ Exterior h.draft.placements) :
    h.draft.profile 1 p = w p := by
  exact (indicator_of_mem m _).trans
    (congrFun ((RegularTangle.withWeight_w (vac_hue M 1) (linkWire M w)).trans (linkWire_lays h.regular)) p)

lemma exterior_eq_compl : Exterior h.draft.placements = (range s.slot.f)ᶜ := by
  change (⋃ _ : Unit, range s.slot.f)ᶜ = _
  rw [iUnion_const]

end BraidPicture

def rise (z : Manifold.Collars.DiskPoint × ℝ) : BoxCoord := (z.1.val, z.2)

lemma rise_here (p) : LocalDiffeoAt Spine smoothBox rise p :=
  (oval_here _).prod localDiffeoAt_id

lemma d_rise (p) : derivAt Spine smoothBox rise p = .id ℝ _ := by
  apply ContinuousLinearMap.ext; intro v
  have n := mapsTangent_id (DiskManifold.prod R) p v
  exact ((n.fst.comp ⟨(oval_here _).smoothAt, DFunLike.congr_fun (d_oval _) v.1⟩).pair
      n.snd).deriv_eq

lemma BraidPicture.tip_tail (h : BraidPicture s x w) (b : Bool) :
    ∀ᶠ t in 𝓝 (tip b), ∀ y : Manifold.Collars.DiskPoint,
      pullFrame Spine (B := smoothBox) rise (pullFrame smoothBox s.f w) (y, t) =
        pullFrame Spine (B := DiskManifold) Prod.fst ρ.spots.w (y, t) := by
  obtain ⟨u, _, foot, card⟩ := h.acts
  obtain ⟨d, a, tail⟩ :=
    Crossing.exists_uniform_radius (p := fun i => ConstantNearEnds (u.strands i).framedPoint)
    (fun _ _ _ le p => ConstantNearEnds.sub p le) (fun i => (u.strands i).constantNearEnds)
  filter_upwards [(a.far b).nhds, continuous_abs.continuousAt.eventually
    (gt_mem_nhds ((show |Crossing.tip b| = 1 by cases b <;> simp [Crossing.tip]).trans_lt s.fit.one_lt_radius))]
    with t k n y
  rw [pullFrame_eq, d_rise, ContinuousLinearMap.comp_id]
  refine (frame_eq u card (y, t) ⟨(mem_ball_zero_iff.mp y.prop).trans s.fit.one_lt_radius, n⟩).trans
    ?_
  rw [← foot b]
  exact congrArg Fiber.frame (u.ends tail k y)

variable (ρ) (i : I) (b : Bool)

def shift : PortCoordinates → Manifold.Collars.DiskPoint × ℝ :=
  Prod.map (ρ.points i).chart (fun t => tip b + t)

def cusp := rise ∘ shift ρ i b

def cap (s : BoxChart M V) := s.f ∘ cusp ρ i b

section
omit [Finite I]
lemma shift_zero :
    shift ρ i b 0 = (ρ.pt i, tip b) :=
  Prod.ext (ρ.points i).chart_zero (add_zero _)

lemma shift_here : LocalDiffeoAt PortSpace Spine (shift ρ i b) (0 : PortCoordinates) :=
  (ρ.points i).chart_positive.regular.prod
    ((Manifold.Orientation.positive_real (f := fun t => tip b + t) (by fun_prop) (by simp)).regular
        _)

lemma cusp_here : LocalDiffeoAt PortSpace smoothBox (cusp ρ i b) (0 : PortCoordinates) :=
  (rise_here _).comp (shift_here ..)

lemma cusp_cube (s : BoxChart M V) : ∀ᶠ z in 𝓝 (0 : PortCoordinates), cusp ρ i b z ∈ cube s.r := by
  have k := continuous_const (y := tip b) |>.add
    (continuous_snd (X := DiskVec)) |>.abs |>.continuousAt (x := 0)
  filter_upwards [k.eventually (gt_mem_nhds ((show |tip b + (0:PortCoordinates).2| = 1 by
    cases b <;> simp [tip]).trans_lt s.fit.one_lt_radius))] with z hz
  exact ⟨(mem_ball_zero_iff.mp (shift ρ i b z).1.prop).trans s.fit.one_lt_radius, hz⟩

lemma cap_here (s : BoxChart M V) :
    LocalDiffeoAt PortSpace (Inner M) (cap ρ i b s) (0 : PortCoordinates) :=
  LocalDiffeoAt.comp (show LocalDiffeoAt smoothBox (Inner M) s.f (cusp ρ i b 0) from
    (s.fit.pos _ (cusp_cube ρ i b s).self_of_nhds).regular) (cusp_here ..)

end
variable {ρ}

lemma BraidPicture.axis (h : BraidPicture s x w) :
    pullFrame PortSpace (B := Inner M) (cap ρ i b s) w =ᶠ[𝓝 (0 : PortCoordinates)] axis := by
  have q := shift_here ρ i b
  have t : Tendsto (Prod.snd ∘ shift ρ i b) (𝓝 (0 : PortCoordinates)) (𝓝 (tip b)) := by
    have j := q.continuous
    rw [ContinuousAt, shift_zero] at j
    exact continuous_snd.continuousAt.tendsto.comp j
  filter_upwards [q.near, cusp_cube ρ i b s, (cusp_here ρ i b).near,
    t.eventually (h.tip_tail b), ρ.patch_axis i] with z hz cm cz j eq
  calc
    _ = pullFrame PortSpace (B := smoothBox) (cusp ρ i b) (pullFrame smoothBox s.f w) z :=
      (cz.smoothAt.pullFrame_comp (LocalDiffeoAt.smoothAt (s.fit.pos _ cm).regular) _).symm
    _ = pullFrame PortSpace (B := Spine) (shift ρ i b) (pullFrame Spine (B := smoothBox) rise (pullFrame smoothBox s.f w)) z :=
      (hz.smoothAt.pullFrame_comp (rise_here _).smoothAt _).symm
    _ = pullFrame PortSpace (B := Spine) (shift ρ i b) (pullFrame Spine (B := DiskManifold) Prod.fst ρ.spots.w) z :=
      pullFrame_mono (j (shift ρ i b z).1)
    _ = Skein.WeightedTangle.axis z :=
      (hz.smoothAt.pullFrame_comp smoothAt_fst _).trans eq

namespace BraidPicture
variable (h : BraidPicture s x w)

abbrev along := fun _ : Topology.Prism.unit => h.draft

lemma chartPullback : AtInput h.along Topology.Prism.unit.point
    (fun _ => cap ρ i b s) 1 b () (fun _ => ρ.pin i b) := by
  refine ⟨rfl, rfl, .of_forall fun y => congrArg s.f ?_⟩
  exact Prod.ext (congrArg Subtype.val (Stacking.pin_half ρ i b y.2).1)
    (Stacking.pin_half ρ i b y.2).2

lemma unseat : InExterior h.along Topology.Prism.unit.point (fun _ => cap ρ i b s) (!b) := by
  have t := continuous_snd.continuousAt.tendsto.comp (halfGerm_inc Topology.Prism.unit.point (!b))
  filter_upwards [t.eventually (cusp_cube ρ i b s)] with y hy
  apply Set.ext_iff.mp h.exterior_eq_compl _ |>.mpr
  apply s.outside hy
  change 1 ≤ |tip b + (inc (!b) y.2).2|
  have p := y.2.2.prop.1
  cases b
  · exact le_abs.mpr (.inr (by change 1 ≤ -(-1 + -y.2.2.val); linarith))
  · exact le_abs.mpr (.inl (by change 1 ≤ 1 + y.2.2.val; linarith))

lemma seam : Seam h.along Topology.Prism.unit.point (fun _ => cap ρ i b s) 1 where
  plot := .const (cap_here ρ i b s).smoothAt
  localDiffeoAt := cap_here ..
  cut := by
    have t : Tendsto (fun y => (y.2, 0))
        (𝓝 (Topology.Prism.unit.point, (0 : DiskVec))) (𝓝 (0 : PortCoordinates)) :=
      (continuous_snd.prodMk continuous_const).continuousAt
    filter_upwards [t.eventually (cusp_cube ρ i b s)] with y hy
    apply Set.ext_iff.mp h.exterior_eq_compl _ |>.mpr
    apply s.outside hy
    change 1 ≤ |tip b + 0|
    cases b <;> simp [tip]
  through := by
    have t : Tendsto Prod.snd (𝓝 (Topology.Prism.unit.point, (0 : PortCoordinates))) (𝓝 0) :=
      continuous_snd.continuousAt
    filter_upwards [t.eventually (h.axis i b)] with y hy m d
    change pullFrame PortSpace _ (h.draft.profile d) _ = _
    rcases eq_or_ne d 1 with rfl|n
    · rw [weightedAxis, ite_eq_left rfl]
      exact (pullFrame_mono (h.frame_eq_on_exterior m)).trans hy
    rw [h.draft_alone d n, weightedAxis, ite_eq_right n.symm]; rfl
  sides c := by
    rcases eq_or_ne c b with rfl|n
    · exact .inr ⟨_, _, ρ.runs_pin i c, h.chartPullback i c⟩
    rw [show c = !b from by cases c <;> cases b <;> first | rfl | exact (n rfl).elim]
    exact .inl (h.unseat i b)

include h in
lemma eq_cusp_of_mem_support {q} (m : q ∈ slab) (k : q ∉ cube 1) (n : s.f q ∈ Skein.TangleCategory.support w) :
    ∃ i b, q = cusp ρ i b 0 := by
  have f := s.slab_cube m
  obtain ⟨u, _, foot, card⟩ := h.acts
  have e : q ∈ Skein.TangleCategory.support (pullFrame smoothBox s.f w) :=
    (LocalDiffeoAt.supp_iff (s.fit.pos q f).regular).mpr n
  obtain ⟨i, t⟩ : ∃ i, q.1 = u.path i q.2 := by
    by_contra! b
    exact e (card.off q f b)
  have r : ‖q.1‖ < 1 := t.symm ▸ mem_ball_zero_iff.mp ((u.strands i).position q.2).prop
  obtain ⟨b, z⟩ : ∃ b, q.2 = tip b := by
    have hz : q.2 ∈ Icc (-1) 1 := m.2
    rcases hz.1.eq_or_lt with h|h
    · exact ⟨false, h.symm⟩
    rcases hz.2.eq_or_lt with g|g
    · exact ⟨true, g⟩
    exact (k ⟨r, abs_lt.mpr ⟨h, g⟩⟩).elim
  rw [z] at t
  obtain ⟨j, d⟩ := (ρ.supp ((u.endpoints b).pt i)).mp (by
    rw [← foot]; exact ((u.endpoints b).supp _).mpr ⟨i, rfl⟩)
  refine ⟨j, b, ?_⟩
  rw [cusp, comp_apply, shift_zero, d]
  exact Prod.ext t z

lemma clear : MatchedPorts h.along Topology.Prism.unit.point where
  input _ u r := by
    obtain ⟨i, b, rfl⟩ := ρ.is_pin r
    exact .inr ⟨_, h.seam i b, h.chartPullback i b⟩
  output _ r := by
    obtain ⟨j, _⟩ := r
    exact Fin.elim0 (j Topology.Prism.unit.point)
  free_or_seam c y _ k := by
    change h.draft.profile c y ≠ 0 at k
    obtain rfl : c = 1 := by_contra fun n => k (congrFun (h.draft_alone c n) y)
    have m : y ∈ Exterior h.draft.placements := by_contra fun n => k (h.draft.erased 1 n)
    rw [h.frame_eq_on_exterior m] at k
    by_cases p : y ∈ s.f '' slab
    · obtain ⟨q, n, rfl⟩ := p
      have no : q ∉ cube 1 := by
        rw [h.exterior_eq_compl, s.slot_range] at m
        exact fun i => m ⟨q, i, rfl⟩
      obtain ⟨i, b, rfl⟩ := h.eq_cusp_of_mem_support n no k
      exact .inr ⟨_, h.seam i b, rfl⟩
    left
    filter_upwards [continuous_snd.continuousAt.eventually
      (s.isCompact_image_slab.isClosed.isOpen_compl.eventually_mem p)] with v hv
    change v.2 ∈ Exterior h.draft.placements
    rw [h.exterior_eq_compl]
    exact fun ⟨a, e⟩ => hv ⟨_, cylinderInclusion_slab a, e⟩

def insertion : RegularOp (fun _ : Unit => ρ.unitSite) (vac M) :=
  ⟨⟨h.draft, h.clear⟩, h.draft_alone.disjointWeights⟩

def coupon (X : Labels) : Context X True ρ.unitSite (vac M) := Term.pure X h.insertion

lemma line (X : Labels) :
    (h.coupon X).fill (.of _ x) = linkTerm X M w := by
  rw [coupon, Context.fill, Term.plug_of]
  refine ClosedTerm.ext (congrArg ColoredTangle.profile h.sample.hit) rfl

lemma safe (X : Labels) :
    (allowedSupport False (h.coupon X)).2 ⊆ V := by
  rw [allowedSupport, RawSupport.footprint_neg not_false]
  refine union_subset ?_ ?_
  · intro y e
    exact (e (congrFun (h.draft_alone 0 zero_ne_one) y)).elim
  have e : (framedSupport (h.coupon X)).hole = range s.slot.f := by
    change MarkedWire.chartRanges (∅ : Set (Mark X M)) ∪
      (⋃ _ : Unit, range s.slot.f) = _
    rw [iUnion_const]
    simp [MarkedWire.chartRanges]
  rw [e]
  have j : range s.slot.f ⊆ s.f '' slab :=
    range_subset_iff.mpr fun _ => ⟨_, cylinderInclusion_slab _, rfl⟩
  intro y m
  obtain ⟨q, n, rfl⟩ := (closure_minimal j s.isCompact_image_slab.isClosed) m.2
  exact s.fit.into (s.slab_cube n)

lemma coupon_eq {y : RegularTangle ρ.unitSite} {v} (g : BraidPicture s y v) (X : Labels)
    (e : EqOn w v (s.f '' cube 1)ᶜ) :
    h.coupon X = g.coupon X := by
  refine Term.ext ?_ rfl (fun _ => rfl)
  change h.draft.profile = g.draft.profile
  funext c
  rcases eq_or_ne c 1 with rfl|n
  · funext z
    have i := (h.exterior_eq_compl.trans g.exterior_eq_compl.symm)
    by_cases m : z ∈ Exterior h.draft.placements
    · rw [h.frame_eq_on_exterior m, g.frame_eq_on_exterior (i ▸ m)]
      rw [h.exterior_eq_compl, s.slot_range] at m
      exact e m
    rw [h.draft.erased 1 m, g.draft.erased 1 (i ▸ m)]
  rw [h.draft_alone c n, g.draft_alone c n]

lemma again {y : RegularTangle ρ.unitSite} {v} (g : BraidPicture s y v) (X : Labels)
    (e : EqOn w v (s.f '' cube 1)ᶜ) :
    (h.coupon X).fill (.of _ y) = linkTerm X M v := by
  rw [h.coupon_eq g X e, g.line]

end BraidPicture
end BraidBox

end Sweep

end

end OAI.Geometry.ExoticSphere
