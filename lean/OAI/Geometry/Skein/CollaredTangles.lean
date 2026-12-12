import OAI.Geometry.Skein.CouponArray.PictureArrays
import OAI.Geometry.Skein.CylinderDecorations

/-!
Uniform collar bounds allow tangle families to be restricted to a box and extended across its ends.
-/

namespace OAI.Geometry.Skein.Coupon

noncomputable section

open TangleCategory Skein Set

abbrev Color := Configuration Manifold.Collars.planeDisk × Configuration Manifold.Collars.planeDisk

end

end OAI.Geometry.Skein.Coupon

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical
open TangleCategory

lemma exists_uniform_threshold {X : Type} [TopologicalSpace X] {c : Set X}
    (k : IsCompact c) (d : X → ℝ) (hd : ContinuousOn d c)
    (p : X → Prop)
    (h : ∀ x ∈ c, 1 ≤ d x → ∀ᶠ y in 𝓝[c] x, p y) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ x ∈ c, r ≤ d x → p x := by
  let s := c ∩ closure {x | x ∈ c ∧ ¬p x}
  have e (x) (hx : x ∈ c) (n : ¬ p x) : x ∈ s :=
    ⟨hx, subset_closure ⟨hx, n⟩⟩
  by_cases g : s.Nonempty
  swap
  · exact ⟨1/2,by norm_num, by norm_num, fun x hx _ =>
      not_not.mp fun n => g ⟨x, e x hx n⟩⟩
  obtain ⟨x, ⟨hx, hc⟩, m⟩ := (k.inter_right isClosed_closure).exists_isMaxOn g
    (hd.mono inter_subset_left)
  have l : d x < 1 := by
    by_contra! n
    obtain ⟨y, k, m⟩ := mem_closure_iff_nhds.mp hc _
      (eventually_nhdsWithin_iff.mp (h x hx n))
    exact m.2 (k m.1)
  obtain ⟨r, L, R⟩ := exists_between (max_lt (show (0 : ℝ) < 1 from zero_lt_one) l)
  exact ⟨r, (max_lt_iff.mp L).1, R, fun y hy t =>
    not_not.mp fun n => ((m (e y hy n)).trans_lt (max_lt_iff.mp L).2).not_ge t⟩

def box : Set BoxCoordinates := Metric.closedBall (0 : Diagram.Plane) 1 ×ˢ Icc (-1 : ℝ) 1

lemma compact_box : IsCompact box :=
  (isCompact_closedBall ..).prod isCompact_Icc

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {p : P.X}

lemma uniform_threshold_box (hs : IsCompact s)
    (d : P.X × BoxCoordinates → ℝ) (hd : ContinuousOn d (s ×ˢ box))
    (p : P.X × BoxCoordinates → Prop)
    (h : ∀ q ∈ s, ∀ x ∈ box, 1 ≤ d (q, x) → ∀ᶠ z in fiberNhds s (q, x), p z) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ q ∈ s, ∀ x ∈ box, r ≤ d (q, x) → p (q, x) :=
  let ⟨_, a, b, k⟩ := exists_uniform_threshold (hs.prod compact_box) d hd p
    (fun _ hz l => (h _ hz.1 _ hz.2 l).filter_mono
      (nhdsWithin_mono _ (fun _ h => h.1)))
  ⟨_, a, b, fun _ hx _ hy => k _ ⟨hx, hy⟩⟩

lemma box_iff (x : BoxCoordinates) : x ∈ box ↔ ‖x.1‖ ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1 := by
  simp [box, Metric.mem_closedBall]

lemma DiskConfig.vertical_eq_zero (i : DiskConfig) {x : BoxCoordinates} (hx : 1 ≤ ‖x.1‖) :
    straight i.frame x = 0 :=
  straight_eq_zero_iff.mpr (not_not.mp fun n => hx.not_gt (i.inside _ n))

namespace WiredDiagram

variable {v : P.X → WiredDiagram} (hv : DiagramData.IsRegularFamily P s
    (fun q => (v q).toDiagramData))
include hv

lemma strong_stops (hs : IsCompact s) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ p ∈ s,
      (∀ x : BoxCoordinates, x.2 ≤ -r → (v p).wire x = straight (v p).bot.frame x) ∧
      (∀ x : BoxCoordinates, r ≤ x.2 → (v p).wire x = straight (v p).top.frame x) := by
  obtain ⟨l, a, b, L⟩ := uniform_threshold_box hs (fun z => -z.2.2)
    continuous_snd.snd.neg.continuousOn
    (fun z => (v z.1).wire z.2 = straight (v z.1).bot.frame z.2)
    (fun _ hp _ _ hx => hv.low _ hp _ (by simpa using neg_le_neg hx))
  obtain ⟨r, c, d, R⟩ := uniform_threshold_box hs (fun z => z.2.2)
    continuous_snd.snd.continuousOn
    (fun z => (v z.1).wire z.2 = straight (v z.1).top.frame z.2)
    (fun _ hp _ _ hx => hv.high _ hp _ hx)
  refine ⟨_, a.trans_le (le_max_left _ r), max_lt b d, fun p hp => ⟨?_, ?_⟩⟩
  · intro x hx
    have t : x.2 ≤ -l := hx.trans (neg_le_neg (le_max_left ..))
    rcases le_total x.2 (-1) with h|h
    · exact (v p).low h
    rcases le_total 1 ‖x.1‖ with k|k
    · rw [(v p).side k, DiskConfig.vertical_eq_zero _ k]
    exact L p hp x ((box_iff _).mpr ⟨k, h, by linarith⟩) (by simpa using neg_le_neg t)

  · intro x hx
    have t := (le_max_right ..).trans hx
    rcases le_total 1 x.2 with h|h
    · exact (v p).high h
    rcases le_total 1 ‖x.1‖ with k|k
    · rw [(v p).side k, DiskConfig.vertical_eq_zero _ k]
    exact R p hp x ((box_iff _).mpr ⟨k, by linarith, h⟩) t

lemma strong_side (hs : IsCompact s) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ p ∈ s, ∀ x : BoxCoordinates, r ≤ ‖x.1‖ → (v p).wire x = 0 := by
  obtain ⟨r, c, d, R⟩ := uniform_threshold_box hs (fun z => ‖z.2.1‖)
    continuous_snd.fst.norm.continuousOn
    (fun z => (v z.1).wire z.2 = 0)
    (fun _ hp _ _ hx => hv.side _ hp _ hx)
  refine ⟨_, c, d, fun p hp x hx => ?_⟩
  rcases le_total 1 ‖x.1‖ with k|k
  · exact (v p).side k
  rcases le_total x.2 (-1) with t|t
  · have e := R p hp (x.1, -1) ((box_iff _).mpr ⟨k, le_rfl, by norm_num⟩) hx
    rw [(v p).low t]
    rw [(v p).low (by exact le_rfl)] at e
    have e' := straight_eq_zero_iff.mp e
    exact straight_eq_zero_iff.mpr e'
  rcases le_total 1 x.2 with u|u
  · have e := R p hp (x.1, 1) ((box_iff _).mpr ⟨k, by norm_num, le_rfl⟩) hx
    rw [(v p).high u]
    rw [(v p).high (by exact le_rfl)] at e
    have e' := straight_eq_zero_iff.mp e
    exact straight_eq_zero_iff.mpr e'

  exact R p hp x ((box_iff _).mpr ⟨k, t, u⟩) hx

end WiredDiagram

end

end OAI.Geometry.Skein.CouponArray.Diagram

namespace OAI.Geometry.Skein.CouponArray.Diagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
open scoped Classical
open TangleCategory

open SpatialAlgebra PhasedTangle Cylinder Skein

abbrev Boundary := Coupon.Color

namespace Boundary

def boundaryPair : Diagram.Boundary ≃ BoundaryPair := asDiskConfig.prodCongr asDiskConfig

abbrev edge (c : Diagram.Boundary) := Boundary.bare c.1 c.2

abbrev signature (c : Diagram.Boundary) : Background .bare diskCylinder := c.edge.signature

end Boundary

abbrev OpenCylinder := surface.prod openBand

abbrev InfiniteCylinder := infiniteCylinder Manifold.Collars.planeDisk

abbrev openCylinderVal (z : OpenCylinder.X) : BoxCoordinates := (diskVal z.1, z.2.val)

abbrev infiniteCylinderVal (z : InfiniteCylinder.X) : BoxCoordinates := (diskVal z.1, z.2)

lemma openCylinder_isLocalDiffeomorph (z : OpenCylinder.X) :
    LocalDiffeoAt OpenCylinder smoothBox openCylinderVal z :=
  (isLocalDiffeomorph_diskVal z.1).prod (band_here _)

lemma infiniteCylinder_isLocalDiffeomorph (z : InfiniteCylinder.X) :
    LocalDiffeoAt InfiniteCylinder smoothBox infiniteCylinderVal z :=
  (isLocalDiffeomorph_diskVal z.1).prod localDiffeoAt_id

lemma d_infiniteCylinder (z : InfiniteCylinder.X) :
    derivAt InfiniteCylinder smoothBox infiniteCylinderVal z = ContinuousLinearMap.id ℝ _ := by
  refine (((isLocalDiffeomorph_diskVal z.1).smoothAt.comp (smoothAt_fst (z := z))).d_pair
      smoothAt_snd).trans ?_
  rw [(isLocalDiffeomorph_diskVal z.1).smoothAt.d_comp smoothAt_fst, d_diskVal, d_fst, d_snd]
  rfl

lemma d_band (x : Band) :
    derivAt openBand R Subtype.val x = ContinuousLinearMap.id ℝ _ :=
  mfderiv_extChartAt_self (I := openBand.atlas.I) (x := x)

lemma d_openCylinder (z : OpenCylinder.X) :
    derivAt OpenCylinder smoothBox openCylinderVal z = ContinuousLinearMap.id ℝ _ := by
  refine (((isLocalDiffeomorph_diskVal z.1).smoothAt.comp (smoothAt_fst (z := z))).d_pair
    ((band_here z.2).smoothAt.comp smoothAt_snd)).trans ?_
  rw [(isLocalDiffeomorph_diskVal z.1).smoothAt.d_comp smoothAt_fst,
    (band_here z.2).smoothAt.d_comp smoothAt_snd, d_diskVal, d_band, d_fst, d_snd]
  rfl

lemma d_rib (z : OpenCylinder.X) :
    derivAt OpenCylinder InfiniteCylinder bandIncl z = ContinuousLinearMap.id ℝ _ := by
  refine ((smoothAt_fst (z := z)).d_pair ((band_here z.2).smoothAt.comp smoothAt_snd)).trans ?_
  rw [(band_here z.2).smoothAt.d_comp smoothAt_snd, d_band, d_fst, d_snd]
  rfl

lemma back_infiniteCylinder (t : WireFrame) :
    pullFrame InfiniteCylinder infiniteCylinderVal (show Frame smoothBox from t) = t ∘
      infiniteCylinderVal := by
  funext z
  change (t _).comp (derivAt InfiniteCylinder smoothBox infiniteCylinderVal z) = _
  rw [d_infiniteCylinder]; rfl

lemma back_openCylinder (t : WireFrame) :
    pullFrame OpenCylinder openCylinderVal (show Frame smoothBox from t) = t ∘ openCylinderVal := by
  funext z
  change (t _).comp (derivAt OpenCylinder smoothBox openCylinderVal z) = _
  rw [d_openCylinder]; rfl

lemma openCylinder_inj : Injective openCylinderVal :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

lemma openCylinder_in (z : OpenCylinder.X) : openCylinderVal z ∈ boxInterior :=
  ⟨(in_disk _).mp z.1.prop, by rw [Real.norm_eq_abs, abs_lt]; exact z.2.prop⟩

lemma openCylinder_range : range openCylinderVal = boxInterior := by
  refine (range_subset_iff.mpr openCylinder_in).antisymm ?_
  rintro x ⟨a, b⟩
  rw [Real.norm_eq_abs, abs_lt] at b
  exact ⟨(⟨_, (in_disk _).mpr a⟩, ⟨_, b⟩), rfl⟩

lemma look_tip (a : Configuration Manifold.Collars.planeDisk) :
    gaugePull InfiniteCylinder Prod.fst 1 (unphasedBoundary a).field =
      makeField (straight (asDiskConfig a).frame ∘ infiniteCylinderVal) 1 := by
  refine Field.ext (funext fun z => ?_) (div_one _)
  change (a.w z.1).comp (derivAt InfiniteCylinder surface Prod.fst z) =
    (Diagram.extendFrame a (diskVal z.1)).comp (derivAt smoothBox smoothPlane Prod.fst (infiniteCylinderVal z))
  rw [d_fst, d_fst, show Diagram.extendFrame a (diskVal z.1) = _ from congrFun
      (extendFrame_val a) z.1]
  rfl

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X} {p : P.X}

lemma regularAt_infiniteCylinder (hp : p ∈ s) (z : InfiniteCylinder.X) (v : P.X → WireFrame) :
    RegularFamilyAt P smoothBox s v (p, infiniteCylinderVal z) ↔
    RegularFamilyAt P InfiniteCylinder s (fun q => v q ∘ infiniteCylinderVal) (p, z) := by
  have h :
      FiberwiseDiffeoAt P InfiniteCylinder smoothBox (infiniteCylinderVal ∘ Prod.snd) s (p, z) :=
    ⟨hp, ((infiniteCylinder_isLocalDiffeomorph z).smoothAt.comp smoothAt_snd).smoothGermWithin, infiniteCylinder_isLocalDiffeomorph z⟩
  rw [show (fun q => v q ∘ infiniteCylinderVal) = pullFamily InfiniteCylinder smoothBox
      (infiniteCylinderVal ∘ Prod.snd) v from
    funext fun _ => (back_infiniteCylinder _).symm]
  exact ⟨h.pull, h.regularFamily_of_pullback⟩

structure Tangle (c : Diagram.Boundary) extends WiredDiagram where
  bot_eq : bot = asDiskConfig c.1
  top_eq : top = asDiskConfig c.2
  empty : slots = ∅

namespace Tangle

lemma same {c : Diagram.Boundary} {v w : Diagram.Tangle c} (e : v.wire ∘ openCylinderVal = w.wire ∘
      openCylinderVal) :
    v = w := by
  have h : v.toWiredDiagram = w.toWiredDiagram := by
    have l := v.bot_eq.trans w.bot_eq.symm
    have r := v.top_eq.trans w.top_eq.symm
    refine WiredDiagram.ext (DiagramData.ext l r (funext fun x => ?_) (by rw [v.empty, w.empty]))
    by_cases hx : x ∈ boxInterior
    · obtain ⟨y, rfl⟩ := openCylinder_range.symm.subset hx
      exact congrFun e y
    · exact v.toWiredDiagram.out _ l r hx
  cases v; cases w; cases h; rfl

abbrev IsFamily (P : OpenManifold k) (s : Set P.X) {c : P.X → Diagram.Boundary}
    (v : ∀ p, Diagram.Tangle (c p)) :=
  DiagramData.IsRegularFamily P s (fun p => (v p).toDiagramData)

lemma isFamily_const {c : Diagram.Boundary} (v : Diagram.Tangle c) : IsFamily P s (fun _ => v) :=
  v.isRegularFamily

def wireFrame {c : Diagram.Boundary} (v : Diagram.Tangle c) : Field InfiniteCylinder :=
  makeField (v.wire ∘ infiniteCylinderVal) 1

variable {c : P.X → Diagram.Boundary} {v : ∀ p, Diagram.Tangle (c p)}

lemma isFramedFamily (h : IsFamily P s v) :
    CompatibleFamily .bare P InfiniteCylinder s (fun p => (c p).edge.src.phases ∘ Prod.fst)
      (fun p => wireFrame (v p)) :=
  fun _ hp => ⟨(regularAt_infiniteCylinder hp _ _).mp ((h.regularAt _ hp _).regular (by
    rw [empty]; exact fun _ hg => hg.elim)),fun _ => rfl,by simp⟩

lemma compact_support (hs : IsCompact s) (h : IsFamily P s v) :
    ∀ᶠ y in cocompact Manifold.Collars.planeDisk.X, ∀ p ∈ s, ∀ x, wireFrame (v p) (y, x) = 0 := by
  obtain ⟨r, _, l, g⟩ := WiredDiagram.strong_side (v := fun p => (v p).toWiredDiagram) h hs
  have iv : IsInducing diskVal := .subtypeVal
  have k : IsCompact (diskVal ⁻¹' Metric.closedBall 0 r) :=
    (iv.isCompact_preimage_iff (fun y hy =>
      ⟨⟨y, (in_disk y).mpr (lt_of_le_of_lt
        (by simpa [Metric.mem_closedBall] using hy) l)⟩,rfl⟩)).mpr (isCompact_closedBall ..)
  filter_upwards [k.compl_mem_cocompact]
  intro y hy p hp x
  have t : diskVal y ∉ Metric.closedBall 0 r := hy
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at t
  exact Fiber.ext (g p hp _ t.le) rfl

lemma vertical_ends (hs : IsCompact s) (h : IsFamily P s v) :
    ∃ d, 0 < d ∧ d < 1 ∧ ∀ p ∈ s, ConstantEnds (c p).edge (wireFrame (v p)) d := by
  obtain ⟨d, a, b, t⟩ := WiredDiagram.strong_stops (v := fun p => (v p).toWiredDiagram) h hs
  refine ⟨d, a, b, fun p hp => ?_⟩
  constructor
  · intro z hz
    refine Eq.trans ?_ (congrFun (look_tip (c p).1).symm z)
    have e := (t p hp).1 (infiniteCylinderVal z) hz
    rw [bot_eq] at e; exact Fiber.ext e rfl
  · intro z hz
    refine Eq.trans ?_ (congrFun (look_tip (c p).2).symm z)
    have e := (t p hp).2 (infiniteCylinderVal z) hz
    rw [top_eq] at e; exact Fiber.ext e rfl

def flat {c : Diagram.Boundary} (v : Diagram.Tangle c) : ExtendedDecoration c.edge where
  field := wireFrame v
  phaseCondition z :=
    (isFramedFamily (P := R) (s := univ) (isFamily_const v) ((0 : ℝ), z) trivial).fiberwise trivial
      (Eventually.of_forall (fun _ => trivial))
  small := (compact_support (P := R) (s := {(0 : ℝ)}) isCompact_singleton (isFamily_const v)).mono
    (fun _ h => h _ rfl)
  constantEnds :=
    let ⟨_, a, b, k⟩ :=
      vertical_ends (P := R) (s := {(0 : ℝ)}) isCompact_singleton (isFamily_const v)
    ⟨_, a, b, k _ rfl⟩

lemma isFlatFamily (hs : IsCompact s) (h : IsFamily P s v) :
    ExtendedDecorationFamily P s (fun p => flat (v p)) := by
  refine ⟨⟨BoundaryFamilyOn.of_unphased ?_, BoundaryFamilyOn.of_unphased ?_⟩, isFramedFamily h,
      compact_support hs h, vertical_ends hs h⟩
  · change SpotPlot P _ s (fun p => (c p).1)

    rw [show (fun p => (c p).1) = asDiskConfig.symm ∘ (fun p => (v p).bot) from
      funext fun p => by simp only [comp_apply,bot_eq,Equiv.symm_apply_apply]]
    exact IsFamily_back hs h.bot
  · change SpotPlot P _ s (fun p => (c p).2)
    rw [show (fun p => (c p).2) = asDiskConfig.symm ∘ (fun p => (v p).top) from
      funext fun p => by simp only [comp_apply,top_eq,Equiv.symm_apply_apply]]
    exact IsFamily_back hs h.top

def act {c : Diagram.Boundary} (v : Diagram.Tangle c) : DecoratedTangle c.signature := v.flat.act

lemma act_w {c : Diagram.Boundary} (v : Diagram.Tangle c) :
    (act v).tangle.w = v.wire ∘ openCylinderVal := by
  funext z
  change (v.wire (openCylinderVal z)).comp (derivAt OpenCylinder InfiniteCylinder bandIncl z) = _
  rw [d_rib]; rfl

lemma isTangleFamily (hs : IsCompact s) (h : IsFamily P s v) :
    DecoratedTangleFamilyOn P s (fun p => act (v p)) :=
  (isFlatFamily hs h).act

def zeroFill (t : Frame InfiniteCylinder) : WireFrame :=
  fun x => if h : x.1 ∈ disk 2 then t (⟨x.1, h⟩, x.2) else 0

lemma zeroFill_val (t : Frame InfiniteCylinder) : zeroFill t ∘ infiniteCylinderVal = t :=
  funext fun z => dite_eq_left z.1.prop

def extendFlat {c : Diagram.Boundary} (a : ExtendedDecoration c.edge) : DiagramData where
  bot := asDiskConfig c.1
  top := asDiskConfig c.2
  wire := zeroFill a.field.frame
  slots := ∅

variable {a : ∀ p, ExtendedDecoration (c p).edge}

lemma extendFlat_side (h : ExtendedDecorationFamily P s a)
    (p : P.X) (x : BoxCoordinates) (hx : x.1 ∉ disk 2) :
    ∀ᶠ z in fiberNhds s (p, x), (extendFlat (a z.1)).wire z.2 = 0 := by
  obtain ⟨K, k, m⟩ := mem_cocompact.mp h.small
  have : T2Space smoothPlane.X := inferInstanceAs (T2Space Diagram.Plane)
  have off : (diskVal '' K)ᶜ ∈ 𝓝 x.1 :=
    (k.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
      (fun ⟨y, _, h⟩ => hx (h ▸ y.prop))
  filter_upwards [self_mem_nhdsWithin, continuousWithinAt_snd.fst.tendsto off]
  intro z hz n
  change zeroFill _ _ = _
  unfold zeroFill
  split
  · exact congrArg Fiber.frame (m (fun e => n ⟨_, e, rfl⟩) _ hz _)
  · rfl

lemma extendFlat_stops {c : Diagram.Boundary} (a : ExtendedDecoration c.edge)
    {d : ℝ} (h : ConstantEnds c.edge a.field d) (x : BoxCoordinates) :

    (x.2 ≤ -d → (extendFlat a).wire x = straight (extendFlat a).bot.frame x) ∧
    (d ≤ x.2 → (extendFlat a).wire x = straight (extendFlat a).top.frame x) := by
  by_cases hx : x.1 ∈ disk 2
  · let z : InfiniteCylinder.X := (⟨x.1, hx⟩, x.2)
    have e : (extendFlat a).wire x = (a.field z).frame := dite_eq_left hx
    exact ⟨fun l => e.trans (congrArg Fiber.frame ((h.west z l).trans (congrFun (look_tip c.1) z))),
      fun l => e.trans (congrArg Fiber.frame ((h.east z l).trans (congrFun (look_tip c.2) z)))⟩
  · have e : (extendFlat a).wire x = 0 := dite_eq_right hx
    have k := not_lt.mp ((in_disk _).not.mp hx)
    rw [e, DiskConfig.vertical_eq_zero _ k, DiskConfig.vertical_eq_zero _ k]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

lemma extendFlat_isRegularFamily (h : ExtendedDecorationFamily P s a) :
    DiagramData.IsRegularFamily P s (fun p => extendFlat (a p)) := by
  obtain ⟨d, _, r, t⟩ := h.constantEnds
  refine ⟨family_extendFrame h.boundary.src.spots, family_extendFrame h.boundary.tgt.spots,
      SlotFamily.empty,
    fun p hp x => RegularAt.empty ?_,
    fun p _ x hx => extendFlat_side h p x ((in_disk _).not.mpr hx.not_gt), ?_, ?_⟩
  · by_cases hx : x.1 ∈ disk 2
    · let z : InfiniteCylinder.X := (⟨x.1, hx⟩, x.2)
      apply (regularAt_infiniteCylinder hp z (fun q => (extendFlat (a q)).wire)).mpr

      rw [show (fun q => (extendFlat (a q)).wire ∘ infiniteCylinderVal) =
          (fun q => (a q).field.frame) from
        funext fun _ => zeroFill_val _]
      exact (h.phaseCondition _ hp).regularFrame
    · exact regularFamilyAt_zero.congr ((extendFlat_side h p x hx).mono fun _ => Eq.symm)
  · intro p hp x hx
    have e : ∀ᶠ z in fiberNhds s (p, x), z.2.2 < -d :=
      continuousWithinAt_snd.snd.tendsto (gt_mem_nhds (hx.trans_lt (neg_lt_neg r)))
    filter_upwards [self_mem_nhdsWithin, e]
    exact fun _ hz k => (extendFlat_stops _ (t _ hz) _).1 k.le
  · intro p hp x hx
    have e : ∀ᶠ z in fiberNhds s (p, x), d < z.2.2 :=
      continuousWithinAt_snd.snd.tendsto (lt_mem_nhds (r.trans_le hx))
    filter_upwards [self_mem_nhdsWithin, e]
    exact fun _ hz k => (extendFlat_stops _ (t _ hz) _).2 k.le

def fromFlat {c : Diagram.Boundary} (a : ExtendedDecoration c.edge) : Diagram.Tangle c where
  toDiagramData := extendFlat a
  regularData := extendFlat_isRegularFamily (ExtendedDecorationFamily.const a)
  bot_eq := rfl
  top_eq := rfl
  empty := rfl

lemma flat_fromFlat {c : Diagram.Boundary} (a : ExtendedDecoration c.edge) :
    (fromFlat a).flat = a :=
  ExtendedDecoration.ext (Field.ext (zeroFill_val _)
      (funext fun z => ((a.phaseCondition z).unphased rfl).symm))

def fromAct {c : Diagram.Boundary} (a : DecoratedTangle c.signature) : Diagram.Tangle c :=
  fromFlat a.flat

lemma from_isFamily {a : ∀ p, DecoratedTangle (c p).signature} (h : DecoratedTangleFamilyOn P s a) :
    IsFamily P s (fun p => fromAct (a p)) :=
  extendFlat_isRegularFamily h.flat

lemma act_fromAct {c : Diagram.Boundary} (a : DecoratedTangle c.signature) :
    (fromAct a).act = a := by
  rw [act, fromAct, flat_fromFlat, DecoratedTangle.flat_decoratedTangle]

lemma act_inj (c : Diagram.Boundary) : Injective (act (c := c)) := by
  intro v w e
  apply same
  rw [← act_w, ← act_w, e]

lemma fromAct_act {c : Diagram.Boundary} (v : Diagram.Tangle c) : fromAct v.act = v :=
  act_inj _ (act_fromAct _)

end Tangle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {t : Set E}

lemma valid_cover {X : Type} (ht : Topology.AffinePlot.Cell t)
    (A : Topology.AffinePlot X) (R : ∀ {n} (P : OpenManifold n), Set P.X → (P.X → X) → Prop)
    (ok : ∀ {s : Set E} (hs : Topology.AffinePlot.Cell s) (g : E → X),
      A.Admissible hs g ↔ R (vec E) s g)
    (reparam : ∀ {k l} {P : OpenManifold k} {Q : OpenManifold l} {s u r} {g : P.X → X},
      R P s g → SmoothChangeOn Q P u s r → R Q u (g ∘ r))
    {f : t → X} :
    A.IsPlot f ↔ ∀ᶠ p in plotFilter t, R p.P p.s (f ∘ p.r) := by
  rw [plotFilter_iff]
  constructor
  · intro h
    filter_upwards [h.cover] with q a p hp
    obtain ⟨ρ, hρ, r, hr, e⟩ := hp.factor
    rw [e]
    exact reparam ((ok q.cell (f ∘ q.i ∘ ρ)).mp
      (a.admissible (fun x => congrArg (f ∘ q.i) (hρ x)))) hr
  · intro h
    apply Topology.AffinePlot.IsPlot.of_cover ht
    filter_upwards [h] with q h
    obtain ⟨ρ, hρ⟩ := exists_retract q.cell.nonempty
    exact ⟨_, (ok q.cell _).mpr (h _ (plotFilter_std hρ)),
      fun x => congrArg (f ∘ q.i) (hρ x)⟩

lemma WiredDiagram.cover_iff (ht : Topology.AffinePlot.Cell t) {f : t → WiredDiagram} :
    WiredDiagram.plot.IsPlot f ↔ ∀ᶠ p in plotFilter t,
      DiagramData.IsRegularFamily p.P p.s (fun q => (f (p.r q)).toDiagramData) :=

  valid_cover ht WiredDiagram.plot (fun P s g => DiagramData.IsRegularFamily P s (fun q => (g q).toDiagramData))
    (fun _ _ => Iff.rfl) (fun h k => h.reparam k.smooth k.maps)

lemma DiskConfig.cover_iff (ht : Topology.AffinePlot.Cell t) {f : t → DiskConfig} :
    DiskConfig.plot.IsPlot f ↔ ∀ᶠ p in plotFilter t, DiskConfig.IsFamily p.P p.s (f ∘ p.r) :=
  valid_cover ht _ DiskConfig.IsFamily
    (fun _ _ => Iff.rfl) (fun h k => h.reparam k.smooth k.maps)

lemma bar_cover {a b : ArrayIdx} (ht : Topology.AffinePlot.Cell t)
    {f : t → PointwiseBar a b} :
    (Bar.plot a b).IsPlot f ↔ ∀ᶠ p in plotFilter t, Bar.IsSmoothFamily p.P p.s (f ∘ p.r) :=
  valid_cover ht _ Bar.IsSmoothFamily
    (fun _ _ => Bar.ok_iff) (fun h k => h.reparam k.smooth k.maps)

namespace Tangle

variable {c : t → Diagram.Boundary}

lemma actIsPlot (ht : Topology.AffinePlot.Cell t) {v : ∀ p, Diagram.Tangle (c p)}
    (h : WiredDiagram.plot.IsPlot (fun p => (v p).toWiredDiagram)) :
    DecoratedTanglePlot (fun p => (v p).act) :=
  act_plotFilter.mpr (((WiredDiagram.cover_iff ht).mp h).mono fun p e => isTangleFamily p.cp e)

lemma fromIsPlot (ht : Topology.AffinePlot.Cell t) {a : ∀ p, DecoratedTangle (c p).signature}
    (h : DecoratedTanglePlot a) :
    WiredDiagram.plot.IsPlot (fun p => (fromAct (a p)).toWiredDiagram) :=
  (WiredDiagram.cover_iff ht).mpr ((act_plotFilter.mp h).mono fun _ e => from_isFamily e)

end Tangle

end

end OAI.Geometry.Skein.CouponArray.Diagram
