import OAI.Geometry.Skein.Projection.Braid
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Rescaling

/-!
Smooth braid strands and their crossing order determine the diagram of the corresponding tangle in
the disk.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

def BoundedInDisk (f : E → TransversePlane) (s : ℝ → ConormalField E) :=
  ∃ U, IsCompact U ∧ U ⊆ openDisk ∧ ∀ i, MapsTo f (MovieMap.support (s i)) U

lemma isCompact_preimage_plateCoords {U : Set TransversePlane} (h : IsCompact U)
    (k : U ⊆ openDisk) :
    IsCompact (plateCoords ⁻¹' U) := by
  rw [plateCoords_open.isEmbedding.isCompact_iff, image_preimage_eq_of_subset
      (show U ⊆ range plateCoords from plateCoords_range.symm ▸ k)]
  exact h

lemma clip_hem {s : ι → ConormalField (ℝ × E)} (h : ProductEnds s) {i x y}
    (m : (x, y) ∈ MovieMap.support (s i)) :
    ∃ u ∈ Icc (-1 : ℝ) 1, (u, y) ∈ MovieMap.support (s i) := by
  obtain ⟨d, a, w, e⟩ := h
  rcases lt_or_ge x (-1) with l|l
  · exact ⟨_, left_mem_Icc.mpr (by norm_num), support_restrict ((w i x (by linarith)).mem.mp m)⟩
  rcases lt_or_ge 1 x with r|r
  · exact ⟨_, right_mem_Icc.mpr (by norm_num), support_restrict ((e i x (by linarith)).mem.mp m)⟩
  exact ⟨_, ⟨l, r⟩, m⟩

def CompactlyParametrized (s : ℝ → ConormalField E) :=
  ∃ U, IsCompact U ∧ ∀ t, ∃ t' ∈ U, s t = s t'

lemma compactlyParametrized_const (s : ConormalField E) : CompactlyParametrized (fun _ => s) :=
  ⟨_, isCompact_singleton, fun _ => ⟨0, rfl, rfl⟩⟩

lemma BoundedInDisk.of_folds {f : E → TransversePlane} (hf : Continuous f)
    {s : ℝ → ConormalField E} (h : RegularFamily s) (b : CompactlyParametrized s)
    (w : ∀ i, MapsTo f (MovieMap.support (s i)) openDisk)
    {C : Set E} (hc : IsCompact C)
    (folds : ∀ i, f '' MovieMap.support (s i) ⊆ f '' (MovieMap.support (s i) ∩ C)) :
    BoundedInDisk f s := by
  obtain ⟨U, u, p⟩ := b
  refine ⟨_, (((u.prod hc).inter_right h.closed).image (hf.comp continuous_snd)), ?_, ?_⟩
  · rintro _ ⟨⟨i, x⟩, ⟨-, m⟩, rfl⟩
    exact w i m
  · intro t
    obtain ⟨i, a, e⟩ := p t
    rw [e]
    intro x m
    obtain ⟨y, ⟨my, c⟩, eq⟩ := folds i ⟨x, m, rfl⟩
    exact ⟨(i, y), ⟨⟨a, c⟩, my⟩, eq⟩

lemma BoundedInDisk.of_tangleFamily {s : ℝ → ConormalField Space} (h : TangleFamily s)
    (b : CompactlyParametrized s)
    (w : ∀ i, MapsTo Prod.snd (MovieMap.support (s i)) openDisk) :
    BoundedInDisk Prod.snd s := by
  obtain ⟨_, k, p⟩ := h.uniformlyBounded
  refine BoundedInDisk.of_folds continuous_snd h.regularFamily b w
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod k) ?_
  rintro i _ ⟨⟨x, y⟩, m, rfl⟩
  obtain ⟨u, g, n⟩ := clip_hem h.productEnds m
  exact ⟨(u, y), ⟨n, g, p i n⟩, rfl⟩

lemma BoundedInDisk.of_squares {s : ℝ → ConormalField SpaceTime} (h : MovieFamily s)
    (b : CompactlyParametrized s)
    (w : ∀ i, MapsTo (fun z => z.2.2) (MovieMap.support (s i)) openDisk) :
    BoundedInDisk (fun z => z.2.2) s := by
  obtain ⟨_, k, p⟩ := h.uniformlyBounded
  have c := isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  refine BoundedInDisk.of_folds continuous_snd.snd h.regularFamily b w (c.prod (c.prod k)) ?_
  rintro i _ ⟨⟨t, x, y⟩, m, rfl⟩
  obtain ⟨u, g, n⟩ := clip_hem h.productEnds m
  obtain ⟨v, l, e⟩ := clip_hem h.side
    (show (x, u, y) ∈ MovieMap.support (transpose (s i)) from support_transpose.mpr n)
  have m' : (u, v, y) ∈ MovieMap.support (s i) := support_transpose.mp e
  exact ⟨_, ⟨m', g, l, p i m'⟩, rfl⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Cylinder PhasedTangle

def unframedBoundary (p q : OrderedConfig) : Cylinder.Boundary .bare Manifold.Collars.planeDisk :=
  Boundary.bare p.config q.config

abbrev boundaryTangles (p q : OrderedConfig) := DecoratedTangle (unframedBoundary p q).signature

def unframedEquiv {p q} : DiskTangle p q ≃ boundaryTangles p q where
  toFun := unphasedDecoratedTangle (unframedBoundary p q).signature
  invFun a := a.tangle
  left_inv _ := rfl
  right_inv _ := DecoratedTangle.unphased_ext rfl

lemma diskChart_extend (p : OrderedConfig) : diskChart.extend p.config.w = p.orderedDiagram.s := rfl

lemma diskChart_crop (p : OrderedConfig) : diskChart.crop p.orderedDiagram.s = p.config.w :=
  diskChart.crop_extend _

lemma spot_plot_iff (p : ℝ → OrderedConfig) :
    SpotPlot R Manifold.Collars.planeDisk.toOpenManifold univ (fun t => (p t).config) ↔
      MovieMap.RegularFamily (fun t => (p t).orderedDiagram.s) ∧ BoundedInDisk id
        (fun t => (p t).orderedDiagram.s) := by
  constructor
  · rintro ⟨h, U, u, k⟩
    refine ⟨diskChart.reg h (u.image plateCoords_open.continuous).isClosed (image_subset_range _ _)
      (fun t _ m => mem_image_of_mem _ (k t trivial m)), _, u.image plateCoords_open.continuous,
      image_subset_iff.mpr (fun x _ => plateCoords_inDisk x), fun t => ?_⟩
    dsimp only
    rw [← diskChart_extend, diskChart.extend_mark]
    rintro _ ⟨x, m, rfl⟩
    exact mem_image_of_mem _ (k t trivial m)
  rintro ⟨h, U, u, w, k⟩
  refine ⟨?_, _, isCompact_preimage_plateCoords u w, fun t _ => ?_⟩
  · simpa only [diskChart_crop] using diskChart.family h
  dsimp only
  rw [←diskChart_crop]
  exact fun _ m => k t ((diskChart.crop_mark _ _).mp m)

lemma span_range : range tangleChart.map = Prod.snd ⁻¹' openDisk := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact plateCoords_inDisk z.1
  rintro ⟨x, y⟩ h
  obtain ⟨u, rfl⟩ := plateCoords_range.symm.subset (show y ∈ openDisk from h)
  exact ⟨(u, x), rfl⟩

lemma span_crop_stationary {s : ConormalField Space} (p : OrderedConfig) (x : ℝ)
    (y : Manifold.Collars.DiskPoint) :
    tangleChart.crop s (y, x) = TangleCategory.pullFrame (infiniteCylinder Manifold.Collars.planeDisk) Prod.fst
      p.config.w (y, x) ↔
      s (x, plateCoords y) = p.orderedDiagram.s (plateCoords y) ∘L ContinuousLinearMap.snd ℝ ℝ
        TransversePlane := by
  have k (v : (infiniteCylinder Manifold.Collars.planeDisk).atlas.E) :
      TangleCategory.planeEquiv ((TangleCategory.pullFrame (infiniteCylinder Manifold.Collars.planeDisk) Prod.fst p.config.w (y, x)) v) =
        p.orderedDiagram.s (plateCoords y) (tangleChart.tangentEquiv v).2 := by
    change TangleCategory.planeEquiv (p.config.w y
      (derivAt (infiniteCylinder Manifold.Collars.planeDisk) Manifold.Collars.planeDisk.toOpenManifold Prod.fst (y, x) v)) = _
    rw [d_fst]
    exact (orderedDiagram_frame p y v.1).symm
  constructor
  · intro h
    apply DFunLike.ext
    intro w
    obtain ⟨v, rfl⟩ := tangleChart.tangentEquiv.surjective w
    exact (tangleChart.crop_planeEquiv s (y, x) v).symm.trans
      ((congrArg TangleCategory.planeEquiv (DFunLike.congr_fun h v)).trans (k v))
  intro h
  apply DFunLike.ext
  intro v
  apply TangleCategory.planeEquiv.injective
  rw [tangleChart.crop_planeEquiv, k]
  exact DFunLike.congr_fun h _

lemma span_extend_stationary {w : TangleCategory.Frame
      (infiniteCylinder Manifold.Collars.planeDisk)} {p : OrderedConfig} {x : ℝ}
    (h : ∀ y, w (y, x) = TangleCategory.pullFrame (infiniteCylinder Manifold.Collars.planeDisk) Prod.fst p.config.w
        (y, x)) :
    IsProductAt (tangleChart.extend w) x p.orderedDiagram.s := by
  intro z
  by_cases m : z ∈ openDisk
  · obtain ⟨y, rfl⟩ := plateCoords_range.symm.subset m
    apply (span_crop_stationary p x y).mp
    rw [tangleChart.crop_extend]
    exact h y
  rw [tangleChart.extend_off w (span_range.symm ▸ (show (x, z) ∉ Prod.snd ⁻¹' openDisk from m)),
    show p.orderedDiagram.s z = 0 from not_not.mp (fun e => m (p.orderedDiagram.inDisk e))]
  rfl

abbrev BoxTangle (p q : OrderedConfig) := ExtendedDecoration (unframedBoundary p q)

abbrev extendTangle {p q : OrderedConfig} (a : BoxTangle p q) : ConormalField Space :=
  tangleChart.extend a.field.frame

lemma extendTangle_inDisk {p q : OrderedConfig} (a : BoxTangle p q) :
    MapsTo Prod.snd (MovieMap.support (extendTangle a)) openDisk := by
  rw [extendTangle, tangleChart.extend_mark]
  rintro _ ⟨z, -, rfl⟩
  exact plateCoords_inDisk z.1

lemma extendTangle_west {p q : OrderedConfig} (a : BoxTangle p q) :
    restrict (extendTangle a) (-1) = p.orderedDiagram.s :=
  (span_extend_stationary (fun y => congrArg Fiber.frame (a.west (y, -1) le_rfl))).eq

lemma extendTangle_east {p q : OrderedConfig} (a : BoxTangle p q) :
    restrict (extendTangle a) 1 = q.orderedDiagram.s :=
  (span_extend_stationary (fun y => congrArg Fiber.frame (a.east (y, 1) le_rfl))).eq

lemma extendTangle_wide {p q : ℝ → OrderedConfig} {a : ∀ i, BoxTangle (p i) (q i)}
    (h : ExtendedDecorationFamily R univ a) :
    TangleFamily (fun i => extendTangle (a i)) ∧ BoundedInDisk Prod.snd
      (fun i => extendTangle (a i)) := by
  obtain ⟨U, u, k⟩ := mem_cocompact.mp h.small
  have inc (i) :
      MapsTo tangleChart.map (TangleCategory.support (a i).field.frame) (Prod.snd ⁻¹' (plateCoords '' U)) := by
    rintro ⟨y, x⟩ m
    refine ⟨y, ?_, rfl⟩
    exact by_contra fun ny => m (congrArg Fiber.frame (k ny i trivial x))
  have ps (i) : MapsTo Prod.snd (MovieMap.support (extendTangle (a i))) (plateCoords '' U) := by
    rw [extendTangle, tangleChart.extend_mark]
    rintro _ ⟨_, m, rfl⟩
    exact inc _ m
  have c := u.image plateCoords_open.continuous
  have w : plateCoords '' U ⊆ openDisk := image_subset_iff.mpr fun _ _ => plateCoords_inDisk _
  refine ⟨⟨⟨tangleChart.reg (fun z m => (h.phaseCondition z m).regularFrame)
      (c.isClosed.preimage continuous_snd)
      (span_range.symm.subset.trans' (preimage_mono w)) inc, _, c, ps⟩, ?_⟩, _, c, w, ps⟩
  obtain ⟨d, _, e, v⟩ := h.constantEnds
  refine ⟨d, e, fun i x t => ?_, fun i x t => ?_⟩
  · rw [extendTangle_west]
    exact span_extend_stationary fun _ => congrArg Fiber.frame ((v i trivial).west _ t.le)
  rw [extendTangle_east]
  exact span_extend_stationary fun _ => congrArg Fiber.frame ((v i trivial).east _ t.le)

abbrev TangleWithEnds (p q : OrderedConfig) := BasedTangle p.orderedDiagram q.orderedDiagram

structure BoundedIsotopy {p q : ℝ → OrderedConfig} (a : ∀ t, TangleWithEnds (p t) (q t)) :
    Prop extends
    TangleFamily (fun t => (a t).field) where
  inDisk : BoundedInDisk Prod.snd (fun t => (a t).field)

lemma BoundedIsotopy.ofplot {p q : ℝ → OrderedConfig} {a : ∀ t, TangleWithEnds (p t) (q t)}
    (h : TangleFamily (fun t => (a t).field)) (b : CompactlyParametrized (fun t => (a t).field)) :
    BoundedIsotopy a := ⟨h, .of_tangleFamily h b (fun t => (a t).inDisk)⟩

lemma BoundedIsotopy.const {p q : OrderedConfig} (a : TangleWithEnds p q) :
    BoundedIsotopy (fun _ => a) := .ofplot a.tangleFamily (compactlyParametrized_const _)

variable {p q : OrderedConfig}

def toBasedTangle (a : BoxTangle p q) : TangleWithEnds p q where
  field := extendTangle a
  tangleFamily := (extendTangle_wide (p := fun _ => p) (q := fun _ => q) (.const a)).1
  west := (extendTangle_west a).symm ▸ p.orderedDiagram.ends.edge
  east := (extendTangle_east a).symm ▸ q.orderedDiagram.ends.edge
  lhs := extendTangle_west a
  rhs := extendTangle_east a
  inDisk := extendTangle_inDisk a

private abbrev restrictField (a : TangleWithEnds p q) := makeField (tangleChart.crop a.field) 1

section
variable {u v : ℝ → OrderedConfig} {a : ∀ t, TangleWithEnds (u t) (v t)}

private lemma ofBasedTangleSmall (h : BoundedIsotopy a) :
    ∀ᶠ y in cocompact Manifold.Collars.planeDisk.X, ∀ t x, restrictField (a t) (y, x) = 0 := by
  obtain ⟨_, k, w, i⟩ := h.inDisk
  filter_upwards [(isCompact_preimage_plateCoords k w).compl_mem_cocompact] with y hy t x

  exact Fiber.ext
    (not_not.mp (fun m => hy (i t ((tangleChart.crop_mark _ (y, x)).mp m)))) rfl

private lemma ofBasedTangleStops (h : BoundedIsotopy a) :
    ∃ d, 0 < d ∧ d < 1 ∧ ∀ t, ConstantEnds (unframedBoundary (u t) (v t))
      (restrictField (a t)) d := by
  obtain ⟨b, g, k, l⟩ := h.productEnds
  obtain ⟨d, z, i⟩ := exists_between (max_lt g zero_lt_one)
  have j := (max_lt_iff.mp z).1
  refine ⟨d, (max_lt_iff.mp z).2, i, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨y, x⟩ hx
    have e := k t x (hx.trans_lt (neg_lt_neg j))
    rw [show restrict (a t).field (-1) = _ from (a t).lhs] at e
    refine Fiber.ext ((span_crop_stationary (u t) x y).mpr (e _)) ?_
    change (1 : Circle) = 1 / 1; simp
  · rintro ⟨y, x⟩ hx
    have e := l t x (j.trans_le hx)
    rw [show restrict (a t).field 1 = _ from (a t).rhs] at e
    refine Fiber.ext ((span_crop_stationary (v t) x y).mpr (e _)) ?_
    change (1 : Circle) = 1 / 1; simp

private lemma BoundedIsotopy.foot (h : BoundedIsotopy a) (b : Bool) (k : ℝ → OrderedConfig)
    (e : ∀ t, restrict (a t).field (endpt b) = (k t).orderedDiagram.s) :
    BoundaryFamilyOn R univ (fun t => unphasedBoundary (k t).config) := by
  apply BoundaryFamilyOn.of_unphased
  apply (spot_plot_iff k).mpr
  rw [← funext e]

  obtain ⟨_, z, w, i⟩ := h.inDisk
  exact ⟨(h.toTangleFamily.edge b).regularFamily, _, z, w, fun t _ m => i t (support_restrict m)⟩

end

def ofBasedTangle (a : TangleWithEnds p q) : BoxTangle p q where
  field := restrictField a
  phaseCondition z := ⟨tangleChart.regular a.tangleFamily.regularFamily z, fun _ => rfl, by simp⟩
  small := (ofBasedTangleSmall (.const a)).mono fun _ k => k 0
  constantEnds := by
    obtain ⟨d, z, j, k⟩ := ofBasedTangleStops (.const a)
    exact ⟨d, z, j, k 0⟩

lemma ofBasedTangle_wide {u v : ℝ → OrderedConfig} {a : ∀ t, TangleWithEnds (u t) (v t)}
    (h : BoundedIsotopy a) :
    ExtendedDecorationFamily R univ (fun t => ofBasedTangle (a t)) where
  boundary := ⟨h.foot false _ (fun t => (a t).lhs), h.foot true _ (fun t => (a t).rhs)⟩
  phaseCondition z hz := ⟨tangleChart.family h.regularFamily z hz, fun _ => rfl, by simp⟩
  small := (ofBasedTangleSmall h).mono fun _ k t _ => k t
  constantEnds := by
    obtain ⟨d, z, j, k⟩ := ofBasedTangleStops h
    exact ⟨d, z, j, fun t _ => k t⟩

lemma ofBasedTangle_toBasedTangle (a : BoxTangle p q) : ofBasedTangle (toBasedTangle a) = a :=
  ExtendedDecoration.ext (Field.ext (tangleChart.crop_extend _)
      (funext fun z => ((a.phaseCondition z).unphased rfl).symm))

lemma toBasedTangle_ofBasedTangle (a : TangleWithEnds p q) : toBasedTangle (ofBasedTangle a) = a :=
  BasedTangle.ext (tangleChart.extend_crop
    (span_range.symm ▸ (show MovieMap.support a.field ⊆ Prod.snd ⁻¹' openDisk from a.inDisk)))

open Skein.TangleCategory (cylinder) in
lemma act_boxTangle (a : BoxTangle p q) :
    boxChart.crop (toBasedTangle a).field = a.act.tangle.w := by
  funext z
  rw [CoordinateChart.crop_eq]
  change _ = a.field.frame (bandIncl z) ∘L derivAt (cylinder Manifold.Collars.planeDisk) _ bandIncl
    z
  have hd :
      derivAt (cylinder Manifold.Collars.planeDisk) (infiniteCylinder Manifold.Collars.planeDisk)
        bandIncl z =
      ContinuousLinearMap.id ℝ (cylinder Manifold.Collars.planeDisk).atlas.E := by
    have k (x) : SmoothAt openBand straightR band.map x := band.smooth x
    have j (x) : derivAt openBand straightR band.map x = _ := band.jet x
    exact (smoothAt_fst.d_pair ((k _).comp smoothAt_snd)).trans (by
      rw [(k _).d_comp smoothAt_snd, j, d_fst, d_snd]
      rfl)
  rw [hd]
  exact (tangleChart.crop_eq _ (bandIncl z)).symm.trans
    (congrFun (tangleChart.crop_extend a.field.frame) (bandIncl z))

def basedEquiv : boundaryTangles p q ≃ TangleWithEnds p q :=
  (ExtendedDecoration.equiv _).symm.trans ⟨toBasedTangle, ofBasedTangle,
      ofBasedTangle_toBasedTangle, toBasedTangle_ofBasedTangle⟩

def tangleEquiv : DiskTangle p q ≃ BasedTangle p.orderedDiagram q.orderedDiagram :=
  unframedEquiv.trans basedEquiv

lemma boundedIsotopy_iff {u v : ℝ → OrderedConfig} (a : ∀ t, DiskTangle (u t) (v t)) :
    BoundedIsotopy (fun t => tangleEquiv (a t)) ↔ DecoratedTangleFamilyOn R univ
      (fun t => unframedEquiv (a t)) := by

  constructor
  · intro h
    have k := (ofBasedTangle_wide h).act
    change DecoratedTangleFamilyOn R univ (fun t => (ofBasedTangle
          (toBasedTangle (unframedEquiv (a t)).flat)).act) at k
    simpa only [ofBasedTangle_toBasedTangle, DecoratedTangle.flat_decoratedTangle] using k
  · intro h
    have k := extendTangle_wide h.flat
    exact ⟨k.1, k.2⟩

lemma strand_crop (a : DiskTangle p q) : boxChart.crop (tangleEquiv a).field = a.w := by
  have k := act_boxTangle (unframedEquiv a).flat
  rw [DecoratedTangle.flat_decoratedTangle] at k
  exact k

lemma strand_frame (a : DiskTangle p q) (y : Manifold.Collars.DiskPoint) (x : Band) (vy vx) :
    (tangleEquiv a).field (x.val, plateCoords y) (vx, TangleCategory.planeEquiv vy) =
      TangleCategory.planeEquiv (a.w (y, x) (vy, vx)) := by
  rw [← strand_crop a]
  exact (boxChart.crop_planeEquiv _ (y, x) (vy, vx)).symm

lemma tangleEquiv_ext (a : DiskTangle p q) (b : BasedTangle p.orderedDiagram q.orderedDiagram)
    (h : boxChart.crop b.field = a.w) : tangleEquiv a = b := by
  obtain ⟨b, rfl⟩ := tangleEquiv.surjective b
  rw [strand_crop] at h
  exact congrArg tangleEquiv (tangle_ext h.symm)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

open Projection Lee.Diagram
open Function Set Filter _root_.Topology
open MovieMap Projection.Braid

variable {ι : Type} {p : ι → ℝ → TransversePlane} {cs : List Crossing} {x : ℝ}

section Cord

variable {A B : OrientedBoundary} {X : Tangle A B}
  (r : Braid.Diagram p cs) (s : HasStrands p X.leaf.curve)

include r s

private lemma horizontal (i : ι) (hx : x ∈ strandInterval) :
    X.field (x, p i x) (1, deriv (p i) x) = 0 := by
  have hm (t) (h : t ∈ strandInterval) : (t, p i t) ∈ MovieMap.support X.field := by
    change p i t ∈ X.leaf.curve.fiber t
    rw [s _ h]
    exact ⟨i, rfl⟩
  obtain ⟨f, hf, loc, e⟩ := X.regularFamily.normal (hm _ hx)
  have dz := (hasDerivAt_id x).prodMk (r.differentiable i x hx).hasDerivAt
  have d := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x dz
  rw [← e]
  refine d.unique ((hasDerivAt_const _ (0 : TransversePlane)).congr_of_eventuallyEq ?_)
  filter_upwards [dz.continuousAt.eventually loc, isOpen_Ioo.mem_nhds hx] with t h ht
  exact h.mp (hm t ht)

lemma crossingList_braid (x) : TransverseSlice X.field x := by
  by_cases hx : x ∈ strandInterval
  · intro y h q
    obtain ⟨i, rfl⟩ := (s x hx).subset h
    obtain ⟨⟨a, b⟩, rfl⟩ := X.regularFamily.rank h q
    refine ⟨b - a • deriv (p i) x, ?_⟩
    change X.field (x, p i x) (0, b - a • deriv (p i) x) = X.field (x, p i x) _
    rw [show ((0, b - a • deriv (p i) x) : Space) = (a, b) - a • ((1 : ℝ),
          deriv (p i) x) from Prod.ext (by simp) rfl,
      map_sub, map_smul, horizontal r s i hx, smul_zero, sub_zero]
  obtain ⟨d, hd, w, e⟩ := X.tangleFamily.productEnds
  rcases not_and_or.mp hx with h | h
  · exact (w 0 _ ((not_lt.mp h).trans_lt (neg_lt_neg hd))).transverseSlice X.regularFamily
  · exact (e 0 _ (hd.trans_le (not_lt.mp h))).transverseSlice X.regularFamily

private lemma everywhere (x) : X.leaf.transverse x := by
  intro y h
  have det : LinearMap.det (restrict X.field x y).toLinearMap ≠ 0 :=
    mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
      (not_ne_iff.mpr (LinearMap.ker_eq_bot.mpr
        (LinearMap.injective_iff_surjective.mpr (crossingList_braid r s x y h))))
  rw [det_plane] at det
  exact det

private lemma sloped (i : ι) (hx : x ∈ strandInterval) :
    X.leaf.slope (x, p i x) = slopeY p x i := by
  have t := ker_vector_parallel (horizontal r s i hx) (.fst ℝ ℝ TransversePlane)
  change _ = (1 : ℝ) • _ at t
  rw [one_smul] at t
  have hm : p i x ∈ X.leaf.fiber x := by
    change _ ∈ X.leaf.curve.fiber _
    rw [s _ hx]
    exact ⟨i, rfl⟩
  apply (div_eq_iff (everywhere r s x _ hm)).mpr
  rw [mul_comm]
  have d : slopeY p x i = (deriv (p i) x).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (r.differentiable i x hx).hasDerivAt).deriv
  rw [d]
  exact congrArg (fun z : Space => z.2.1) t.symm

private lemma sharpAtCrossing (hx : x ∈ strandInterval) : X.leaf.GenericAt x := by
  refine ⟨fun v h nv => (everywhere r s x v h nv).elim, ?_⟩
  intro v w hv hw ne eq
  obtain ⟨i, rfl⟩ := (s _ hx).subset hv
  obtain ⟨j, rfl⟩ := (s _ hx).subset hw
  have t : Tie p x i j := ⟨mt (congrArg (strandAt p x)) ne, eq⟩
  obtain ⟨c, hc, rfl⟩ := r.complete x hx t
  obtain ⟨a, b, E⟩ := (r.crossings _ hc).2
  constructor
  · rw [sloped r s _ hx, sloped r s _ hx]
    rcases E.unique t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact E.slope_lt.ne'
    · exact E.slope_lt.ne
  · intro u hu n m z hz d e
    obtain ⟨k, rfl⟩ := (s _ hx).subset hu
    obtain ⟨l, rfl⟩ := (s _ hx).subset hz
    have t' : Tie p c.x l k := ⟨mt (congrArg (strandAt p c.x)) d, e⟩
    rcases E.unique t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases E.unique t' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [m rfl, n rfl, n rfl, m rfl]

lemma crossingList_sharp : X.Sharp := by
  apply X.sharp_of_range
  rintro x ⟨hx, hy⟩
  by_cases h : x ∈ strandInterval
  · exact sharpAtCrossing r s h
  · apply FramedCurve.generic_of_regular _ _ (everywhere r s x)
    apply fun g => (regularFiber_params g).2
    rcases not_and_or.mp h with h|h
    · rw [le_antisymm (not_lt.mp h) hx]
      exact ⟨_, X.sortedWest⟩
    · rw [le_antisymm hy (not_lt.mp h)]
      exact ⟨_, X.sortedEast⟩

lemma crossingList_cord :
    ∃ w : Word A B, ReadsWord X w ∧ Realizes w (cs.map Crossing.code) := by
  obtain ⟨w, h⟩ := (crossingList_sharp r s).readsWord
  exact ⟨_, h, r.realizes s h.reads⟩

end Cord

open Manifold.Gluing Manifold.Cutting
open SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein
variable {b d : OrderedConfig}

lemma fiber_in_disk (a : DiskTangle b d) (x : Band) :
    (tangleEquiv a).leaf.curve.fiber x.val = plateCoords '' {y | (y,x) ∈ TangleCategory.support a.w} := by
  rw [← strand_crop]
  ext q
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := plateCoords_range.symm.subset ((tangleEquiv a).inDisk h)
    exact ⟨y, (boxChart.crop_mark _ (y, x)).mpr h, rfl⟩
  · rintro ⟨y, h, rfl⟩
    exact (boxChart.crop_mark _ (y, x)).mp h

def WayTracks (a : DiskTangle b d) (p : ι → ℝ → TransversePlane) : Prop :=
    ∀ x : Band, plateCoords '' {y | (y,x) ∈ TangleCategory.support a.w} = range (strandAt p x.val)

variable {a : DiskTangle b d}

lemma WayTracks.tracks (t : WayTracks a p) :
    HasStrands p (tangleEquiv a).leaf.curve :=
  fun x h => (fiber_in_disk a ⟨x, h⟩).trans (t ⟨x, h⟩)

lemma crossingList_way (r : Braid.Diagram p cs) (t : WayTracks a p) :
    ∃ w, ReadsWord (tangleEquiv a).toTangle w ∧ Realizes w (cs.map Crossing.code) :=
  crossingList_cord r t.tracks

lemma crossingList_way_braid (r : Braid.Diagram p cs) (t : WayTracks a p) :
    ∀ x, TransverseSlice (tangleEquiv a).field x :=
  crossingList_braid r t.tracks

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
