import OAI.Geometry.ExoticSphere.PageFibration.IsotopicBands
import OAI.Geometry.Manifold.Collars.PageSuspension

/-!
A compression of the complement of the middle cut yields compatible embeddings for gluing cylinders.
-/

/-! ## Cutting the arch and V in the gap -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open TopologicalSpace Skein.FramedFamily

namespace PageSuspension.Gap

/-! ## Easing nonzero times -/

private def set : Opens ℝ :=
  ⟨{t | |t| ∈ Ioo (0:ℝ) 1}, isOpen_Ioo.preimage continuous_abs⟩

abbrev BiAxis := R.restrict set

abbrev read (x : BiAxis.X) : ℝ := x.val

lemma abs_read_mem (x : BiAxis.X) : |read x| ∈ Ioo (0:ℝ) 1 := x.prop

lemma read_localDiffeo : BiAxis.atlas.LocalDiffeo R.atlas read :=
  SmoothStructure.localDiffeoAt_inclusion _

lemma read_continuous : Continuous read :=
  continuous_subtype_val

private lemma reach : ∃ p : IncreasingDiffeo, p 0 = 1/3 ∧ ∀ t, 1/2 ≤ t → p t = t := by
  obtain ⟨p, u, v⟩ := (IncreasingDiffeo.translate (1/3)).splice' IncreasingDiffeo.refl
    (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ)+1/3 < 1/2 by norm_num)
  exact ⟨p, (u 0 le_rfl).trans (zero_add _), v⟩

private def pace := reach.choose

private lemma pace_zero : pace 0 = 1/3 := reach.choose_spec.1

private lemma height (t x) : ProfileIsotopy.atTime pace t |read x| ∈ Ioo (0:ℝ) 1 :=
  ProfileIsotopy.interval pace (by rw [pace_zero]; norm_num)
    (reach.choose_spec.2 _ (by norm_num)).le t (abs_read_mem x)

private def run (t : ℝ) (x : BiAxis.X) : BiAxis.X :=
  let z := ProfileIsotopy.atTime pace t |read x|
  ⟨if 0 < read x then z else -z, by
    have h : z ∈ Ioo (0 : ℝ) 1 :=
      height t x
    change |(if 0 < read x then z else -z)| ∈ Ioo (0:ℝ) 1
    split
    · rwa [abs_of_pos h.1]
    · rwa [abs_neg, abs_of_pos h.1]⟩

private lemma val (t x) :
    read (run t x) =
      if 0 < read x then ProfileIsotopy.atTime pace t |read x|
      else -ProfileIsotopy.atTime pace t |read x| := rfl

private lemma positive (t x) : 0 < read (run t x) ↔ 0 < read x := by
  rw [val]
  split
  · exact iff_of_true (height t x).1 ‹_›
  exact iff_of_false (not_lt.mpr (neg_nonpos.mpr (height t x).1.le)) ‹_›

private lemma abs_val (t x) :
    |read (run t x)| = ProfileIsotopy.atTime pace t |read x| := by
  rw [val]
  split
  · exact abs_of_pos (height t x).1
  rw [abs_neg, abs_of_pos (height t x).1]

private lemma fixed {x t}
    (h : ProfileIsotopy.atTime pace t |read x| = |read x|) : run t x = x := by
  apply Subtype.ext
  change read _ = read x
  rw [val, h]
  split
  · exact abs_of_pos ‹_›
  · rw [abs_of_nonpos (le_of_not_gt ‹_›), neg_neg]

private lemma regular (z) : LocalDiffeoAt (R.prod BiAxis) (R.prod BiAxis)
    («over» (uncurry run)) z := by
  have loc : ∀ a, LocalDiffeoAt (R.prod BiAxis) (R.prod R) (Prod.map id read) a :=
    fun _ => localDiffeoAt_id.prod (read_localDiffeo _)
  refine SmoothStructure.cancel_left ?_ (injective_id.prodMap
      (show Injective read from Subtype.val_injective)) ?_
    (C := (R.prod R).atlas)
  · exact loc _
  have k := (read_continuous.comp continuous_snd).continuousAt (x := z)
  rcases lt_or_gt_of_ne (abs_pos.mp (abs_read_mem z.2).1) with l | l
  · have minus : ∀ a, LocalDiffeoAt (R.prod R) (R.prod R)
        (Prod.map id (fun x : ℝ => -x)) a :=
      fun _ => localDiffeoAt_id.prod ((Orientation.negative_real contDiff_neg (by simp)).regular _)
    apply ((minus _).comp (((ProfileIsotopy.isotopy pace).regular _).comp
      ((minus _).comp (loc z)))).congr

    filter_upwards [k (gt_mem_nhds l)] with w hw
    change read w.2 < 0 at hw
    refine Prod.ext rfl ?_
    change -ProfileIsotopy.atTime pace w.1 (-read w.2) = read (run w.1 w.2)
    rw [val, ite_eq_right hw.not_gt, abs_of_neg hw]
  · apply (((ProfileIsotopy.isotopy pace).regular _).comp (loc z)).congr
    filter_upwards [k (lt_mem_nhds l)] with w hw
    change 0 < read w.2 at hw
    refine Prod.ext rfl ?_
    change ProfileIsotopy.atTime pace w.1 (read w.2) = read (run w.1 w.2)
    rw [val, ite_eq_left hw, abs_of_pos hw]

def stretch : Isotopy BiAxis where
  f := run
  start := funext fun _ => fixed (ProfileIsotopy.start ..)
  inj := by
    intro t x y e
    have a : 0 < read x ↔ 0 < read y := by rw [← positive t, e, positive]
    have b : |read x| = |read y| :=
      (ProfileIsotopy.atTime pace t).inj (by rw [← abs_val, ← abs_val, e])
    apply Subtype.ext
    by_cases h : 0 < read x
    · rwa [abs_of_pos h, abs_of_pos (a.mp h)] at b
    · rwa [abs_of_nonpos (le_of_not_gt h),
        abs_of_nonpos (le_of_not_gt (a.not.mp h)), neg_inj] at b
  regular := regular

lemma stretch_fixed (t) {x} (h : 1/2 ≤ |read x|) : stretch.f t x = x :=
  fixed (ProfileIsotopy.fixed pace _ (reach.choose_spec.2 _ h))

lemma stretch_preserve (t) {x} (h : 1/3 < |read x|) :
    1/3 < |read (stretch.f t x)| := by
  rw [stretch, abs_val]
  exact ProfileIsotopy.convex pace (convex_Ioi (1/3)) t h
    (pace_zero ▸ pace.strict (abs_read_mem x).1)

lemma stretch_end (x) : 1/3 < |read (stretch.f 1 x)| := by
  rw [stretch, abs_val, ProfileIsotopy.finish]
  exact pace_zero ▸ pace.strict (abs_read_mem x).1

end PageSuspension.Gap

open ThreeEnds ExoticSphere.Pages.PlanarCurves Crossing PageSuspension.Gap

variable {n : ℕ} (T : ThreeEnds n)

namespace ThreeEnds

private def shallowRegion : Opens (page n).X :=
  ⟨{p | T.minDepth p < 2}, isOpen_lt T.minDepth_continuous continuous_const⟩

abbrev shallowPage := openPart (page n) T.shallowRegion

private def third (t : Band) : Band :=
  ⟨t.val / 3, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

private def middleEmbedding : OrientedEmbedding (slab T.shallowPage) T.openEnds where
  f p := ⟨(p.1.val, third p.2), .inr p.1.prop⟩
  inj := by
    intro p q e
    have k := Prod.mk.inj (congrArg Subtype.val e)
    have d : p.2.val/3 = q.2.val/3 := congrArg Subtype.val k.2
    exact Prod.ext (Subtype.ext k.1) (Subtype.ext (by linarith))
  preservesOrientation := T.into.preservesOrientation.of_comp_left T.into.inj <| by
    change Orientation.PreservesOrientation (slab T.shallowPage).orientation
      (slab (page n)).orientation
      (Prod.map Subtype.val third)
    rw [slab_dir, slab_dir]
    exact (openInclusion _ T.shallowRegion).preservesOrientation.prod
      (Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Orientation.positive_band_val.comp (Orientation.positive_real (f := fun t => t/3)
        (by fun_prop) (by intro; norm_num))))

abbrev time (p : T.openEnds.X) : ℝ := p.val.2.val

lemma time_continuous : Continuous T.time :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

private lemma middleEmbedding_strip (d : Half) :
    T.middleEmbedding.f '' {p | |p.2.val| ≤ d.val} =
      {y | |T.time y| ≤ d.val/3} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h := abs_le.mp (show |p.2.val| ≤ d.val from hp)
    change |p.2.val/3| ≤ _
    rw [abs_le]; constructor <;> linarith
  intro (h : |T.time y| ≤ d.val/3)
  have t := abs_le.mp h
  have h' : |T.time y| ≤ 1/3 := by linarith [d.prop.2]
  have k := (T.region y).resolve_left (not_lt.mpr h')
  refine ⟨(⟨y.val.1, k⟩, ⟨3*T.time y, by constructor <;> linarith [d.prop.2]⟩),
    show |3*T.time y| ≤ _ by rw [abs_le]; constructor <;> linarith,
    Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
  change 3*T.time y/3 = T.time y
  ring

def middleBicollar : OrientedBicollar T.shallowPage T.openEnds where
  band := T.middleEmbedding
  proper d := by
    rw [T.middleEmbedding_strip]
    exact isClosed_le T.time_continuous.abs continuous_const

lemma midsection_iff (y) : y ∈ range T.middleBicollar.midsection ↔ T.time y = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact zero_div _
  intro h
  have h' : |T.time y| ≤ 1/3 := by rw [h]; norm_num
  have k := (T.region y).resolve_left (not_lt.mpr h')
  exact ⟨⟨y.val.1, k⟩,
    Subtype.ext (Prod.ext rfl (Subtype.ext ((zero_div _).trans h.symm)))⟩

abbrev cutComplement := T.middleBicollar.complement

abbrev nonzeroTime (x : T.cutComplement.X) : BiAxis.X :=
  ⟨T.time x.val, abs_pos.mpr ((T.midsection_iff _).not.mp x.prop),
    abs_lt.mpr x.val.val.2.prop⟩

private abbrev whole (n) := (page n).toOpenManifold.prod BiAxis

private def timeCoordinates (x : T.cutComplement.X) : (whole n).X :=
  (x.val.val.1, T.nonzeroTime x)

private lemma timeCoordinates_localDiffeo :
    T.cutComplement.atlas.LocalDiffeo (whole n).atlas T.timeCoordinates := by
  intro x
  have k := (T.middleBicollar.join.comp T.into).preservesOrientation.regular x
  have lift : ∀ a, LocalDiffeoAt (whole n) ((page n).toOpenManifold.prod R)
      (Prod.map id PageSuspension.Gap.read) a :=
    fun _ => localDiffeoAt_id.prod (read_localDiffeo _)
  refine SmoothStructure.cancel_left (lift _) (injective_id.prodMap Subtype.val_injective) ?_
  have cast : ∀ a, LocalDiffeoAt (pageCylinder n).toOpenManifold ((page n).toOpenManifold.prod R)
      (Prod.map id Subtype.val) a :=
    fun _ => localDiffeoAt_id.prod (Orientation.positive_band_val.regular _)
  exact LocalDiffeoAt.comp (f := (T.middleBicollar.join.comp T.into).f) (cast _) k

private lemma timeCoordinates_injective : Injective T.timeCoordinates := by
  intro x y e
  have k := Prod.mk.inj e
  exact Subtype.ext (Subtype.ext (Prod.ext k.1 (Subtype.ext
    (congrArg PageSuspension.Gap.read k.2))))

private lemma timeCoordinates_range (p : (whole n).X) :
    p ∈ range T.timeCoordinates ↔ 1/3 < |PageSuspension.Gap.read p.2| ∨ T.minDepth p.1 < 2 := by
  constructor
  · rintro ⟨x, rfl⟩; exact T.region x.val
  intro h
  let y : T.openEnds.X := ⟨(p.1, ⟨_, abs_lt.mp (abs_read_mem p.2).2⟩), h⟩
  exact ⟨⟨y, (T.midsection_iff y).not.mpr (abs_pos.mp (abs_read_mem p.2).1)⟩, rfl⟩

def compressionIsotopy : Isotopy T.cutComplement.toOpenManifold :=
  ((Isotopy.constant _).prod stretch).pull T.timeCoordinates_localDiffeo T.timeCoordinates_injective
    (fun t x => (T.timeCoordinates_range _).mpr
      (((T.timeCoordinates_range (T.timeCoordinates x)).mp (mem_range_self x)).imp (stretch_preserve t) id))

private lemma compressionIsotopy_timeCoordinates (t x) :
    T.timeCoordinates (T.compressionIsotopy.f t x) = ((T.timeCoordinates x).1,
        stretch.f t (T.timeCoordinates x).2) :=
  Isotopy.via_pull ..

lemma compressionIsotopy_fixed (t x) (h : 1/2 ≤ |T.time x.val|) : T.compressionIsotopy.f t x = x := by
  apply T.timeCoordinates_injective
  rw [T.compressionIsotopy_timeCoordinates, stretch_fixed]
  · rfl
  · exact h

lemma compressionIsotopy_preserve (t x) (h : 1/3 < |T.time x.val|) :
    1/3 < |T.time (T.compressionIsotopy.f t x).val| := by
  change 1/3 < |PageSuspension.Gap.read (T.timeCoordinates (T.compressionIsotopy.f t x)).2|
  rw [T.compressionIsotopy_timeCoordinates]; exact stretch_preserve t h

lemma compressionIsotopy_end (x) : 1/3 < |T.time (T.compressionIsotopy.f 1 x).val| := by
  change 1/3 < |PageSuspension.Gap.read (T.timeCoordinates (T.compressionIsotopy.f 1 x)).2|
  rw [T.compressionIsotopy_timeCoordinates]; exact stretch_end _

def complementEmbedding : OrientedEmbedding (pair (page n)) T.cutComplement :=
  T.middleBicollar.introPart T.cross (fun y hy => (T.midsection_iff y).not.mpr <|
    abs_pos.mp ((by norm_num : (0:ℝ) < 1/3).trans ((T.cross_iff y).mp hy)))

lemma complementEmbedding_eq : T.complementEmbedding.comp T.middleBicollar.join = T.cross :=
  OrientedEmbedding.ext_fun (funext (T.middleBicollar.introPart_val _ _))

lemma complementEmbedding_iff (x) : x ∈ range T.complementEmbedding.f ↔ 1/3 < |T.time x.val| := by
  rw [← T.middleBicollar.join.inj.mem_set_image, ← range_comp]
  change x.val ∈ range (T.complementEmbedding.comp T.middleBicollar.join).f ↔ _
  rw [T.complementEmbedding_eq, T.cross_iff]

lemma complementEmbedding_compresses : T.complementEmbedding.Compresses :=
  T.compressionIsotopy.compress _
    (fun t _ h => (T.complementEmbedding_iff _).mpr (T.compressionIsotopy_preserve t _
          ((T.complementEmbedding_iff _).mp h)))
    (fun _ => (T.complementEmbedding_iff _).mpr (T.compressionIsotopy_end _))

end ThreeEnds

namespace PageSuspension

variable {T} {M : OrientedManifold 3} (c : PageSuspension T M)

lemma closed_rv {d : ℝ} (hd : d < 1) :
    IsClosed (c.rv.f '' {p | |T.time p| ≤ d}) := by
  convert (c.proper 0 hd).preimage c.vm.embedding.continuous using 1
  ext y
  constructor
  · rintro ⟨p, h, rfl⟩
    exact ⟨p.val, h, (c.rv_val p).symm⟩
  · rintro ⟨p, h, e⟩
    obtain ⟨x, rfl⟩ := (c.openEnds_iff p).mp ⟨y, e.symm⟩
    exact ⟨x, h, Subtype.ext ((c.rv_val x).trans e)⟩

def middleBicollar : OrientedBicollar T.shallowPage c.V where
  band := T.middleBicollar.band.comp c.rv
  proper d := by
    change IsClosed ((c.rv.f ∘ T.middleEmbedding.f) '' _)
    rw [image_comp, T.middleEmbedding_strip]
    exact c.closed_rv (by linarith [d.prop.2])

lemma midsection_rv (p) :
    c.rv.f p ∈ range c.middleBicollar.midsection ↔ p ∈ range T.middleBicollar.midsection := by
  change _ ∈ range (c.rv.f ∘ T.middleBicollar.midsection) ↔ _
  rw [range_comp, c.rv.inj.mem_set_image]

def gapPlace : OrientedEmbedding T.cutComplement c.middleBicollar.complement :=
  c.middleBicollar.introPart (T.middleBicollar.join.comp c.rv) (by
    rintro _ ⟨x, rfl⟩
    exact (c.midsection_rv x.val).not.mpr x.prop)

lemma via_gapPlace (x) :
    (c.gapPlace.f x).val = c.rv.f x.val :=
  c.middleBicollar.introPart_val ..

lemma gap_lift (y : c.middleBicollar.complement.X) (p) (e : c.rv.f p = y.val) :
    ∃ x, c.gapPlace.f x = y ∧ x.val = p := by
  have k : p ∈ T.middleBicollar.openComplement :=
    (c.midsection_rv p).not.mp (by rw [e]; exact y.prop)
  exact ⟨⟨p, k⟩, Subtype.ext ((c.via_gapPlace _).trans e), rfl⟩

lemma support :
    IsClosed (c.gapPlace.f '' {x | |T.time x.val| ≤ 1/2}) := by
  convert (c.closed_rv (by norm_num : (1 : ℝ)/2 < 1)).preimage
    c.middleBicollar.join.embedding.continuous using 1
  ext y
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨x.val, h, (c.via_gapPlace x).symm⟩
  · rintro ⟨p, h, e⟩
    obtain ⟨x, d, rfl⟩ := c.gap_lift y p e
    exact ⟨x, h, d⟩

def compressionIsotopy : Isotopy c.middleBicollar.complement.toOpenManifold :=
  T.compressionIsotopy.extend c.gapPlace.preservesOrientation.regular c.gapPlace.inj
    ⟨_, c.support, fun t x h => T.compressionIsotopy_fixed t x (le_of_not_ge h)⟩

lemma in_compressionIsotopy (t x) :
    c.compressionIsotopy.f t (c.gapPlace.f x) = c.gapPlace.f (T.compressionIsotopy.f t x) :=
  Isotopy.in_extend ..

lemma outward_compressionIsotopy (t) {y} (h : y ∉ range c.gapPlace.f) :
    c.compressionIsotopy.f t y = y :=
  Isotopy.outward_extend _ _ _ _ _ h

def complementEmbedding : OrientedEmbedding (pageCylinder n) c.middleBicollar.complement :=
  c.middleBicollar.introPart c.zv (by
    rintro y h ⟨x, rfl⟩
    have k := (c.inner_meet (T.middleBicollar.midsection x)).mp h
    have a : 1/3 < |T.time (T.middleBicollar.midsection x)| := (T.cross_iff _).mp k
    rw [(T.midsection_iff _).mp (mem_range_self x)] at a
    norm_num at a)

lemma complementEmbedding_eq : c.complementEmbedding.comp c.middleBicollar.join = c.zv :=
  OrientedEmbedding.ext_fun (funext (c.middleBicollar.introPart_val _ _))

lemma complementEmbedding_iff (y) : y ∈ range c.complementEmbedding.f ↔ y.val ∈ range c.zv.f := by
  rw [← c.complementEmbedding_eq]
  change _ ↔ c.middleBicollar.join.f y ∈ range (c.middleBicollar.join.f ∘ c.complementEmbedding.f)
  rw [range_comp, c.middleBicollar.join.inj.mem_set_image]

lemma in_complementEmbedding (x) :
    c.gapPlace.f x ∈ range c.complementEmbedding.f ↔ 1/3 < |T.time x.val| := by
  rw [c.complementEmbedding_iff, c.via_gapPlace, c.inner_meet, T.cross_iff]

lemma complementEmbedding_compresses : c.complementEmbedding.Compresses := by
  apply c.compressionIsotopy.compress
  · intro t y hy
    by_cases k : y ∈ range c.gapPlace.f
    · obtain ⟨x, rfl⟩ := k
      rw [c.in_complementEmbedding] at hy
      rw [c.in_compressionIsotopy, c.in_complementEmbedding]
      exact T.compressionIsotopy_preserve t x hy
    rwa [c.outward_compressionIsotopy _ k]
  · intro y
    by_cases k : y ∈ range c.gapPlace.f
    · obtain ⟨x, rfl⟩ := k
      rw [c.in_compressionIsotopy, c.in_complementEmbedding]; exact T.compressionIsotopy_end x
    rw [c.outward_compressionIsotopy _ k, c.complementEmbedding_iff]
    rcases c.cover y.val with ⟨p,e⟩ | h
    · obtain ⟨x, h, _⟩ := c.gap_lift y p e
      exact (k ⟨x, h⟩).elim
    exact h

def gap : ComplementCompression T.cross c.rv c.zv where
  F := T.shallowPage
  r := T.middleBicollar
  v := c.middleBicollar
  band := rfl
  x := T.complementEmbedding
  left_eq := T.complementEmbedding_eq
  left_compresses := T.complementEmbedding_compresses
  z := c.complementEmbedding
  right_eq := c.complementEmbedding_eq
  right_compresses := c.complementEmbedding_compresses

/-- The full tower of cutting comparisons on a `PageSuspension`. -/
def cylinderGluing : CylinderGluing T.splitCylinder M :=
  c.gluingOfCompression c.gap

end PageSuspension

end

end OAI.Geometry.Manifold.Collars.InteriorCuts

/-! If slots model the depth < 2 part of a `PageSuspension`, compress the western piece of its
cut onto the slots. -/

namespace OAI.Geometry.Manifold.Collars.InteriorCuts

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting _root_.Topology
open Set Function Filter

open ExoticSphere.Pages.PlanarCurves ThreeEnds DepthProfile ExoticSphere.PageFibration

namespace PageSuspension

variable {M : OrientedManifold 3}

section
variable {n : ℕ} {T : ThreeEnds n} (c : PageSuspension T M)

def wm : OrientedEmbedding c.W M :=
  c.deep.west.comp c.vm

lemma west_depth (x) :
    x ∈ range c.deep.west.f ↔ c.depth x.val < 3 := by
  rw [c.deep.west_iff, ← not_le]
  apply not_congr
  constructor
  · rintro ⟨p, h, rfl⟩
    rw [c.zv_val, c.depth_z]
    exact le_min h (by norm_num)
  intro h
  obtain ⟨p, rfl⟩ := c.high x ((by norm_num : (2 : ℝ) ≤ 3).trans h)
  rw [c.zv_val, c.depth_z] at h
  exact ⟨p, h.trans (min_le_left ..), rfl⟩

lemma wm_iff (y) :
    y ∈ range c.wm.f ↔
      c.depth y < 3 ∧ (y ∈ range c.zm.f ∨ c.depth y < 2) := by
  rw [← c.inV]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(c.west_depth _).mp (mem_range_self x), ⟨_, rfl⟩⟩
  rintro ⟨h, x, rfl⟩
  obtain ⟨p, rfl⟩ := (c.west_depth x).mpr h
  exact ⟨p, rfl⟩

def narrow : Isotopy M.toOpenManifold :=
  c.toSuspension.motion (T.deformEnds thin) (c.radial.commute thin)

lemma narrow_view (t x) :
    c.narrow.f t (c.view x) = c.view ((T.deformEnds thin).f t x.1, x.2) :=
  c.toSuspension.motion_view _ (c.radial.commute thin) t x

lemma narrow_depth (t y) (h : c.depth y < 3) :
    c.depth (c.narrow.f t y) ≤ c.depth y ∧ c.depth (c.narrow.f 1 y) < 2 := by
  obtain ⟨x, rfl⟩ := c.onto y
  rw [c.depth_view, min_lt_iff] at h
  have k := h.resolve_right (by norm_num)
  rw [c.depth_view, c.narrow_view, c.narrow_view, c.depth_view, c.depth_view]
  simp only [T.deformEnds_minDepth]
  rw [ProfileIsotopy.finish, thin_three k.le, min_eq_left (a := T.minDepth x.1)
    (k.le.trans (by norm_num))]
  exact ⟨(min_le_left ..).trans (thin_le t (T.minDepth_pos x.1) k.le),
    (min_le_left ..).trans_lt (by linarith)⟩

lemma narrow_wm (t) : MapsTo (c.narrow.f t) (range c.wm.f) (range c.wm.f) := by
  intro y hy
  rw [c.wm_iff] at hy ⊢
  have d := (c.narrow_depth t y hy.1).1
  refine ⟨d.trans_lt hy.1, hy.2.imp ?_ (fun h => d.trans_lt h)⟩
  rintro ⟨p, rfl⟩
  exact ⟨((T.deformEnds thin).f t p.1, p.2), (c.narrow_view t (p.1, 3*p.2.val/8 + 1/2)).symm⟩

def stretch : Isotopy c.W.toOpenManifold :=
  c.narrow.pull c.wm.preservesOrientation.regular c.wm.inj (fun t x => c.narrow_wm t
      (mem_range_self x))

lemma stretch_val (t x) : c.wm.f (c.stretch.f t x) = c.narrow.f t (c.wm.f x) :=
  Isotopy.via_pull ..

lemma narrow_end (x) : c.depth (c.narrow.f 1 (c.wm.f x)) < 2 :=
  (c.narrow_depth 1 _ ((c.wm_iff _).mp (mem_range_self x)).1).2

end

structure TorusNeighborhood (c : PageSuspension pantsEnds M) where
  embedding : OrientedEmbedding twoTorusBands M
  shallow (y) : y ∈ range embedding.f ↔ c.depth y < 2

namespace TorusNeighborhood

variable {c : PageSuspension pantsEnds M} (b : TorusNeighborhood c)

def torusEmbedding : OrientedEmbedding twoTorusBands c.W :=
  pull b.embedding c.wm (fun x => (c.wm_iff _).mpr (by
    have k := (b.shallow _).mp (mem_range_self x)
    exact ⟨k.trans (by norm_num),.inr k⟩))

lemma embedding_eq : b.torusEmbedding.comp c.wm = b.embedding :=
  pull_then ..

lemma torusEmbedding_iff (x) :
    x ∈ range b.torusEmbedding.f ↔ c.depth (c.wm.f x) < 2 := by
  rw [← b.shallow, ← b.embedding_eq]
  change _ ↔ _ ∈ range (c.wm.f ∘ _)
  rw [range_comp, c.wm.inj.mem_set_image]

lemma stretch_end (x) : c.stretch.f 1 x ∈ range b.torusEmbedding.f := by
  rw [b.torusEmbedding_iff, c.stretch_val]
  exact c.narrow_end x

lemma compress : b.torusEmbedding.Compresses := by
  refine c.stretch.compress _ ?_ b.stretch_end
  intro t x h
  rw [b.torusEmbedding_iff] at h ⊢
  rw [c.stretch_val]
  exact ((c.narrow_depth t _ (h.trans (by norm_num))).1).trans_lt h

private abbrev start (c : PageSuspension pantsEnds M) : OrientedEmbedding (slab threeAnnuli) c.W :=
  c.deep.separatingCut.westBoundaryAttachment

def capture : OrientedEmbedding (slab threeAnnuli) twoTorusBands :=
  pull ((start c).comp (c.stretch.place 1)) b.torusEmbedding (fun _ => b.stretch_end _)

lemma route :
    b.capture.comp b.torusEmbedding = (start c).comp (c.stretch.place 1) :=
  pull_then ..

lemma lift_capture :
    IsotopicEmbedding (start c) (b.capture.comp b.torusEmbedding) := by
  rw [b.route]
  have k : IsotopicEmbedding (OrientedEmbedding.refl _) (c.stretch.place 1) :=
    ⟨c.stretch.place, OrientedEmbedding.ext_fun c.stretch.start, rfl, c.stretch.sm⟩
  exact (IsotopicEmbedding.refl (start c)).compose k

def boundaryAttachment (t : AnnulusAttachments) (h : IsotopicEmbedding b.capture t.embedding) :
    BoundaryAttachment c.cylinderGluing where
  torusEmbedding := b.torusEmbedding
  compresses := b.compress
  annulusAttachments := t
  isotopic := b.lift_capture.trans (h.compose (IsotopicEmbedding.refl _))

lemma ambientEmbedding_eq (t h) : (b.boundaryAttachment t h).ambientEmbedding = b.embedding :=
  b.embedding_eq

lemma capture_val (p) :
    b.embedding.f (b.capture.f p) =
      c.narrow.f 1 (c.wm.f ((start c).f p)) := by
  have k := congrArg (fun j => j.f p) b.route
  change b.torusEmbedding.f (b.capture.f p) = c.stretch.f 1 ((start c).f p) at k
  rw [← b.embedding_eq]
  change c.wm.f (b.torusEmbedding.f (b.capture.f p)) = _
  rw [k, c.stretch_val]

private lemma start_apply (c : PageSuspension pantsEnds M) (x w) :
    c.wm.f ((start c).f (x, w)) =
      c.zm.f (pantsEnds.collarAtDepth.f (negativeSide (x, scaledDepth w))) := by
  have e := c.deep.separatingCut.meetW (x, scaledDepth w)
  change c.deep.west.f ((start c).f (x, w)) =
    c.zv.f (pantsEnds.collarAtDepth.f (negativeSide (x, scaledDepth w))) at e
  change (c.deep.west.f ((start c).f (x, w))).val = _
  rw [e, c.zv_val]

private lemma collarAtDepth_zero (x) :
    pantsEnds.collarAtDepth.f (negativeSide (x, scaledDepth 0)) = pantsEnds.send (x, 47/16) := by
  refine congrArg pantsEnds.send (Prod.ext rfl ?_)
  change (3 + -((1-(0 : ℝ))/4)/4) = 47/16
  norm_num

lemma core (i : Fin 3) (x : Circle) (y : Band) :
    b.embedding.f (b.capture.f ((i, x, y), 0)) =
      c.view (cuff (pantsEnds.endIndex i) (x⁻¹, 47/32), 3*y.val/8 + 1/2) := by
  rw [b.capture_val, start_apply, collarAtDepth_zero]
  change c.narrow.f 1 (c.view (cuff (pantsEnds.endIndex i) (x⁻¹, 47/16), 3*y.val/8 + 1/2)) = _
  rw [c.narrow_view]
  dsimp only
  have k : 47/16 ∈ length := by constructor <;> norm_num
  rw [pantsEnds.deformEnds_cuff _ _ _ _ k, ProfileIsotopy.finish, thin_three (by norm_num)]
  norm_num

end TorusNeighborhood
end PageSuspension

end

end OAI.Geometry.Manifold.Collars.InteriorCuts
