import OAI.Geometry.ExoticSphere.Diagram.ReversalCharts
import OAI.Geometry.ExoticSphere.Disk.RegularRadii

/-!
Framed level sets in a tube track the common exterior and the endpoint framings in the strand
reversal.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Filter
open Function hiding support
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open StrandType

variable {M : OpenManifold 3} {o : Orientation.Field M}

namespace CoilEmbedding
variable (t : CoilEmbedding o)

lemma localDiffeomorph {z} (m : z ∈ coilBore) : LocalDiffeoAt SolidTorusChart M t.f z :=
  (t.pos m).regular

lemma open_image : IsOpen t.image :=
  LocalDiffeoAt.isOpen_image _ open_coil (fun _ m => t.localDiffeomorph m)

local instance : Nonempty SolidTorusChart.X := inferInstanceAs (Nonempty (Circle × Skein.Euclidean 2))
def normalCoord (x : M.X) : Skein.Euclidean 2 :=
  (invFunOn t.f coilBore x).2

lemma normalCoord_f {z} (m : z ∈ coilBore) : t.normalCoord (t.f z) = z.2 :=
  congrArg Prod.snd (t.inj.leftInvOn_invFunOn m)

lemma normalCoord_smoothAt {x} (m : x ∈ t.image) :
    SmoothAt M (TangleCategory.Euclidean 2) t.normalCoord x := by
  obtain ⟨z, h, rfl⟩ := m
  have i : LocalDiffeoAt M SolidTorusChart (invFunOn t.f coilBore) (t.f z) :=
    (t.localDiffeomorph h).of_left (eventually_of_mem (open_coil.mem_nhds h)
      (fun _ u => t.inj.leftInvOn_invFunOn u))
  exact i.smoothAt.snd

lemma jet {z} (m : z ∈ coilBore) (v) :
    derivAt M (TangleCategory.Euclidean 2) t.normalCoord (t.f z)
      (derivAt SolidTorusChart M t.f z v) = v.2 := by
  have e : t.normalCoord ∘ t.f =ᶠ[𝓝 z] Prod.snd :=
    eventually_of_mem (open_coil.mem_nhds m) (fun _ h => t.normalCoord_f h)
  erw [← ContinuousLinearMap.comp_apply, ← (t.normalCoord_smoothAt ⟨_, m, rfl⟩).d_comp
      (t.localDiffeomorph m).smoothAt,
    d_congr e, d_snd]
  rfl

lemma surj {x} (m : x ∈ t.image) :
    Surjective (derivAt M (TangleCategory.Euclidean 2) t.normalCoord x) :=
  let ⟨_, k, e⟩ := m
  e ▸ (fun v => ⟨_, t.jet k (0, v)⟩)

abbrev levelFrame := Disk.CouponChart.level t.normalCoord t.image

abbrev rowSet (v : Skein.Euclidean 2) := range (fun z : Circle => t.f (z, v))

variable {a : ℝ} {v : Skein.Euclidean 2} {x : M.X}

lemma rowSet_mem (h : ‖v‖ < 1) :
    x ∈ t.rowSet v ↔ x ∈ t.image ∧ t.normalCoord x = v := by
  constructor
  · rintro ⟨z, rfl⟩
    have i : (z, v) ∈ coilBore := h
    exact ⟨⟨_, i, rfl⟩, t.normalCoord_f i⟩
  rintro ⟨⟨⟨z, u⟩, k, rfl⟩, rfl⟩
  rw [t.normalCoord_f k]; exact ⟨z, rfl⟩

lemma levelFrame_surj (p : 0 < a) (m : x ∈ t.image) (e : t.normalCoord x = v) :
    Surjective (t.levelFrame a v x) := by
  intro y
  obtain ⟨z, h⟩ := t.surj m (a⁻¹ • y)
  refine ⟨z, ?_⟩
  erw [levelFrame, Disk.CouponChart.level_here m e, smul_apply, h, smul_inv_smul₀ p.ne']

lemma levelFrame_mem (p : 0 < a) :
    x ∈ TangleCategory.support (t.levelFrame a v) ↔ x ∈ t.image ∧ t.normalCoord x = v := by
  refine ⟨Disk.CouponChart.of_mem_level, fun ⟨m, e⟩ z => ?_⟩
  obtain ⟨r, k⟩ := t.levelFrame_surj p m e firstUnit
  exact firstAxis_ne (k.symm.trans (DFunLike.congr_fun z r))

lemma levelFrame_back (a : ℝ) {z} (m : z ∈ coilBore) (u) :
    pullFrame SolidTorusChart t.f (t.levelFrame a z.2) z u = a • u.2 := by
  change t.levelFrame _ _ _ _ = _
  erw [levelFrame, Disk.CouponChart.level_here (K := t.image) ⟨_, m, rfl⟩ (t.normalCoord_f m),
      smul_apply, t.jet m]

lemma normalCoord_range (h : ‖v‖ < 1) :
    IsCompact (t.rowSet v) ∧ IsConnected (t.rowSet v) := by
  have c : Continuous (fun z : Circle => t.f (z, v)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (t.localDiffeomorph (show (z, v) ∈ coilBore from h)).continuous.comp (f := fun y => (y, v))
        (continuousAt_id.prodMk_nhds continuousAt_const)
  exact ⟨isCompact_range c, isConnected_range c⟩

lemma levelFrame_family [T2Space M.X] {s : Set ℝ} (compact : IsCompact s)
    {a : ℝ → ℝ} {v : ℝ → Skein.Euclidean 2}
    (sa : ∀ p ∈ s, SmoothAt R R a p) (sv : ∀ p ∈ s, SmoothAt R (TangleCategory.Euclidean 2) v p)
    (pos : ∀ p ∈ s, 0 < a p) (safe : ∀ p ∈ s, ‖v p‖ < 1) :
    CompactFamily R M s (fun p => t.levelFrame (a p) (v p)) := by
  let g (z : ℝ × Circle) := t.f (z.2, v z.1)
  let K := g '' (s ×ˢ univ)
  have k : IsCompact K := (compact.prod isCompact_univ).image_of_continuousOn
    (fun z h =>
      ((t.localDiffeomorph (show (z.2, v z.1) ∈ coilBore from safe z.1 h.1)).continuous.comp (f := fun y : ℝ × Circle => (y.2, v y.1))
        (continuous_snd.continuousAt.prodMk ((sv _ h.1).continuous.comp
          continuous_fst.continuousAt))).continuousWithinAt)

  have hs : K ⊆ t.image := by
    rintro _ ⟨z, ⟨i, _⟩, rfl⟩; exact ⟨(z.2, v z.1), safe z.1 i, rfl⟩
  have inc (p) (i : p ∈ s) : TangleCategory.support (t.levelFrame (a p) (v p)) ⊆ K := by
    intro x h
    obtain ⟨z, e⟩ := (t.rowSet_mem (safe p i)).mpr ((t.levelFrame_mem (pos p i)).mp h)
    exact ⟨(p, z), ⟨i, trivial⟩, e⟩
  refine ⟨?_, K, k, inc⟩
  rintro ⟨p, x⟩ i
  by_cases m : x ∈ K
  swap
  · refine regularFamilyAt_zero.congr ?_
    filter_upwards [nhdsWithin_le_nhds
      (continuous_snd.continuousAt (k.isClosed.isOpen_compl.mem_nhds m)),
      self_mem_nhdsWithin] with y n j
    exact (zero_of_off (fun h => n (inc y.1 j h))).symm
  have slot := hs m
  refine ⟨fun y => a y.1 • (t.normalCoord y.2 - v y.1),
    (smoothAt_fst.comp_smoothMap (sa p i)).smul ((smoothAt_snd.comp_smoothMap (t.normalCoord_smoothAt slot)).sub
      (smoothAt_fst.comp_smoothMap (sv p i))), ?_⟩
  filter_upwards [continuous_snd.continuousAt (t.open_image.mem_nhds slot)]
  rintro ⟨q, y⟩ (n : y ∈ t.image) j

  dsimp only
  constructor
  · change _ ↔ y ∈ TangleCategory.support (t.levelFrame (a q) (v q))
    rw [t.levelFrame_mem (pos q j), smul_eq_zero_iff_right (pos q j).ne', sub_eq_zero,
      and_iff_right n]
  intro o
  obtain ⟨_, e⟩ := (t.levelFrame_mem (pos q j)).mp o
  refine ⟨t.levelFrame_surj (pos q j) n e, ?_⟩
  have c := t.normalCoord_smoothAt n
  erw [(smoothAt_const (B := R) (a q)).d_smul (c.sub (smoothAt_const _)),
    c.d_sub (smoothAt_const _), d_const, d_const, levelFrame, Disk.CouponChart.level_here n e]
  simp
  rfl

def orientedFrame (v : Skein.Euclidean 2) (sign : Bool) (a : ℝ := 1) :=
  if sign then t.levelFrame a v else reverse (t.levelFrame a v)

lemma supp_orientedFrame (p : 0 < a) (h : ‖v‖ < 1) (sign) :
    TangleCategory.support (t.orientedFrame v sign a) = t.rowSet v := by
  rw [orientedFrame]; split
  · exact Set.ext fun _ => (t.levelFrame_mem p).trans (t.rowSet_mem h).symm
  rw [supp_reverse]
  exact Set.ext fun _ => (t.levelFrame_mem p).trans (t.rowSet_mem h).symm

lemma tidy_levelFrame [T2Space M.X] (p : 0 < a) (h : ‖v‖ < 1) :
    CompactFraming M (t.levelFrame a v) := by
  have f := t.levelFrame_family (isCompact_singleton (x := (0 : ℝ)))
    (fun _ _ => smoothAt_const (B := R) a) (fun _ _ => smoothAt_const (B := TangleCategory.Euclidean 2) v)
    (fun _ _ => p) (fun _ _ => h)
  exact ⟨fun x => (f.1 ((0 : ℝ), x) rfl).slice rfl, by
    change IsCompact (TangleCategory.support (t.orientedFrame v true a))
    rw [t.supp_orientedFrame p h true]; exact (t.normalCoord_range h).1⟩

lemma tidy_orientedFrame [T2Space M.X] (p : 0 < a) (h : ‖v‖ < 1) (sign) :
    CompactFraming M (t.orientedFrame v sign a) := by
  rw [orientedFrame]; split
  · exact t.tidy_levelFrame p h
  exact (t.tidy_levelFrame p h).reverse

lemma orientedFrame_back (sign : Bool) (a : ℝ) {z} (m : z ∈ coilBore) (u) :
    pullFrame SolidTorusChart t.f (t.orientedFrame z.2 sign a) z u =
      if sign then a • u.2 else flipUnit (a • u.2) := by
  rw [orientedFrame]; split
  · exact t.levelFrame_back _ m _
  rw [← reverse_back, reverse_apply, t.levelFrame_back _ m]

lemma coilAt (h : ‖v‖ < 1) (sign) : ParallelFraming t.f v sign (t.orientedFrame v sign) where
  support := t.supp_orientedFrame zero_lt_one h sign
  first z u := by
    change pullFrame SolidTorusChart t.f (t.orientedFrame (z, v).2 sign) (z, v) u 0 = _
    rw [t.orientedFrame_back _ _ (show (z, v) ∈ coilBore from h), one_smul]
    split; rfl; exact flip_fst _
  second z u := by
    rw [t.orientedFrame_back _ _ (show (z, v) ∈ coilBore from h), one_smul]
    split; rfl; exact flip_snd _

end CoilEmbedding

lemma coil_norm (r) : ‖coilPlane r‖ = |r| := by
  have h : coilPlane r = EuclideanSpace.single 1 r := by
    ext i; fin_cases i <;> simp [coilPlane, zip2_fst, zip2_snd]
  rw [h]; simp

namespace StrandType

def isUpper : StrandType → Bool
  | topbar => true
  | _ => false

/-- Meridian offset. -/
def meridianOffset : StrandType → ℝ
  | topbar => 0
  | low _ => 0
  | red => 1/2
  | doublet false => 11/20
  | doublet true => 9/20

variable (j : StrandType)

abbrev center := coilPlane j.meridianOffset

def scale : StrandType → ℝ
  | doublet _ => 10
  | _ => 1

lemma scale_mul : j.scale * 10 = j.speed := by cases j <;> norm_num [scale, StrandType.speed]

lemma dp : 0 < j.scale := by cases j <;> norm_num [scale]

lemma fit : ‖j.center‖ < 9/10 := by
  rw [center, coil_norm]
  cases j
  case doublet b => cases b <;> norm_num [meridianOffset]
  all_goals norm_num [meridianOffset]

lemma safe : ‖j.center‖ < 1 := j.fit.trans (by norm_num)

lemma seen (x) : gauge j.isUpper (j.atX x) = j.center := by
  rw [gauge_mk]
  cases j
  case doublet b => cases b <;> norm_num [isUpper,rowHeight,sideSign,atX,y,center,meridianOffset,coilPlane]
  all_goals norm_num [isUpper, rowHeight, sideSign, atX, y, center, meridianOffset, coilPlane]

lemma lit (p) : j.On p ↔ (toCoil j.isUpper p).2 = j.center := by
  constructor
  · intro e
    rw [e]; exact j.seen _
  intro e
  refine (rescaleTube_gauge j.isUpper p).symm.trans ?_
  change gauge j.isUpper p = _ at e
  rw [e, ← j.seen (axisCoord p)]
  exact rescaleTube_gauge j.isUpper (j.atX (axisCoord p))

end StrandType

namespace CoilEmbedding

variable (t : CoilEmbedding o)

abbrev strand (j : StrandType) := t.orientedFrame j.center j.sign j.scale

lemma tidy [T2Space M.X] (j) : CompactFraming M (t.strand j) := t.tidy_orientedFrame j.dp j.safe _

lemma support (j) : TangleCategory.support (t.strand j) = t.rowSet j.center :=
  t.supp_orientedFrame j.dp j.safe _

lemma strand_mem (j) (x) :
    x ∈ TangleCategory.support (t.strand j) ↔ x ∈ t.image ∧ t.normalCoord x = j.center := by
  rw [t.support, t.rowSet_mem j.safe]

lemma strand_image (j) : TangleCategory.support (t.strand j) ⊆ t.image :=
  fun _ h => ((t.strand_mem ..).mp h).1

lemma disjoint {i j : StrandType} (n : i.meridianOffset ≠ j.meridianOffset) :
    Disjoint (TangleCategory.support (t.strand i)) (TangleCategory.support (t.strand j)) :=
  Set.disjoint_left.mpr fun _ a b =>
    n (congrArg Prod.snd (zip2.injective (((t.strand_mem ..).mp a).2.symm.trans
      ((t.strand_mem ..).mp b).2)))

lemma flip_baton (v) : flipUnit (Boundary.signedFrame true v) = Boundary.signedFrame false v := by
  ext i; fin_cases i <;> simp [flip_fst, flip_snd, Boundary.signedFrame_apply, zip2_fst, zip2_snd]

lemma matches_strand {B : AxialBox} (m : BoxChart o B) (j : StrandType) {p} (i : p ∈ B.interior)
    (hit : ∀ z, z ∈ coilBore → (m.f p = t.f z ↔ toCoil j.isUpper p = z))
    (near : toCoil j.isUpper p ∈ coilBore → m.f =ᶠ[𝓝 p] t.f ∘ toCoil j.isUpper) :
    MatchesStrandsAt (m.read (t.strand j)) [j] p where
  present := by
    simp only [List.mem_singleton, exists_eq_left, j.lit p]
    rw [m.supp_iff i, t.support]
    constructor
    · rintro ⟨z, e⟩
      rw [(hit (z, j.center) j.safe).mp e.symm]
    · intro e
      refine ⟨(toCoil j.isUpper p).1, ((hit ((toCoil j.isUpper p).1, j.center) ?_).mpr
            (Prod.ext rfl e)).symm⟩
      exact j.safe
  frameAlong k a b v := by
    obtain rfl : k = j := List.mem_singleton.mp a
    have e := (k.lit p).mp b
    have ok : toCoil k.isUpper p ∈ coilBore := show ‖(toCoil k.isUpper p).2‖ < 1 from by rw [e]; exact k.safe
    rw [BoxChart.read, (pullFrame_congr (A := ambientSpace) _ (near ok)).eq_of_nhds,
      ← (LocalDiffeoAt.smoothAt ((toCoil_pos k.isUpper).regular p)).pullFrame_comp (t.localDiffeomorph ok).smoothAt]
    change pullFrame SolidTorusChart t.f (t.orientedFrame k.center _ _) (toCoil k.isUpper p)
      (derivAt ambientSpace SolidTorusChart (toCoil k.isUpper) p v) = _
    rw [← e, t.orientedFrame_back _ _ ok, toCoil_d, smul_smul, k.scale_mul, StrandType.frameAlong]
    cases k.sign
    · simp [flip_baton]
    rfl

end CoilEmbedding

lemma TubeAttachment.read {c : BoxChart o outerBox} {t : CoilEmbedding o} (j : StrandType)
    (h : TubeAttachment c t j.isUpper)
    {p} (i : p ∈ outerBox.interior) : MatchesStrandsAt (c.read (t.strand j)) [j] p :=
  t.matches_strand c j i (h p i) (h.match_germ i)

namespace AttachedChart

variable (d : AttachedChart o)

lemma matchesStrandsAt_lower (j : StrandType) (l : j.isUpper = false) {p} (i : p ∈ outerLongBox.interior) :
    MatchesStrandsAt (d.lanes.read (d.coil.strand j)) [j] p := by
  apply d.coil.matches_strand _ _ i
  · rw [l]; exact fun z m => ⟨d.coil.inj (outerLongBox_mapsTo i) m, congrArg d.coil.f⟩
  rw [l]
  exact fun _ => .rfl

lemma covered (j) :
    support (d.coil.strand j) ⊆ d.transitionChart.slot ∪ d.longChart.slot := by
  rw [d.coil.support]
  rintro _ ⟨z, rfl⟩
  exact d.cover z j.fit

end AttachedChart
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

/-! The reversal comparison, in a deck. -/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Filter
open Function hiding support
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open StrandType

variable {M : OpenManifold 3} {o : Orientation.Field M}

/-- Exterior with an optional upper line. -/
structure ExteriorSupport (d : AttachedChart o) (q : Bool) where
  exterior : Frame M
  tidy : CompactFraming M exterior
  avoid : Disjoint d.coil.image (support exterior)
  exterior_strands : ∀ p ∈ outerBox.interior, MatchesStrandsAt (d.chart.read exterior) (topLane q) p

variable {d : AttachedChart o} {q : Bool}

namespace ExteriorSupport
variable (s : ExteriorSupport d q)

abbrev strandFrame (u : Bool) := d.coil.strand (low u) + s.exterior

abbrev originalFrame := s.strandFrame true

abbrev negativeFrame := s.strandFrame false

lemma sideSign (j) : Disjoint (support (d.coil.strand j)) (support s.exterior) :=
  s.avoid.mono_left (d.coil.strand_image j)

lemma tidy_strandFrame [T2Space M.X] (u) : CompactFraming M (s.strandFrame u) :=
  (d.coil.tidy _).add s.tidy (s.sideSign _)

lemma type_strandFrame (u) {p} (m : p ∈ outerBox.interior) :
    MatchesStrandsAt (d.chart.read (s.strandFrame u)) (lanes q u) p :=
  (TubeAttachment.read (low u) d.tubeAttachment m).append (s.exterior_strands p m) m (s.sideSign _)

lemma type_originalFrame {p} (m : p ∈ outerBox.interior) :
    MatchesStrandsAt (d.chart.read s.originalFrame) (lanes q true) p :=
  s.type_strandFrame true m

lemma d_hem : d.middleChart.boundaryGerm (middlePort q) s.originalFrame :=
  d.chart.hem_through middleBox_within_outerBox (middle_ordered q) isClosed_empty (empty_subset _)
    (fun _ h _ => s.type_originalFrame h)

lemma longChart_strandFrame (u) {p} (m : p ∈ outerLongBox.interior) :
    MatchesStrandsAt (d.lanes.read (s.strandFrame u)) (lanes false u) p := by
  have z : d.lanes.f p ∈ d.coil.image := ⟨_, outerLongBox_mapsTo m, rfl⟩
  apply (d.matchesStrandsAt_lower (low u) rfl m).congr
  exact pullFrame_mono
    (by rw [strandFrame, Pi.add_apply, zero_of_off (Set.disjoint_left.mp s.avoid z), add_zero])

lemma longChart_originalFrame {p} (m : p ∈ outerLongBox.interior) :
    MatchesStrandsAt (d.lanes.read s.originalFrame) (lanes false true) p :=
  s.longChart_strandFrame true m

lemma l_hem : d.longChart.boundaryGerm longPort s.originalFrame :=
  d.lanes.hem_through longBox_within_outerLongBox long_ordered isClosed_empty (empty_subset _)
    (fun _ h _ => s.longChart_originalFrame h)

abbrev initial [T2Space M.X] := ColoredLink.blueLink s.originalFrame (s.tidy_strandFrame true)

end ExteriorSupport

abbrev correction (d : AttachedChart o) := (d.chart.band coreBox_within_outerBox).area

def Replaces (d : AttachedChart o) (w v : Frame M) := EqOn w v (correction d)ᶜ

lemma Replaces.read {w v} (e : Replaces d w v) {p} (h : p ∈ outerBox.interior)
    (m : p ∉ coreBox.body) :
    d.chart.read w p = d.chart.read v p :=
  pullFrame_mono (e (show d.chart.f p ∉ correction d from mt
        (d.chart.mem_area coreBox_within_outerBox h).mp m))

lemma Replaces.agrees_in_longChart {w v} (e : Replaces d w v) {p} (h : p ∈ outerLongBox.interior) :
    d.lanes.read w p = d.lanes.read v p :=
  pullFrame_mono (e (d.off h))

lemma coreBox_normal_bound {p} (h : p ∈ coreBox.body) : ‖normalCoords p‖ ≤ 1/2 := by
  simpa [coreBox, AxialBox.dist_zero] using h.2

lemma clear_raw {p} (h : p ∈ coreBox.body) :
    gauge false p 1 ≤ 0 := by
  have n : |p.1.2| ≤ 1/2 :=
    (le_trans (show |p.1.2| ≤ ‖normalCoords p‖ from PiLp.norm_apply_le (normalCoords p) 0) (coreBox_normal_bound h))
  rw [gauge_mk, zip2_snd]; norm_num [rowHeight, sideSign]
  linarith [(abs_le.mp n).1]

lemma clear_real {z} (k : z ∈ coilBore) (m : d.coil.f z ∈ correction d) :
    z.2 1 ≤ 0 := by
  rw [correction, d.chart.area] at m
  obtain ⟨p, h, e⟩ := m
  rw [← (d.tubeAttachment p (coreBox_within_outerBox h) _ k).mp e]
  exact clear_raw h

structure ReversedPatch (s : ExteriorSupport d q) where
  b : Frame M
  tidy : CompactFraming M b
  eqn : Replaces d b s.negativeFrame
  flat (p) : p ∈ outerBox.interior → p ∈ support (d.chart.read b) → p.2 = 0
  vertical (p) : p ∈ outerBox.interior → p ∈ support (d.chart.read b) → 0 < d.chart.read b p Diagram.vertical 0

abbrev side (e : Bool) (p : Solid) := if e then 0 < axisCoord p else axisCoord p < 0

def ComponentsSeparate (q : Bool) (s : Set Solid) : Prop :=
  if q then (∀ p ∈ s, axisCoord p ≠ 0) ∧ ∀ e, IsPreconnected {p ∈ s | side e p}
  else IsPreconnected s

namespace ReversedPatch

variable {s : ExteriorSupport d q} (r : ReversedPatch s)

abbrev restrictedSupport := innerBox.body ∩ support (d.chart.read r.b)

abbrev ComponentsSeparate := LocalCrossings.ComponentsSeparate q r.restrictedSupport

lemma type_out {p} (h : p ∈ outerBox.interior) (m : p ∉ coreBox.body) :
    MatchesStrandsAt (d.chart.read r.b) (lanes q false) p :=
  (s.type_strandFrame false h).congr (r.eqn.read h m).symm

lemma tine {p} (h : p ∈ outerLongBox.interior) :
    MatchesStrandsAt (d.lanes.read r.b) (lanes false false) p :=
  (s.longChart_strandFrame false h).congr (r.eqn.agrees_in_longChart h).symm

lemma narrow {p} (h : p ∈ outerBox.interior) (m : p ∈ support (d.chart.read r.b)) :
    ‖normalCoords p‖ ≤ 1/2 := by
  by_cases k : p ∈ coreBox.body
  · exact coreBox_normal_bound k
  obtain ⟨j, i, a⟩ := (r.type_out h k).present.mp m
  rw [a, atX, normalCoord_level, norm_y]
  rcases List.mem_cons.mp i with rfl|u
  · norm_num [y]
  obtain ⟨_, rfl⟩ := mem_top.mp u
  norm_num [y]

lemma avoid {x} (m : x ∈ d.coil.image) (p : 0 < d.coil.normalCoord x 1) : x ∉ support r.b := by
  have n : x ∉ correction d := by
    obtain ⟨z, k, rfl⟩ := m
    rw [d.coil.normalCoord_f k] at p
    exact fun h => p.not_ge (clear_real k h)
  suffices r.b x = 0 from fun h => h this
  rw [r.eqn n]

  rw [ExteriorSupport.negativeFrame, ExteriorSupport.strandFrame, Pi.add_apply,
      zero_of_off (Set.disjoint_left.mp s.avoid m), add_zero]
  exact zero_of_off (fun k => by
    rw [((d.coil.strand_mem _ x).mp k).2] at p
    exact (lt_irrefl _ p))

lemma disjoint_supports {j : StrandType} (p : 0 < j.meridianOffset) :
    Disjoint (support (d.coil.strand j)) (support r.b) :=
  Set.disjoint_left.mpr fun _ h =>
    let ⟨m, e⟩ := (d.coil.strand_mem ..).mp h
    r.avoid m (by rw [e]; exact p)

lemma apartRed : Disjoint (support (d.coil.strand red)) (support r.b) :=
  r.disjoint_supports (by norm_num [meridianOffset])

def correctedDiagram [T2Space M.X] : ColoredLink M where
  blue := r.b
  red := d.coil.strand red
  compactFramingBlue := r.tidy
  compactFramingRed := d.coil.tidy red
  disjointSupports := r.apartRed.symm

abbrev pair (d : AttachedChart o) := d.coil.strand (doublet false) + d.coil.strand (doublet true)

lemma pair_sep (d : AttachedChart o) :
    Disjoint (support (d.coil.strand (doublet false))) (support (d.coil.strand (doublet true))) :=
  d.coil.disjoint (by norm_num [meridianOffset])

lemma apartPair : Disjoint (support (pair d)) (support r.b) := by
  rw [pair, supp_join (pair_sep _)]
  exact (r.disjoint_supports (by norm_num [meridianOffset])).union_left
    (r.disjoint_supports (by norm_num [meridianOffset]))

lemma type_pair (d : AttachedChart o) {p} (h : p ∈ outerBox.interior) :
    MatchesStrandsAt (d.chart.read (pair d)) twins p :=
  (TubeAttachment.read (doublet false) d.tubeAttachment h).append
    (TubeAttachment.read (doublet true) d.tubeAttachment h) h (pair_sep d)

/-- Doubled reading frame. -/
abbrev correctedFrame := pair d + r.b

lemma type_proof {p} (h : p ∈ outerBox.interior) (m : p ∉ coreBox.body) :
    MatchesStrandsAt (d.chart.read r.correctedFrame) (resolutionLaws q) p :=
  (type_pair _ h).append (r.type_out h m) h r.apartPair

lemma longChart_correctedFrame {p} (h : p ∈ outerLongBox.interior) :
    MatchesStrandsAt (d.lanes.read r.correctedFrame) (resolutionLaws false) p :=
  ((d.matchesStrandsAt_lower (doublet false) rfl h).append
    (d.matchesStrandsAt_lower (doublet true) rfl h) h (pair_sep d)).append (r.tine h) h r.apartPair

lemma field_hem : d.innerChart.boundaryGerm (innerPort q) r.correctedFrame :=
  d.chart.hem_through innerBox_within_outerBox (inner_ordered q) coreBox.compact_body.isClosed
    (middleBox_within_innerBox.trans coreBox_within_middleBox)
    (fun _ h m => r.type_proof h m)

lemma proof_supp {p} (h : p ∈ outerBox.interior) :
    p ∈ support (d.chart.read r.correctedFrame) ↔
    (∃ j ∈ twins, j.On p) ∨ p ∈ support (d.chart.read r.b) := by
  rw [← (type_pair d h).present, d.chart.supp_iff h, correctedFrame, supp_join r.apartPair,
    d.chart.supp_iff h, d.chart.supp_iff h]
  rfl

lemma no_twin {p} (m : p ∈ coreBox.body) : ¬ ∃ j ∈ twins, j.On p := by
  rintro ⟨j, i, o⟩
  have n := coreBox_normal_bound m
  rw [o, atX, normalCoord_level, norm_y] at n
  simp [twins] at i
  rcases i with rfl|rfl <;> norm_num [y] at n

lemma proof_level {p} (h : p ∈ outerBox.interior)
    (k : p ∈ support (d.chart.read r.correctedFrame)) :
    p.2 = 0 ∧ 0 < d.chart.read r.correctedFrame p Diagram.vertical 0 := by
  by_cases m : p ∈ coreBox.body
  · have z : d.chart.f p ∉ support (pair d) :=
      fun e => no_twin m ((type_pair d h).present.mp ((d.chart.supp_iff h _).mpr e))
    have f : d.chart.read r.correctedFrame p = d.chart.read r.b p :=
      pullFrame_mono (by rw [correctedFrame, Pi.add_apply, zero_of_off z, zero_add])
    have b : p ∈ support (d.chart.read r.b) := fun e => k (f.trans e)
    rw [f]
    exact ⟨r.flat _ h b, r.vertical _ h b⟩
  exact ⟨(r.type_proof h m).flat k, (r.type_proof h m).vertical k⟩

end ReversedPatch

namespace ExteriorSupport
variable [T2Space M.X]

def unchangedFrame (s : ExteriorSupport d q) : ReversedPatch s where
  b := s.negativeFrame
  tidy := s.tidy_strandFrame false
  eqn := fun _ _ => rfl
  flat _ h := (s.type_strandFrame false h).flat
  vertical _ h := (s.type_strandFrame false h).vertical

end ExteriorSupport

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
