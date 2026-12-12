import OAI.Geometry.ExoticSphere.Holonomy.PuncturedPlane
import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms

/-!
Extending two disk interiors along their bicollared seams gives a height decomposition of the
surface.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Holonomy
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter _root_.Topology

/-!
## Building overlaps between ideal triangles

A `DiskSeams` on S gives two disjoint disk interiors separated by bicollared seams. Push
along seam strips to make a `HeightDecomposition`.
-/

structure DiskSeams (S : Manifold.Collars.OrientedManifold 2) (n : ℕ) where
  l : Manifold.Collars.OrientedEmbedding Disk S
  r : Manifold.Collars.OrientedEmbedding Disk S
  seam : Fin n → Manifold.Collars.OrientedEmbedding Disk S
  disjointImages : Disjoint (range l.f) (range r.f)
  cut : Pairwise fun i j => Disjoint (range (seam i).f) (range (seam j).f)
  mem_left_iff_neg (i) (p : Disk.X) : (seam i).f p ∈ range l.f ↔ p.2.val < 0
  mem_right_iff_pos (i) (p : Disk.X) : (seam i).f p ∈ range r.f ↔ 0 < p.2.val
  bandIntervals (x : S.X) : x ∈ range l.f ∨ x ∈ range r.f ∨ ∃ i, x ∈ range (seam i).f
  safe (i) : IsClosed ((seam i).f '' {p | |p.2.val| ≤ 1/2})

namespace DiskSeams
variable {S : Manifold.Collars.OrientedManifold 2} {n : ℕ} (h : DiskSeams S n)

abbrev web : Set S.X := {x | ∃ i, x ∈ range (h.seam i).f}

abbrev zone : Set S.X := ⋃ i, (h.seam i).f '' {p | |p.2.val| ≤ 1/2}

lemma closed : IsClosed h.zone := isClosed_iUnion_of_finite h.safe

lemma zone_le : h.zone ⊆ h.web := iUnion_subset fun i =>
  (image_subset_range _ _).trans (fun _ g => ⟨i, g⟩)

lemma not_zone {i} {p} (hp : (h.seam i).f p ∉ h.zone) :
    1/2 < |p.2.val| :=
  lt_of_not_ge fun g => hp (mem_iUnion.mpr ⟨i, p, g, rfl⟩)

open Classical in
def mix {α : Type} (g : Fin n → Disk.X → α) (f : S.X → α) (x : S.X) : α :=
  if k : x ∈ h.web then g k.choose k.choose_spec.choose else f x

lemma mix_in {α} (g : Fin n → Disk.X → α) (f) (i p) :
    h.mix g f ((h.seam i).f p) = g i p := by
  let k : (h.seam i).f p ∈ h.web := ⟨i, p, rfl⟩
  rw [mix, dite_eq_left k]
  suffices ∀ j z, (h.seam j).f z = (h.seam i).f p → g j z = g i p
    from this _ _ k.choose_spec.choose_spec
  intro j z e
  have t : i = j := by_contra fun ne =>
    disjoint_left.mp (h.cut ne) ⟨p, rfl⟩ ⟨z, e⟩
  subst j
  exact congrArg _ ((h.seam i).inj e)

open Classical in
def side (x : S.X) : ℝ := if x ∈ range h.l.f then -1 else 1

def cutline (w : ℝ) := max (-1) (min (4*w) 1)

def height := h.mix (fun _ p => cutline p.2.val) h.side

lemma height_in (i p) : h.height ((h.seam i).f p) = cutline p.2.val :=
  h.mix_in ..

lemma height_out {x} (k : x ∉ h.web) : h.height x = h.side x := dite_eq_right k

lemma height_side {x} (k : x ∉ h.zone) : h.height x = h.side x := by
  by_cases w : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := w
    rw [height_in, side]
    simp only [h.mem_left_iff_neg]
    have := h.not_zone k
    unfold cutline
    grind
  exact h.height_out w

lemma ct : Continuous h.height := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases k : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := k
    apply (h.seam i).embedding.continuousAt_iff.mp
    rw [show h.height ∘ (h.seam i).f = _ from funext (h.height_in i)]
    apply Continuous.continuousAt
    exact continuous_const.max
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).min continuous_const)
  have v := h.closed.isOpen_compl.mem_nhds (show x ∉ h.zone from fun w => k (h.zone_le w))
  rcases h.bandIntervals x with l | r | w
  · apply (continuousAt_const (y := (-1 : ℝ))).congr
    filter_upwards [v, h.l.embedding.isOpen_range.mem_nhds l] with y a b
    rw [h.height_side a, side, ite_eq_left b]
  · apply (continuousAt_const (y := (1 : ℝ))).congr
    filter_upwards [v, h.r.embedding.isOpen_range.mem_nhds r] with y a b
    rw [h.height_side a, side, ite_eq_right (disjoint_right.mp h.disjointImages b)]
  · exact (k w).elim

structure SupportedReparametrization extends Manifold.Collars.IncreasingDiffeo where
  fixed (x) : 1/2 ≤ |x| → toIncreasingDiffeo x = x

lemma SupportedReparametrization.hit (t : ℝ) (k : |t| < 1/2) : ∃ r : SupportedReparametrization, r.fn 0 = t := by
  obtain ⟨kl, kr⟩ := abs_lt.mp k
  obtain ⟨p, pl, pr⟩ :=
    Manifold.Collars.IncreasingDiffeo.refl.splice' (Manifold.Collars.IncreasingDiffeo.translate t)
    (show -(1/2 : ℝ) < 0 by norm_num) (by change -(1/2) < 0+t; linarith)
  have e : p 0 = t := (pr 0 le_rfl).trans (zero_add _)
  obtain ⟨q, ql, qr⟩ := p.splice' Manifold.Collars.IncreasingDiffeo.refl
    (show (0 : ℝ) < 1/2 by norm_num) (by rw [e]; exact kr)
  refine ⟨⟨q, ?_⟩, (ql 0 le_rfl).trans e⟩
  intro x l
  rcases le_abs.mp l with l|l
  · exact qr x l
  · exact (ql x (by linarith)).trans (pl x (by linarith))

variable (r : SupportedReparametrization)

def SupportedReparametrization.drag (p : Disk.X) : Disk.X :=
  (p.1, r.band (r.fixed _ (by norm_num)) (r.fixed _ (by norm_num)) p.2)

lemma SupportedReparametrization.pos :
    Manifold.Orientation.PreservesOrientation Disk.orientation Disk.orientation r.drag :=
  (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).prod
    (r.positive_band ..)

lemma SupportedReparametrization.bij : Bijective r.drag :=
  bijective_id.prodMap (Manifold.Collars.IncreasingDiffeo.band ..).bijective

def slide := h.mix (fun i => (h.seam i).f ∘ r.drag) id

lemma slide_in (i p) : h.slide r ((h.seam i).f p) = (h.seam i).f (r.drag p) :=
  h.mix_in ..

lemma slide_out {x} (k : x ∉ h.web) : h.slide r x = x := dite_eq_right k

lemma slide_fixed {x} (k : x ∉ h.zone) : h.slide r x = x := by
  by_cases w : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := w
    rw [slide_in]
    exact congrArg _ (Prod.ext rfl (Subtype.ext (r.fixed _ (h.not_zone k).le)))
  exact h.slide_out r w

lemma slide_web (x) : h.slide r x ∈ h.web ↔ x ∈ h.web := by
  by_cases k : x ∈ h.web
  · refine iff_of_true ?_ k
    obtain ⟨i, p, rfl⟩ := k
    rw [slide_in]
    exact ⟨i, _, rfl⟩
  rw [h.slide_out r k]

lemma slide_onto : Surjective (h.slide r) := by
  intro x
  by_cases w : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := w
    obtain ⟨p, rfl⟩ := r.bij.2 p
    exact ⟨_, h.slide_in r i p⟩
  exact ⟨_, h.slide_out r w⟩

def push : Manifold.Collars.OrientedEmbedding S S where
  f := h.slide r
  preservesOrientation := Manifold.Orientation.positive_of fun x => by
    by_cases k : x ∈ h.web
    · obtain ⟨i, p, rfl⟩ := k
      apply ((h.seam i).preservesOrientation.pointwise p).of_comp_right
      rw [show h.slide r ∘ (h.seam i).f = _ from funext (h.slide_in r i)]
      exact (r.pos.comp (h.seam i).preservesOrientation).pointwise p
    · apply ((Manifold.Orientation.PreservesOrientation.identity S.orientation).pointwise x).germ
      filter_upwards [h.closed.isOpen_compl.mem_nhds
        (show x ∉ h.zone from fun w => k (h.zone_le w))]
      exact fun y z => (h.slide_fixed r z).symm
  inj := by
    intro x y e
    have w : x ∈ h.web ↔ y ∈ h.web := by rw [← slide_web h r,e,slide_web]
    by_cases k : x ∈ h.web
    · obtain ⟨j, q, rfl⟩ := w.mp k
      obtain ⟨i, p, rfl⟩ := k
      rw [slide_in, slide_in] at e
      by_cases c : i = j
      · subst j
        exact congrArg _ (r.bij.1 ((h.seam i).inj e))
      · exact (disjoint_left.mp (h.cut c) ⟨_, e⟩ ⟨_, rfl⟩).elim
    rwa [h.slide_out r k, h.slide_out r (w.not.mp k)] at e

lemma exists_left_disk : ∃ p : Manifold.Collars.OrientedEmbedding Disk S, range p.f = {x | h.height x < 1} := by
  obtain ⟨r, e⟩ := SupportedReparametrization.hit (1/4) (by norm_num)
  refine ⟨h.l.comp (h.push r), ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := h.slide_onto r y
  change h.slide r x ∈ range (h.slide r ∘ h.l.f) ↔ _
  rw [range_comp, (show Injective (h.slide r) from (h.push r).inj).mem_set_image, mem_ofPred]
  by_cases k : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := k
    rw [h.mem_left_iff_neg, slide_in, height_in]
    have g : r.fn p.2.val < 1/4 ↔ p.2.val < 0 := e ▸ r.strict.lt_iff_lt
    change _ ↔ cutline (r.fn p.2.val) < 1
    unfold cutline
    grind
  rw [h.slide_out r k, h.height_out k, side]
  split <;> simp [*]

lemma exists_right_disk : ∃ p : Manifold.Collars.OrientedEmbedding Disk S, range p.f = {x | -1 < h.height x} := by
  obtain ⟨r, e⟩ := SupportedReparametrization.hit (-1/4) (by norm_num)
  refine ⟨h.r.comp (h.push r), ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := h.slide_onto r y
  change h.slide r x ∈ range (h.slide r ∘ h.r.f) ↔ _
  rw [range_comp, (show Injective (h.slide r) from (h.push r).inj).mem_set_image, mem_ofPred]
  by_cases k : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := k
    rw [h.mem_right_iff_pos, slide_in, height_in]
    have g : -1/4 < r.fn p.2.val ↔ 0 < p.2.val := e ▸ r.strict.lt_iff_lt
    change _ ↔ -1 < cutline (r.fn p.2.val)
    unfold cutline
    grind
  rw [h.slide_out r k, h.height_out k, side]
  split
  · exact iff_of_false (disjoint_left.mp h.disjointImages ‹_›) (by norm_num)
  · exact iff_of_true (((h.bandIntervals x).resolve_left ‹_›).resolve_right k) (by norm_num)

def shrink (w : Band) : Band :=
  ⟨w.val/4, by constructor <;> linarith [w.prop.1, w.prop.2]⟩

lemma smaller (w) : cutline (shrink w).val = w.val := by
  unfold cutline shrink
  dsimp
  grind [w.prop.1, w.prop.2]

def slim : Manifold.Collars.OrientedEmbedding Disk Disk where
  f := Prod.map id shrink
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.bandOrientation).prod
    (Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
      (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real (f := fun x => x/4)
        (by fun_prop) fun x => by simp)))
  inj := injective_id.prodMap fun x y e =>
    Subtype.ext (by have := congrArg Subtype.val e; dsimp [shrink] at this; linarith)

def middle (i) := slim.comp (h.seam i)

lemma smaller_range (i) : range (h.middle i).f ⊆ range (h.seam i).f :=
  range_comp_subset_range slim.f (h.seam i).f

lemma level (i) (p) : h.height ((h.middle i).f p) = p.2.val :=
  (h.height_in i _).trans (smaller p.2)

def heightDecomposition (hn : 0 < n) : HeightDecomposition S where
  height := h.height
  continuous := h.ct
  left := h.exists_left_disk.choose
  right := h.exists_right_disk.choose
  left_range := h.exists_left_disk.choose_spec
  right_range := h.exists_right_disk.choose_spec
  n := n
  pos := hn
  middle := h.middle
  disjoint := fun _ _ e => (h.cut e).mono (h.smaller_range _) (h.smaller_range _)
  middle_range := by
    ext x
    rw [mem_iUnion, mem_ofPred]
    constructor
    · rintro ⟨i, p, rfl⟩
      rw [h.level]
      exact p.2.prop
    · intro g
      by_cases k : x ∈ h.web
      · obtain ⟨i, ⟨y, w⟩, rfl⟩ := k
        rw [height_in] at g
        have e : shrink ⟨cutline w.val, g⟩ = w := Subtype.ext (by
          dsimp [shrink]
          unfold cutline at *
          grind)
        exact ⟨i, (y, _), congrArg (h.seam i).f (Prod.ext rfl e)⟩
      · rw [h.height_out k, side] at g
        split at g <;> linarith [g.1, g.2]
  level i y w := h.level i (y, w)

lemma center (i) (y : Band) : (h.seam i).f (y, 0) ∈ range (h.middle i).f :=
  ⟨(y, 0), congrArg (h.seam i).f (Prod.ext rfl (show shrink 0 = 0 from
    Subtype.ext (by change (0:ℝ)/4 = 0; norm_num)))⟩

lemma lower {x} (k : x ∈ range h.l.f) : h.height x < 0 := by
  by_cases w : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := w
    rw [h.mem_left_iff_neg] at k
    rw [height_in, cutline]
    grind
  rw [h.height_out w, side, ite_eq_left k]
  norm_num

lemma upper {x} (k : x ∈ range h.r.f) : 0 < h.height x := by
  by_cases w : x ∈ h.web
  · obtain ⟨i, p, rfl⟩ := w
    rw [h.mem_right_iff_pos] at k
    rw [height_in, cutline]
    grind
  rw [h.height_out w, side, ite_eq_right (disjoint_right.mp h.disjointImages k)]
  norm_num

end DiskSeams
end Holonomy

/-!
## `DiskSeams` on a punctured torus

Angles 0…1. Ideal triangles A (x<y) right, B left. Cyclic rotation (x,y)↦(y−x,−x) preserves
triangles. Seam 0 crosses the x wall at x=0, heading to A. Its rotates are seam 1 (y=0) and
seam 2 (diagonal).
-/

namespace Holonomy.AvoidedLevels
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology
open Real BandIntervals

abbrev torus := Circle × Circle

def puncturedTorus : TopologicalSpace.Opens torus := ⟨{(1, 1)}ᶜ, isOpen_compl_singleton⟩

abbrev orientedPuncturedTorus : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := smoothTorus.restrict puncturedTorus
  orientation := Manifold.Orientation.pullOrientation (SmoothStructure.localDiffeoAt_inclusion puncturedTorus) Manifold.Orientation.torusOrientation
  hausdorff := inferInstanceAs (T2Space puncturedTorus)
  secondCountable := inferInstanceAs (SecondCountableTopology puncturedTorus)

lemma positive_val :
    Manifold.Orientation.PreservesOrientation orientedPuncturedTorus.orientation
      Manifold.Orientation.torusOrientation (Subtype.val : puncturedTorus → torus) :=
  Manifold.Orientation.positive_pullOrientation ..

def circleParam (x : ℝ) := Circle.exp (2*π*x)

def torusCoords (x y : ℝ) : torus := (circleParam x, circleParam y)

lemma zero : circleParam 0 = 1 := by simp [circleParam]

lemma wave_periodic (x) : circleParam (1+x) = circleParam x := by
  rw [circleParam, show 2*π*(1+x) = 2*π*x + 2*π by ring, Circle.exp_add_two_pi]
  rfl

lemma wave_one : circleParam 1 = 1 := by simpa [zero] using wave_periodic 0

abbrev span := Ioo (0 : ℝ) 1

lemma wave_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation circleParam :=
  (Manifold.Orientation.positive_real (f := fun x => 2*π*x) (by fun_prop)
    fun _ => by simp; linarith [pi_pos]).comp Manifold.Orientation.positive_circ

lemma torusCoords_positive :
    Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.torusOrientation
    (fun z => torusCoords z.2 z.1) :=
  (Manifold.Orientation.positive_swap_tail_head ..).comp (wave_pos.leftProd wave_pos)

lemma short {x y} (e : circleParam x = circleParam y) (d : |x-y| < 1) : x = y := by
  rw [abs_lt] at d
  have p : 0 < 2*π := by positivity
  have q : |2*π*x - 2*π*y| < 2*π := by rw [abs_lt]; constructor <;> nlinarith [d.1,d.2]
  exact mul_left_cancel₀ p.ne' <| Circle.exp_injOn_Icc
    (a := min (2*π*x) (2*π*y)) (b := max (2*π*x) (2*π*y)) (by grind)
    ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩ e

lemma once : InjOn circleParam span :=
  fun _ x _ y e => short e (abs_lt.mpr (by
    constructor <;> linarith [x.1, x.2, y.1, y.2]))

lemma off {x} (hx : x ∈ span) : circleParam x ≠ 1 := by
  intro e
  have := short (e.trans zero.symm) (abs_lt.mpr (by constructor <;> linarith [hx.1, hx.2]))
  exact hx.1.ne' this

lemma param (z) : ∃ x ∈ Ico (0 : ℝ) 1, circleParam x = z := by
  let a := Complex.arg (z : ℂ)/(2*π)
  have p : 0 < 2*π := by positivity
  have l : -1 < a := (lt_div_iff₀ p).mpr (by linarith [Complex.neg_pi_lt_arg z])
  have u : a < 1 := (div_lt_iff₀ p).mpr (by linarith [Complex.arg_le_pi z])
  have e : circleParam a = z := by rw [circleParam,mul_div_cancel₀ _ p.ne',Circle.exp_arg]
  rcases lt_or_ge a 0 with h|h
  · exact ⟨1+a, by constructor <;> linarith, (wave_periodic _).trans e⟩
  · exact ⟨_, ⟨h, u⟩, e⟩

open scoped ContDiff _root_.Manifold

lemma core_mem (s) : core.f s ∈ span := (mem_core _).mp ⟨_, rfl⟩

structure SmoothStrip where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  smooth_lo : ContDiff ℝ ∞ lo
  smooth_hi : ContDiff ℝ ∞ hi
  dist (y) : y ∈ span → hi y - lo y ∈ Ioc (0 : ℝ) 1

namespace SmoothStrip
variable (P : SmoothStrip)

def x (y t : ℝ) := P.lo y + (P.hi y - P.lo y) * ((1+t)/2)

lemma x_inj {y} (hy : y ∈ span) : Injective (P.x y) := by
  intro u v e
  have k := mul_left_cancel₀ (P.dist _ hy).1.ne' (add_left_cancel e)
  linarith

lemma between (s w : Band) : P.x (core.f s) w.val ∈ Ioo (P.lo (core.f s)) (P.hi (core.f s)) := by
  unfold x
  constructor <;> nlinarith [(P.dist _ (core_mem s)).1, w.prop.1, w.prop.2]

lemma pos {y} (hy : y ∈ span) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (P.x y) :=
  Manifold.Orientation.positive_real (by unfold x; fun_prop) (by
    intro t
    unfold x
    simp [deriv_const_mul_field]
    linarith [(P.dist _ hy).1])

lemma mem_upperRegion {y} (hy : y ∈ span) (x) : torusCoords x y ∈ puncturedTorus :=
  fun h => off hy (congrArg Prod.snd h)

def disk : Manifold.Collars.OrientedEmbedding Disk orientedPuncturedTorus where
  f p := ⟨_, mem_upperRegion (core_mem p.1) (P.x (core.f p.1) p.2.val)⟩
  inj := by
    rintro ⟨s, w⟩ ⟨t, v⟩ e
    obtain rfl : s = t :=
      core.inj (once (core_mem s) (core_mem t) (congrArg (fun z => z.val.2) e))
    refine Prod.ext rfl (Subtype.ext (P.x_inj (core_mem s)
      (short (congrArg (fun z => z.val.1) e) ?_)))
    obtain ⟨h, k⟩ := P.between s w
    obtain ⟨l, m⟩ := P.between s v
    rw [abs_lt]
    constructor <;> linarith [(P.dist _ (core_mem s)).2]
  preservesOrientation := by
    let F (p : ℝ × ℝ) := P.x p.1 p.2
    have s :
        (Manifold.Orientation.realLine.prod Manifold.Orientation.realLine).atlas.SmoothMap
          Manifold.Orientation.realLine.atlas F := by
      have := P.smooth_lo
      have := P.smooth_hi
      change CMDiff ∞ F
      erw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (show ContDiff ℝ ∞ F by unfold F x; fun_prop).contMDiff
    apply positive_val.of_comp_left Subtype.val_injective
    exact Manifold.Orientation.positive_of fun p =>
      (((core.pos.prod Manifold.Orientation.positive_band_val).pointwise p).comp
        ((Manifold.Orientation.positiveAt_over_iff (Skein.FramedFamily.smoothAt_of_global s _)).mpr
          ((P.pos (core_mem _)).pointwise _))).comp (torusCoords_positive.pointwise _)

lemma mem (z) : z ∈ range P.disk.f ↔
    ∃ y ∈ span, ∃ x ∈ Ioo (P.lo y) (P.hi y), torusCoords x y = z.val := by
  constructor
  · rintro ⟨⟨s, w⟩, rfl⟩
    exact ⟨_, core_mem s, _, P.between s w, rfl⟩
  · rintro ⟨y, h, u, ⟨l, r⟩, e⟩
    obtain ⟨s, rfl⟩ := (mem_core y).mpr h
    have p := (P.dist _ h).1
    let t := ((u-P.lo (core.f s)) - (P.hi (core.f s)-u)) / (P.hi (core.f s) - P.lo (core.f s))
    have eq : P.x (core.f s) t = u := by
      unfold x t
      field_simp
      ring
    exact ⟨(s, ⟨t, (lt_div_iff₀ p).mpr (by linarith), (div_lt_iff₀ p).mpr (by linarith)⟩),
      Subtype.ext ((congrArg (torusCoords · (core.f s)) eq).trans e)⟩

end SmoothStrip

def A : SmoothStrip :=
  ⟨fun _ => 0, id, contDiff_const, contDiff_id,
    by rintro x ⟨h,k⟩; dsimp; exact ⟨by linarith,by linarith⟩⟩

def B : SmoothStrip :=
  ⟨id, fun _ => 1, contDiff_id, contDiff_const,
    by rintro x ⟨h,k⟩; dsimp; exact ⟨by linarith,by linarith⟩⟩

def width (y : ℝ) := y*(1-y)/8

lemma width_pos {y} (h : y ∈ span) : 0 < width y :=
  div_pos (mul_pos h.1 (sub_pos.mpr h.2)) (by norm_num)

lemma width_lt {y} (h : y ∈ span) : width y < y/4 ∧ width y < (1-y)/4 := by
  unfold width
  constructor <;> nlinarith [h.1, h.2]

def C : SmoothStrip :=
  ⟨(fun y => -width y), width, (by unfold width;fun_prop), (by unfold width; fun_prop), by
    intro y h
    constructor <;> linarith [h.2, width_pos h, (width_lt h).1]⟩

abbrev U := range A.disk.f

abbrev V := range B.disk.f

abbrev M := range C.disk.f

lemma upper {z} : z ∈ U ↔ ∃ x y, 0 < x ∧ x < y ∧ y < 1 ∧ torusCoords x y = z.val :=
  A.mem z |>.trans
  ⟨by rintro ⟨y,h,x,k,e⟩; exact ⟨x,y,k.1,k.2,h.2,e⟩,
   by rintro ⟨x,y,h,k,l,e⟩; exact ⟨y,⟨h.trans k,l⟩,x,⟨h,k⟩,e⟩⟩

lemma lower {z} : z ∈ V ↔ ∃ x y, 0 < y ∧ y < x ∧ x < 1 ∧ torusCoords x y = z.val :=
  B.mem z |>.trans
  ⟨by rintro ⟨y,h,x,k,e⟩; exact ⟨x,y,h.1,k.1,k.2,e⟩,
   by rintro ⟨x,y,h,k,l,e⟩; exact ⟨y,⟨h,k.trans l⟩,x,⟨k,l⟩,e⟩⟩

lemma disjoint_regions : Disjoint V U := by
  rw [disjoint_left]
  intro z h k
  obtain ⟨x, y, a, b, c, e⟩ := lower.mp h
  obtain ⟨s, t, d, f, g, m⟩ := upper.mp k
  have E := e.trans m.symm
  obtain rfl : x = s :=
    once ⟨a.trans b, c⟩ ⟨d, f.trans g⟩ (congrArg Prod.fst E)
  obtain rfl : y = t :=
    once ⟨a, b.trans c⟩ ⟨d.trans f, g⟩ (congrArg Prod.snd E)
  linarith

lemma seam_lr (p : Disk.X) :
    (C.disk.f p ∈ U ↔ 0 < p.2.val) ∧ (C.disk.f p ∈ V ↔ p.2.val < 0) := by
  let y := core.f p.1
  let x := C.x y p.2.val
  have hy := core_mem p.1
  have hp := width_pos hy
  change 0 < width y at hp
  have hx : x = width y * p.2.val := by dsimp [x,SmoothStrip.x,C]; ring
  have k : -width y < x ∧ x < width y := C.between ..
  obtain ⟨l, r⟩ := width_lt hy
  change width y < y/4 at l
  change width y < (1-y)/4 at r
  rcases lt_trichotomy 0 p.2.val with g|g|g
  · have xp : 0 < x := hx.symm ▸ mul_pos hp g
    have h := (upper (z := C.disk.f p)).mpr ⟨x, y, xp, by linarith [k.2], hy.2, rfl⟩
    exact ⟨iff_of_true h g, iff_of_false (disjoint_right.mp disjoint_regions h) g.not_gt⟩
  · have u : (C.disk.f p).val.1 = 1 := by
      change circleParam x = _
      rw [hx, ← g, mul_zero, zero]
    rw [← g, upper, lower]
    refine ⟨iff_of_false ?_ (lt_irrefl _), iff_of_false ?_ (lt_irrefl _)⟩
    · rintro ⟨s, t, a, b, c, e⟩
      exact off ⟨a, b.trans c⟩ ((congrArg Prod.fst e).trans u)
    · rintro ⟨s, t, a, b, c, e⟩
      exact off ⟨a.trans b, c⟩ ((congrArg Prod.fst e).trans u)
  · have xn : x < 0 := hx.symm ▸ mul_neg_of_pos_of_neg hp g
    have h := (lower (z := C.disk.f p)).mpr
      ⟨1+x, y, hy.1, by linarith [k.1], by linarith, Prod.ext (wave_periodic x) rfl⟩
    exact ⟨iff_of_false (disjoint_left.mp disjoint_regions h) g.not_gt, iff_of_true h g⟩

def perm (z : torus) : torus := (z.1⁻¹ * z.2, z.1⁻¹)

lemma perm_tri (z) : perm (perm (perm z)) = z := by ext <;> simp [perm]

lemma perm_torusCoords (x y) : perm (torusCoords x y) = torusCoords (y-x) (-x) := by
  unfold torusCoords perm circleParam
  simp [mul_sub, Circle.exp_sub, Circle.exp_neg, div_eq_mul_inv]
  exact mul_comm ..

lemma perm_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.torusOrientation
      Manifold.Orientation.torusOrientation perm := by
  have h := Manifold.Orientation.TorusMap.signed (-1) 1 (-1) 0 (by decide)
  simp [Manifold.Orientation.withSign] at h
  exact h

lemma perm_inj : Injective perm := LeftInverse.injective (g := perm ∘ perm) perm_tri

def spin : Manifold.Collars.OrientedEmbedding orientedPuncturedTorus orientedPuncturedTorus where
  f z := ⟨perm z.val, fun e => z.prop (perm_inj (e.trans (by simp [perm])))⟩
  inj _ _ e := Subtype.ext (perm_inj (congrArg Subtype.val e))
  preservesOrientation := positive_val.of_comp_left Subtype.val_injective (positive_val.comp perm_pos)

abbrev rot := spin.f

lemma rotate_thrice (z) : rot (rot (rot z)) = z := Subtype.ext (perm_tri _)

lemma cycle (W : Set orientedPuncturedTorus.X) (w : MapsTo rot W W) (z) :
    rot z ∈ W ↔ z ∈ W :=
  ⟨fun k => rotate_thrice z ▸ w (w k), fun k => w k⟩

lemma rotU (z) : rot z ∈ U ↔ z ∈ U := by
  refine cycle _ ?_ z
  intro p h
  obtain ⟨x, y, k, l, m, e⟩ := upper.mp h
  refine upper.mpr ⟨y-x, 1+(-x), by linarith, by linarith, by linarith, ?_⟩
  change _ = perm p.val
  rw [← e, perm_torusCoords]
  exact Prod.ext rfl (wave_periodic _)

lemma rotV (z) : rot z ∈ V ↔ z ∈ V := by
  refine cycle _ ?_ z
  intro p h
  obtain ⟨x, y, k, l, m, e⟩ := lower.mp h
  refine lower.mpr ⟨1+(y-x), 1+(-x), by linarith, by linarith, by linarith, ?_⟩
  change _ = perm p.val
  rw [← e, perm_torusCoords]
  exact Prod.ext (wave_periodic _) (wave_periodic _)

lemma separate {z} (h : z ∈ M) (g : rot z ∈ M) : False := by
  obtain ⟨y, hy, x, hx, e⟩ := (C.mem _).mp h
  obtain ⟨t, ht, s, hs, f⟩ := (C.mem _).mp g
  change _ = perm z.val at f
  rw [← e, perm_torusCoords] at f
  have a : circleParam s = circleParam (y-x) := congrArg Prod.fst f
  have b : circleParam t = circleParam (-x) := congrArg Prod.snd f
  change -width y < x ∧ x < width y at hx
  change -width t < s ∧ s < width t at hs
  obtain ⟨l, r⟩ := width_lt hy
  obtain ⟨i, j⟩ := width_lt ht
  obtain ⟨xl, xr⟩ := hx
  obtain ⟨sl, sr⟩ := hs
  obtain ⟨yl, yr⟩ := hy
  obtain ⟨tl, tr⟩ := ht
  rcases le_total x 0 with k|k
  · have := short b (abs_lt.mpr (by constructor <;> linarith))
    have := short a (abs_lt.mpr (by constructor <;> linarith))
    linarith
  · have := short (b.trans (wave_periodic _).symm) (abs_lt.mpr (by constructor <;> linarith))
    have := short a (abs_lt.mpr (by constructor <;> linarith))
    linarith

lemma strip {z} (h : z.val.1 = 1) : z ∈ M := by
  obtain ⟨y, ⟨yl, yr⟩, e⟩ := param z.val.2
  rcases yl.eq_or_lt with rfl|yl
  · exact (z.prop (Prod.ext h (e.symm.trans zero))).elim
  have k := width_pos ⟨yl, yr⟩
  exact (C.mem _).mpr ⟨y, ⟨yl, yr⟩, 0, ⟨neg_lt_zero.mpr k, k⟩, Prod.ext (zero.trans h.symm) e⟩

def stripDisk : Fin 3 → Manifold.Collars.OrientedEmbedding Disk orientedPuncturedTorus :=
  ![C.disk, C.disk.comp spin, (C.disk.comp spin).comp spin]

lemma at1 (z) : z ∈ range (stripDisk 1).f ↔ rot (rot z) ∈ M :=
  ⟨by
    rintro ⟨p, rfl⟩
    change rot (rot (rot _)) ∈ _
    rw [rotate_thrice]
    exact ⟨_, rfl⟩,
   by
    rintro ⟨p, e⟩
    exact ⟨p, (congrArg rot e).trans (rotate_thrice z)⟩⟩

lemma at2 (z) : z ∈ range (stripDisk 2).f ↔ rot z ∈ M :=
  ⟨by
    rintro ⟨p, rfl⟩
    change rot (rot (rot _)) ∈ _
    rw [rotate_thrice]
    exact ⟨_, rfl⟩,
   by
    rintro ⟨p, e⟩
    exact ⟨p, (congrArg (rot ∘ rot) e).trans (rotate_thrice z)⟩⟩

lemma bandIntervals (z) : z ∈ V ∨ z ∈ U ∨ ∃ i, z ∈ range (stripDisk i).f := by
  obtain ⟨x, ⟨xl, xr⟩, e⟩ := param z.val.1
  obtain ⟨y, ⟨yl, yr⟩, f⟩ := param z.val.2
  rcases xl.eq_or_lt with rfl|xl
  · exact Or.inr (Or.inr ⟨0, strip (e.symm.trans zero)⟩)
  rcases yl.eq_or_lt with rfl|yl
  · refine Or.inr (Or.inr ⟨1, (at1 _).mpr (strip ?_)⟩)
    change (z.val.1⁻¹ * z.val.2)⁻¹ * z.val.1⁻¹ = 1
    rw [← f, zero, mul_one, inv_mul_cancel]
  rcases lt_trichotomy x y with k|rfl|k
  · exact Or.inr (Or.inl (upper.mpr ⟨x, y, xl, k, yr, Prod.ext e f⟩))
  · refine Or.inr (Or.inr ⟨2, (at2 _).mpr (strip ?_)⟩)
    change z.val.1⁻¹ * z.val.2 = 1
    rw [← f, ← e, inv_mul_cancel]
  · exact Or.inl (lower.mpr ⟨x, y, yl, k, xr, Prod.ext e f⟩)

lemma cut : Pairwise fun i j => Disjoint (range (stripDisk i).f) (range (stripDisk j).f) := by
  have a : Disjoint (range (stripDisk 0).f) (range (stripDisk 2).f) :=
    disjoint_left.mpr fun _ h k => separate h ((at2 _).mp k)
  have b : Disjoint (range (stripDisk 2).f) (range (stripDisk 1).f) :=
    disjoint_left.mpr fun _ h k => separate ((at2 _).mp h) ((at1 _).mp k)
  have c : Disjoint (range (stripDisk 1).f) (range (stripDisk 0).f) :=
    disjoint_left.mpr fun z h k => separate ((at1 _).mp h) (by rw [rotate_thrice]; exact k)
  intro i j e
  fin_cases i <;> fin_cases j <;> first | exact (e rfl).elim | assumption | symm; assumption

def half : Set Disk.X := {p | |p.2.val| ≤ 1/2}

lemma closed_image : IsClosed (C.disk.f '' half) := by
  let F (p : ℝ × ℝ) := torusCoords (C.x p.1 p.2) p.1
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (-(1/2 : ℝ)) (1/2)
  have c : Continuous F := by unfold F SmoothStrip.x C width torusCoords circleParam; fun_prop
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have e : C.disk.f '' half = Subtype.val ⁻¹' (F '' K) := by
    ext z
    constructor
    · rintro ⟨⟨s, t⟩, h, rfl⟩
      exact ⟨(core.f s, t.val), ⟨Ioo_subset_Icc_self (core_mem s), abs_le.mp h⟩, rfl⟩
    rintro ⟨⟨y, t⟩, ⟨⟨l, r⟩, ⟨a, b⟩⟩, eq⟩
    change 0 ≤ y at l
    change y ≤ 1 at r
    rcases l.eq_or_lt with rfl|l
    · exact (z.prop (eq.symm.trans (by simp [F, SmoothStrip.x, C, width, torusCoords, zero]))).elim
    rcases r.eq_or_lt with rfl|r
    · exact (z.prop (eq.symm.trans
            (by simp [F, SmoothStrip.x, C, width, torusCoords, zero, wave_one]))).elim
    obtain ⟨s, rfl⟩ := (mem_core _).mpr ⟨l, r⟩
    change _ ≤ t at a
    change t ≤ _ at b
    exact ⟨(s, ⟨t, by constructor <;> linarith⟩), abs_le.mpr ⟨a, b⟩, Subtype.ext eq⟩
  rw [e]
  exact (hK.image c).isClosed.preimage continuous_subtype_val

lemma spun (p : Manifold.Collars.OrientedEmbedding Disk orientedPuncturedTorus)
    (h : IsClosed (p.f '' half)) :
    IsClosed ((p.comp spin).f '' half) := by
  let e : orientedPuncturedTorus.X ≃ₜ orientedPuncturedTorus.X :=
    ⟨⟨rot, rot ∘ rot, rotate_thrice, rotate_thrice⟩, spin.embedding.continuous,
      spin.embedding.continuous.comp spin.embedding.continuous⟩
  change IsClosed ((e ∘ p.f) '' half)
  rw [image_comp]
  exact e.isClosedMap _ h

def diskSeams : DiskSeams orientedPuncturedTorus 3 where
  l := B.disk
  r := A.disk
  seam := stripDisk
  disjointImages := disjoint_regions
  cut := cut
  mem_left_iff_neg i p := by
    fin_cases i
    · exact (seam_lr p).2
    · exact (rotV _).trans (seam_lr p).2
    · exact (rotV _).trans ((rotV _).trans (seam_lr p).2)
  mem_right_iff_pos i p := by
    fin_cases i
    · exact (seam_lr p).1
    · exact (rotU _).trans (seam_lr p).1
    · exact (rotU _).trans ((rotU _).trans (seam_lr p).1)
  bandIntervals := bandIntervals
  safe i := by
    fin_cases i
    · exact closed_image
    · exact spun _ closed_image
    · exact spun _ (spun _ closed_image)

def heightDecomposition := diskSeams.heightDecomposition (by decide)

def center (i) := (diskSeams.seam i).f (0, 0)

lemma center_mem (i) : center i ∈ range (heightDecomposition.middle i).f :=
  diskSeams.center i 0

lemma center0 : (center 0).val = torusCoords 0 (1/2) := by
  change torusCoords (C.x ((1+0)/2) 0) ((1+0)/2) = _
  norm_num [C, SmoothStrip.x, width]

lemma center1 : (center 1).val = torusCoords (1/2) 0 := by
  change perm (center 0).val = _
  rw [center0, perm_torusCoords]
  norm_num

lemma center2 : (center 2).val = torusCoords (1/2) (1/2) := by
  change perm (center 1).val = _
  rw [center1, perm_torusCoords]
  have w : circleParam (-(1/2)) = circleParam (1/2) := by rw [← wave_periodic (-(1/2))]; norm_num
  rw [zero_sub]; exact Prod.ext w w

end Holonomy.AvoidedLevels

end

end OAI.Geometry.ExoticSphere
