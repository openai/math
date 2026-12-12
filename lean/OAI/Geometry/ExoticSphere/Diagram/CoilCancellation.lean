import OAI.Geometry.ExoticSphere.Diagram.OverlapColors
import OAI.Geometry.ExoticSphere.Diagram.TubePlacement

/-!
Colorings along the crossing and exterior strands isolate an extra circle. Cancellation in the
surrounding tube finishes the planar reversal calculation.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType Disk.Matching

namespace StopColoringData
open ResolutionColors

abbrev rays : Set Solid := {p | |axisCoord p| ∈ Icc (1/100) (4/5) ∧ ∃ j ∈ twins, j.On p}

abbrev coloringData (q : Bool) (K : Set Solid) : ColoringData Unit where
  support := K ∪ rays
  endpoints e := strandsAtX (resolutionLaws q) (innerBox.axialPointX e)
  localEndpoints _ s := strandsAtX twins (markingBox.axialPointX s)
  label _ := markedMatching .capCup

lemma axialPoint (e) : markingBox.axialPointX e ∈ axialInterval e (1/100) (4/5) := by
  cases e <;> norm_num [markingBox, axialInterval, intervalX, AxialBox.axialPointX]

lemma axialPoint_east (e) : east (markingBox.axialPointX e) = e :=
  (intervalX_interval (by norm_num) (StopColoringData.axialPoint e)).1

variable {q : Bool} {K : Set Solid}

lemma entry (e j) (i : j ∈ twins) :
    MapsTo j.atX (axialInterval e (1/100) (4/5)) (coloringData q K).support :=
  fun _ m => .inr ⟨(intervalX_interval (by norm_num) m).2, j, i, rfl⟩

abbrev Tight (K : Set Solid) := ∀ p ∈ K, -(13/25) < p.1.2

lemma dye_base (a : ColorPair q) {p : Solid} (n : -(13/25) < p.1.2) :
    colorAt a p = base a.1 (east (axisCoord p)) := ite_eq_right n.not_gt

lemma right (t : Tight K) (pg : ComponentsSeparate q K) (a : ColorPair q) :
    (coloringData q K).Color (colorAt a) (fun _ => a.2) := by
  refine ⟨?_, fun _ e => twins_read a (axialPoint_east e)⟩
  rintro p (m|⟨⟨l,_⟩,j,_,u⟩)
  · have ev : ∀ᶠ z in 𝓝 p, -(13/25) < z.1.2 :=
      (show Continuous (fun z : Solid => z.1.2) by fun_prop).continuousAt.eventually
        (eventually_gt_nhds (t _ m))
    apply ContinuousAt.continuousWithinAt
    cases q
    · exact (continuousAt_const (y := base a.1 false)).congr
        (ev.mono (fun _ h => (dye_base a h).symm))
    have ne : axisCoord p ≠ 0 := pg.1 p m
    refine (continuousAt_const (y := base a.1 (east (axisCoord p)))).congr ?_
    filter_upwards [ev,east_germ ne] with z n e using by rw [dye_base a n,e]
  exact (ResolutionColors.ct a j u (abs_pos.mp (lt_of_lt_of_le (by norm_num) l))).continuousWithinAt

lemma exists_boundary_color {f : Solid → Bool} (ct : ContinuousOn f K)
    (pg : ComponentsSeparate q K) :
    ∃ b : ResolutionColors.Base q, ∀ p ∈ K, base b (east (axisCoord p)) = f p := by
  have pick {s} (i : s ⊆ K) (pr : IsPreconnected s) :
      ∃ c, ∀ p ∈ s, c = f p := by
    rcases s.eq_empty_or_nonempty with rfl|⟨p,m⟩
    · exact ⟨false, by simp⟩
    exact ⟨_, fun _ n => pr.constant (ct.mono i) m n⟩
  cases q
  · exact pick Subset.rfl pg
  obtain ⟨a, l⟩ := pick (sep_subset ..) (pg.2 false)
  obtain ⟨b, r⟩ := pick (sep_subset ..) (pg.2 true)
  refine ⟨(a, b), fun p m => ?_⟩
  have s : side (east (axisCoord p)) p := by
    rw [side_iff, intervalX_east]
    exact abs_pos.mpr (pg.1 p m)
  revert s
  cases east (axisCoord p)
  · exact fun s => l p ⟨m, s⟩
  exact fun s => r p ⟨m, s⟩

def matchResolution (t : Tight K) (pg : ComponentsSeparate q K) :
    (coloringData q K).MatchesTarget (resolutionColoring q) where
  markingEquiv := ⟨fun _ => (), fun _ => ⟨(), ()⟩, fun _ => rfl, fun _ => rfl⟩
  globalColor := colorAt
  localColors a _ := a.2
  fine := fine q
  right := right t pg
  lips := lips
  marks _ _ := rfl
  surj {f c} h := by
    obtain ⟨b, s⟩ := exists_boundary_color (h.ct.mono subset_union_left) pg
    let a : ColorPair q := (b, c ())
    refine ⟨a, ?_, fun _ => rfl⟩
    rintro p (m|⟨x,j,i,u⟩)
    · exact (dye_base a (t _ m)).trans (s p m)
    have d : axisCoord p ∈ axialInterval (east (axisCoord p)) (1/100) (4/5) := by
      change intervalX _ _ ∈ Icc _ _
      rw [intervalX_east]; exact x
    rw [u]
    refine readX_congr.mp ?_ j i
    rw [twins_read a rfl, readX_same h.ct (intervalX_pr _ _ _) (entry _) d
        (StopColoringData.axialPoint _)]
    exact (h.seal_eq () _).symm

lemma seals (e) :
    strandsAtX twins (markingBox.axialPointX e) = LocalCrossings.endpoints markingBox
      Disk.CouponChart.doubleEnds e := by
  have k (m : Fin 2) :
      markingBox.place (Disk.CouponChart.doubleBoundary.endpoint e m) = (twins.get m).atX (markingBox.axialPointX e) := by
    change markingBox.place ((_, Disk.CouponChart.strandY m), 0) = _
    fin_cases m <;>
      norm_num [markingBox, Disk.CouponChart.strandY, twins, atX, y, AxialBox.axialPointX, AxialBox.place]
  rw [show LocalCrossings.endpoints markingBox Disk.CouponChart.doubleEnds e =
    List.ofFn fun m : Fin 2 => markingBox.place (Disk.CouponChart.doubleBoundary.endpoint e m) by cases e <;> rfl,funext k]
  rfl

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o}
variable {s : ExteriorSupport d q} (r : ReversedPatch s)

lemma tight : Tight r.restrictedSupport := by
  rintro p ⟨m, k⟩
  have h : |p.1.2| ≤ 1/2 :=
    le_trans (show |p.1.2| ≤ ‖normalCoords p‖ from PiLp.norm_apply_le (normalCoords p) 0)
      (r.narrow (innerBox_within_outerBox m) k)
  linarith [(abs_le.mp h).1]

lemma crossingArcs_free {p} (m : p ∈ r.restrictedSupport) : p ∉ markingBox.interior := by
  intro k
  have s := PiLp.norm_apply_le (normalCoords p - horizontalNormal (-(11/20))) 0
  have a : |p.1.2 - -(11/20)| < 1/100 := s.trans_lt k.2
  linarith [(abs_lt.mp a).2, tight r p m]

lemma depicts_raw (p) :
    p ∈ innerBox.body ∧ (∀ _ : Unit, p ∉ markingBox.interior) ∧ p ∈
      TangleCategory.support (d.chart.read r.correctedFrame) ↔
    p ∈ (coloringData q r.restrictedSupport).support := by
  have G : p ∈ innerBox.body ↔ |axisCoord p| ≤ 4/5 ∧ AxialBox.dist 0 p ≤ 4/5 :=
    by simp [AxialBox.body,innerBox]
  have S : p ∈ markingBox.interior ↔ |axisCoord p| < 1/100 ∧ AxialBox.dist (-(11/20)) p < 1/100 :=
    by simp [AxialBox.interior,markingBox]
  constructor
  · rintro ⟨m, n, k⟩
    rcases (r.proof_supp (innerBox_within_outerBox m)).mp k with ⟨j,i,u⟩|a
    · refine .inr ⟨⟨not_lt.mp fun h => n () (S.mpr ⟨h, ?_⟩), (G.mp m).1⟩, j, i, u⟩
      rw [u, atX, AxialBox.dist_point]
      simp [twins] at i
      rcases i with rfl|rfl <;> norm_num [y]
    exact .inl ⟨m, a⟩
  rintro (k|⟨x,j,i,u⟩)
  · exact ⟨k.1, fun _ => crossingArcs_free r k, (r.proof_supp (innerBox_within_outerBox k.1)).mpr
        (.inr k.2)⟩
  have m : p ∈ innerBox.body := by
    refine G.mpr ⟨x.2, ?_⟩
    rw [u, atX, AxialBox.dist_point, sub_zero]; exact j.abs_y.le.trans (by norm_num)
  exact ⟨m, fun _ h => x.1.not_gt (S.mp h).1, (r.proof_supp (innerBox_within_outerBox m)).mpr
      (.inl ⟨j, i, u⟩)⟩

variable [T2Space M.X]

lemma depicts :
    (coloringData q r.restrictedSupport).Depicts (E := fun _ => markingBox) r.markingCase where
  support x := (BoxChart.skin (E := fun _ => markingBox) r.markingCase x).trans (depicts_raw r _)
  endpoints := (inner_ordered q).seals
  localEndpoints _ := seals

lemma aligns (pg : r.ComponentsSeparate) :
    EquivalentMatching (plug r.markingCase (fun _ => markedMatching .capCup))
      (markedMatching (resolutionColoring q)) :=
  .same (ColoringData.same (matchResolution (tight r) pg) (depicts r))

end StopColoringData
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType Disk.Matching

namespace GraphTubeColoringData
open ReversedPatch

abbrev trunk : Set ℝ := Icc (18/25) (82/25)

def wings : Bool → Set ℝ
  | true => Icc (3/5) (17/25)
  | false => Icc (83/25) (17/5)

lemma axialPoint_trunk (e) : (longEndBox e).axialPointX e ∈ trunk := by
  cases e <;> norm_num [longEndBox, endBox, trunk, AxialBox.axialPointX]

lemma endpoint_in_outer_interval (e) : (longEndBox e).axialPointX (!e) ∈ wings e := by
  cases e <;> norm_num [longEndBox, endBox, wings, AxialBox.axialPointX]

def clear : Set ℝ := {x | |x-2| ≤ 7/5 ∧ ∀ e, ¬|x-(longEndBox e).axialCenter| < 1/50}

lemma trunk_clear {x} (m : x ∈ trunk) : x ∈ clear ∧ inLongBox x = true := by
  obtain ⟨l, r⟩ := m
  refine ⟨⟨abs_le.mpr (by constructor <;> linarith), ?_⟩, decide_eq_true ?_⟩
  · intro e h
    cases e <;> simp only [longEndBox, Bool.false_eq_true,↓reduceIte, abs_lt] at h <;> linarith
  rw [abs_le]; constructor <;> linarith

lemma outer_interval_free {e x} (m : x ∈ wings e) : x ∈ clear ∧ inLongBox x = false := by
  have K : x ∈ Icc (3/5) (17/25) ∨ x ∈ Icc (83/25) (17/5) := by
    cases e
    · exact Or.inr m
    exact Or.inl m
  rw [mem_Icc, mem_Icc] at K
  refine ⟨⟨abs_le.mpr (by rcases K with k|k <;> constructor <;> linarith),?_⟩,decide_eq_false ?_⟩
  · intro b h
    cases b <;> simp only [longEndBox,Bool.false_eq_true,↓reduceIte,abs_lt] at h <;> rcases K with k|k <;> linarith
  rw [abs_le]; rcases K with k|k <;> intro <;> linarith

lemma clear_cases {x} (m : x ∈ clear) : x ∈ trunk ∨ ∃ e, x ∈ wings e := by
  have ⟨l, r⟩ := abs_le.mp m.1
  rcases le_abs.mp (not_lt.mp (show ¬ |x-7/10| < _ from m.2 true)) with h|h
  · rcases le_abs.mp (not_lt.mp (show ¬ |x-33/10| < _ from m.2 false)) with g|g
    · exact Or.inr ⟨false, by rw [wings]; constructor <;> linarith⟩
    · exact Or.inl (by constructor <;> linarith)
  exact Or.inr ⟨true, by rw [wings]; constructor <;> linarith⟩

abbrev coloringData : ColoringData Bool where
  support := {p | axisCoord p ∈ clear ∧ ∃ j ∈ lowerStrands (inLongBox (axisCoord p)), j.On p}
  endpoints e := strandsAtX (lowerStrands false) (longBox.axialPointX e)
  localEndpoints e s := strandsAtX (lowerStrands (wide e s)) ((longEndBox e).axialPointX s)
  label e := markedMatching (endColoring e)

lemma raw_entry {x} (m : x ∈ clear) {j} (i : j ∈ lowerStrands (inLongBox x)) :
    j.atX x ∈ coloringData.support := ⟨m, j, i, rfl⟩

section
variable {f : Solid → Bool} {c : Bool → Bool × Bool} (h : coloringData.Color f c)
include h

lemma color (e s) :
    readX f (lowerStrands (wide e s)) ((longEndBox e).axialPointX s) = edges (wide e s) (c e).1
      (c e).2 :=
  (h.seal_eq e s).trans (boundaryColor_endColoring e (c e) s)

lemma full (e) {x} (m : x ∈ trunk) :
    readX f (lowerStrands true) x = edges true (c e).1 (c e).2 := by
  have t := color h e e
  rw [wide_right] at t
  rw [← t]
  exact readX_same h.ct isPreconnected_Icc
    (fun _ i _ n => raw_entry (trunk_clear n).1 (by rw [(trunk_clear n).2]; exact i)) m (axialPoint_trunk e)

lemma match_spots (e) : c false = c e := by
  have k := (full h false (axialPoint_trunk false)).symm.trans (full h e (axialPoint_trunk false))
  simp [edges] at k
  exact Prod.ext k.2 k.1

lemma read {x} (m : x ∈ clear) :
    readX f (lowerStrands (inLongBox x)) x = edges (inLongBox x) (c false).1 (c false).2 := by
  rcases clear_cases m with k|⟨e,k⟩
  · rw [(trunk_clear k).2]; exact full h false k
  have t := color h e (!e)
  rw [wide_left] at t
  rw [(outer_interval_free k).2, match_spots h e, ← t]
  exact readX_same h.ct (by cases e <;> exact isPreconnected_Icc)
    (fun _ i _ n => raw_entry (outer_interval_free n).1 (by rw [(outer_interval_free n).2]; exact i)) k (endpoint_in_outer_interval e)

lemma eq : EqOn (chooseColor (c false)) f coloringData.support := by
  rintro p ⟨m, j, i, e⟩
  rw [e]
  exact readX_congr.mp ((chooseColor_lowerStrands ..).trans (read h m).symm) j i

end

def circleResolution : coloringData.MatchesTarget unmarkedThroughColoring.addCircle where
  markingEquiv := ⟨fun _ => none, fun _ => ⟨false, ()⟩,
    by rintro ⟨(_|_),i⟩; rfl; exact Empty.elim i,
    by rintro (_|i); rfl; exact Empty.elim i⟩
  globalColor := chooseColor
  localColors x _ := x
  fine := fun _ _ l m => Prod.ext (List.cons.inj (l false)).1 (m none)
  right x :=
    ⟨fun _ ⟨_, j, _, e⟩ => (chooseColor_ct x j e).continuousWithinAt,
      fun i s => (chooseColor_lowerStrands ..).trans (boundaryColor_endColoring i x s).symm⟩
  lips _ e := by cases e <;> exact chooseColor_lowerStrands ..
  marks := by
    rintro x ⟨(_|_),i⟩
    · rfl
    exact Empty.elim i
  surj h := ⟨_, eq h, match_spots h⟩

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o}
variable [T2Space M.X] {q : Bool} {s : ExteriorSupport d q} {r : ReversedPatch s} {w : Frame M}
  (z : FilledResolution r w)

include z
omit [T2Space M.X] in
lemma depicts_raw (p) :
    p ∈ longBox.body ∧ (∀ e, p ∉ (longEndBox e).interior) ∧ p ∈ TangleCategory.support (d.lanes.read w) ↔
    p ∈ coloringData.support := by
  have type (m : p ∈ longBox.body) (n : ∀ e, p ∉ (longEndBox e).interior) :
      MatchesStrandsAt (d.lanes.read w) (lowerStrands (inLongBox (axisCoord p))) p :=
    z.strands_in_longChart (longBox_within_outerLongBox m) n
  have short {j} (i : j ∈ lowerStrands (inLongBox (axisCoord p))) (o : j.On p) :
      AxialBox.dist (-(1/2)) p < 3/50 := by
    rw [o, atX, AxialBox.dist_point]; exact lowerStrands_short i
  constructor
  · rintro ⟨m, n, s⟩
    obtain ⟨j, i, o⟩ := (type m n).present.mp s
    exact ⟨⟨m.1, fun e x => n e ⟨x, (short i o).trans (by norm_num [longEndBox, endBox])⟩⟩, j, i, o⟩
  rintro ⟨k, j, i, o⟩
  have m : p ∈ longBox.body := ⟨k.1, (short i o).le.trans (by norm_num [longBox])⟩
  have n : ∀ e, p ∉ (longEndBox e).interior := fun e h => k.2 e h.1
  exact ⟨m, n, (type m n).present.mpr ⟨j, i, o⟩⟩

lemma depicts : coloringData.Depicts (E := longEndBox) z.long where
  support x := (BoxChart.skin z.long x).trans (depicts_raw z _)
  endpoints := long_ordered.seals
  localEndpoints e s := lowerStrands_endpoints e s rfl rfl

lemma fold :
    EquivalentMatching (plug z.long (fun e => markedMatching (endColoring e)))
      (markedMatching unmarkedThroughColoring) :=
  (EquivalentMatching.same (ColoringData.same circleResolution (depicts z))).trans
    (EquivalentMatching.addCircle (markedMatching unmarkedThroughColoring)).symm

end GraphTubeColoringData
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.Matching

lemma equivalent_through {m : Boundary} {w : BarrelFrame} (k : Disk.Barrel.Tangle (.through m) w)
    (skin : ∀ p ∈ barrel, p ∈ TangleCategory.support w ↔ p ∈ TangleCategory.support m.line) :
    k.matching.Similar (.through m.n) := by
  let eval (a : LocallyConstantColor k.support) (i) := a.color (m.endpoint false i)
  let row i (x : ℝ) : Solid := ((x, m.y i), 0)
  have read (a : LocallyConstantColor k.support) (i) (x : ℝ) (h : x ∈ Icc (-1) 1) :
      a.color (row i x) = eval a i := by
    have ct : ContinuousOn (a.color ∘ row i) (Icc (-1) 1) := by
      refine a.continuousOn.comp (by unfold row; fun_prop) ?_
      intro y b
      have B : row i y ∈ barrel := ⟨abs_le.mpr b, (m.endpoint_rim false i).1.2⟩
      exact ⟨B, (skin _ B).mpr ((m.line_iff _).mpr ⟨i, rfl, rfl⟩)⟩
    exact isPreconnected_Icc.constant ct h (left_mem_Icc.mpr (by norm_num))
  have rows {p} (s : p ∈ k.support) :
      ∃ i x, x ∈ Icc (-1) 1 ∧ p = row i x :=
    let ⟨i, y, z⟩ := (m.line_iff _).mp ((skin p s.1).mp s.2)
    ⟨i, _, abs_le.mp s.1.1, Prod.ext (Prod.ext rfl y) z⟩

  have inj : Injective eval := by
    intro a b e
    apply LocallyConstantColor.ext
    intro p s
    obtain ⟨i, x, h, rfl⟩ := rows s
    rw [read a i x h, read b i x h, e]

  have surj : Surjective eval := by
    intro v
    let coord (p : Solid) := p.1.2
    have ct : ContinuousOn (Function.extend m.y v (fun _ => false) ∘ coord) k.support := by
      refine ((finite_range m.y).continuousOn _).comp (by unfold coord; fun_prop) ?_
      intro p s
      obtain ⟨i, x, _, rfl⟩ := rows s
      exact ⟨i, rfl⟩
    exact ⟨LocallyConstantColor.make ct, funext fun i =>
      (LocallyConstantColor.make_eq ct (k.endpoint_support false i)).trans (m.y_strict.injective.extend_apply ..)⟩
  exact ⟨⟨Equiv.ofBijective eval ⟨inj, surj⟩, fun _ => rfl,
    fun a => congrArg List.ofFn (funext fun i =>
      (read a i 1 (right_mem_Icc.mpr (by norm_num))).symm),fun i => i.elim⟩⟩

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType Disk.Matching

variable {M : OpenManifold 3} {o : Orientation.Field M}

lemma unmarkedThroughColoring_sim : (Coloring.through 1).Similar unmarkedThroughColoring := by
  let e : (Fin 1 → Bool) ≃ Bool :=
    ⟨fun f => f 0, fun x _ => x, fun _ => funext (by intro i; fin_cases i; rfl),
      fun _ => rfl⟩
  exact ⟨⟨e, fun _ => rfl, fun _ => rfl, fun i => i.elim⟩⟩

lemma bar_calc {R B : AxialBox} {m : BoxChart o R} {i : R.Within B} {q w}
    (h : OrderedStrands B (lanes q true))
    (k : Disk.Barrel.Tangle (.through h.mouth) ((m.band i).read w))
    (t : ∀ p ∈ B.body, MatchesStrandsAt (m.read w) (lanes q true) p) :
    EquivalentMatching (markedMatching k.matching) (markedMatching (bar q)) := by
  have g := equivalent_through k fun p a =>
    (m.trace_supp _ _ a).trans
      ((t _ ((B.place_body p).mpr a)).present.trans (h.line_supp p).symm)
  refine .same ⟨.refl _, g.trans ?_⟩
  cases q
  · exact unmarkedThroughColoring_sim
  exact Coloring.band_through.symm

variable [T2Space M.X] {d : AttachedChart o} {q : Bool}

lemma resolution_laws (s : ExteriorSupport d q) : ResolutionLaws s where
  exteriorSupport := bar_calc (middle_ordered q) s.d_jig fun _ m => s.type_originalFrame (middleBox_within_outerBox m)
  fold _ _ z :=
    (GraphTubeColoringData.fold z).trans (bar_calc long_ordered s.l_jig (fun _ m => s.longChart_originalFrame (longBox_within_outerLongBox m))).symm
  align r _ z k := (StopColoringData.aligns r k).trans (CuspColoringData.aligns z).symm

lemma plain_componentsSeparate (s : ExteriorSupport d false) :
    s.unchangedFrame.ComponentsSeparate := by
  have : s.unchangedFrame.restrictedSupport = (low false).atX '' Icc (-(4/5)) (4/5) := by
    have G (p) : p ∈ innerBox.body ↔ |axisCoord p| ≤ 4/5 ∧ AxialBox.dist 0 p ≤ 4/5 :=
      by simp [AxialBox.body,innerBox]
    apply Subset.antisymm
    · rintro p ⟨m, k⟩
      obtain ⟨j, i, u⟩ := (s.type_strandFrame false (innerBox_within_outerBox m)).present.mp k
      obtain rfl := List.mem_singleton.mp i
      exact ⟨_, abs_le.mp ((G p).mp m).1, u.symm⟩
    rintro _ ⟨x, b, rfl⟩
    have m : (low false).atX x ∈ innerBox.body := by
      refine (G _).mpr ⟨abs_le.mpr b, ?_⟩
      rw [atX, AxialBox.dist_point]; norm_num [y]
    exact ⟨m, (s.type_strandFrame false (innerBox_within_outerBox m)).present.mpr ⟨low false,
          List.mem_cons_self, rfl⟩⟩
  change IsPreconnected s.unchangedFrame.restrictedSupport
  rw [this]
  exact isPreconnected_Icc.image _ (low false).ct.continuousOn

/-- Closed reversal in model coordinates. -/
lemma plain_return (F : Realizability) (s : ExteriorSupport d false) :
    GradedRelation o s.unchangedFrame.correctedDiagram s.initial 0 := by
  have k := resolution_laws s
  simpa only [sub_self] using GradedRelation.meet
    (ResolutionLaws.second F k (plain_componentsSeparate s)) k.first (.refl _)

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType

variable {M : OpenManifold 3} {o : Orientation.Field M}

namespace CoilEmbedding
variable (t : CoilEmbedding o)

lemma coil_eq {v} (hv : ‖v‖ < 1) {w s} (h : ParallelFraming t.f v s w) :
    w = t.orientedFrame v s := by
  have g := t.coilAt hv s
  funext x
  by_cases m : x ∈ TangleCategory.support w
  · rw [h.support] at m
    obtain ⟨z, rfl⟩ := m
    apply DFunLike.ext
    intro p
    obtain ⟨u, rfl⟩ := (t.localDiffeomorph (z := (z, v)) hv).bij.2 p
    change pullFrame SolidTorusChart t.f w (z, v) u = pullFrame SolidTorusChart t.f
      (t.orientedFrame v s) (z, v) u
    ext i; fin_cases i
    · exact (h.first z u).trans (g.first z u).symm
    · exact (h.second z u).trans (g.second z u).symm
  rw [zero_of_off m]
  exact (zero_of_off (by rw [g.support, ← h.support]; exact m)).symm

abbrev shrinkRadius : ℝ := 1/100

abbrev fiberContraction := scaleNormal (fun _ => shrinkRadius)

lemma shrinkRadius_pos : 0 < shrinkRadius := by unfold shrinkRadius; norm_num

lemma fiberContraction_preservesOrientation :
    Manifold.Orientation.PreservesOrientation solidTorusWindingNumber solidTorusWindingNumber
      fiberContraction :=
  scaleNormal_pos (fun _ => shrinkRadius_pos) (fun _ => smoothAt_const _)

lemma fiberContraction_injective : Injective fiberContraction :=
  (scaleNormal_left (fun _ => shrinkRadius_pos)).injective

lemma norm_shrinkRadius_smul_lt_one {v : Skein.Euclidean 2} (hv : ‖v‖ < 100) : ‖shrinkRadius • v‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg shrinkRadius_pos.le]
  unfold shrinkRadius; linarith

lemma fiberContraction_mapsTo : MapsTo fiberContraction coilBore coilBore :=
  fun z m => norm_shrinkRadius_smul_lt_one ((show ‖z.2‖ < 1 from m).trans (by norm_num : (1 : ℝ) < 100))

abbrev shrink : CoilEmbedding o :=
  ⟨t.f ∘ fiberContraction,
   fun m => (fiberContraction_preservesOrientation.pointwise _).comp (t.pos (fiberContraction_mapsTo m)),
   t.inj.comp fiberContraction_injective.injOn fiberContraction_mapsTo⟩

lemma shrink_orientedFrame {v : Skein.Euclidean 2} (hv : ‖v‖ < 1) (s) :
    t.orientedFrame (shrinkRadius • v) s 100 = t.shrink.orientedFrame v s := by
  apply coil_eq _ hv
  have b (z u) :
      pullFrame SolidTorusChart t.shrink.f (t.orientedFrame (shrinkRadius • v) s 100) (z, v) u =
        if s then u.2 else flipUnit u.2 := by
    have k : fiberContraction (z, v) ∈ coilBore := fiberContraction_mapsTo hv
    erw [← (LocalDiffeoAt.smoothAt (fiberContraction_preservesOrientation.regular (z, v))).pullFrame_comp
        (t.localDiffeomorph k).smoothAt]
    change pullFrame SolidTorusChart t.f _ (fiberContraction (z, v))
      (derivAt SolidTorusChart SolidTorusChart fiberContraction _ _) = _
    erw [t.orientedFrame_back _ _ k, scaleNormal_const]
    simp [shrinkRadius, smul_smul]
  exact ⟨t.supp_orientedFrame (by norm_num) (norm_shrinkRadius_smul_lt_one (hv.trans (by norm_num))) s,
    fun z u => by rw [b]; split; rfl; exact flip_fst _,
    fun z u => by rw [b]; split; rfl; exact flip_snd _⟩

lemma fiberContraction_toCoil_mem {p} (m : p ∈ outerBox.interior) :
    fiberContraction (toCoil false p) ∈ coilBore := by
  apply norm_shrinkRadius_smul_lt_one
  have l := AxialBox.dist_tri (rowHeight false) 0 p
  rw [dist_gauge, AxialBox.dist_zero, zero_sub, abs_neg, abs_row] at l
  change ‖gauge false p‖ < 100
  linarith [((mem_outerBoxInterior p).mp m).2]

lemma toCoil_inj : InjOn (toCoil false) outerBox.interior := by
  intro p m q n e
  have a := congrArg Prod.fst e
  have x : axisCoord p = axisCoord q := circleParam_inj a (by
    obtain ⟨l, r⟩ := abs_lt.mp ((mem_outerBoxInterior _).mp m).1
    obtain ⟨l, r⟩ := abs_lt.mp ((mem_outerBoxInterior _).mp n).1
    rw [abs_lt]; constructor <;> linarith)
  have y : gauge false p = gauge false q := congrArg Prod.snd e
  exact (rescaleTube_gauge ..).symm.trans
    ((congr (congrArg (rescaleTube false) x) y).trans (rescaleTube_gauge ..))

abbrev attachedChart : AttachedChart o where
  chart := ⟨t.f ∘ fiberContraction ∘ toCoil false,
    fun m => (((toCoil_pos false).comp fiberContraction_preservesOrientation).pointwise _).comp (t.pos (fiberContraction_toCoil_mem m)),
    t.inj.comp (fun _ m _ n e => toCoil_inj m n (fiberContraction_injective e)) (fun _ m => fiberContraction_toCoil_mem m)⟩
  coil := t.shrink
  tubeAttachment _ m _ n :=
    ⟨fun e => fiberContraction_injective (t.inj (fiberContraction_toCoil_mem m) (fiberContraction_mapsTo n) e),
      congrArg (t.f ∘ fiberContraction)⟩

abbrev initialFrame : ExteriorSupport t.attachedChart false where
  exterior := 0
  tidy := CompactFraming.zero _
  avoid := by simp [TangleCategory.support]
  exterior_strands _ _ := MatchesStrandsAt.emptyList (by apply DFunLike.ext; intro; rfl)

end CoilEmbedding

namespace CoilCancellation

open CoilEmbedding

abbrev X := shrinkRadius • (low false).center

abbrev Y := shrinkRadius • red.center

abbrev midpoint := EuclideanSpace.single (0 : Fin 2) (1/2 : ℝ)

def mix (u : ℝ) (v w : Skein.Euclidean 2) := (1-u) • v + u • w

def rescale (u : ℝ) := 1 + 99*u

def firstPath (r u : ℝ) := mix u (coilPlane r) X

def secondPath (s u : ℝ) := mix u (mix u (coilPlane s) midpoint) (mix u midpoint Y)

lemma positive {u} (m : u ∈ seg) : 0 < CoilCancellation.rescale u := by
  unfold CoilCancellation.rescale; linarith [m.1]

lemma mix_safe {u} (m : u ∈ seg) {v w} (a : ‖v‖ < 1) (b : ‖w‖ < 1) :
    ‖mix u v w‖ < 1 := by
  rw [← mem_ball_zero_iff] at *
  exact convex_ball _ _ a b (sub_nonneg.mpr m.2) m.1 (sub_add_cancel ..)

lemma firstPath_safe {r} (h : |r| < 1) {u} (m : u ∈ seg) : ‖firstPath r u‖ < 1 :=
  mix_safe m ((coil_norm r).trans_lt h)
    (norm_shrinkRadius_smul_lt_one ((low false).safe.trans (by norm_num)))

lemma secondPath_safe {s} (h : |s| < 1) {u} (m : u ∈ seg) : ‖secondPath s u‖ < 1 :=
  have k : ‖midpoint‖ < 1 := by norm_num [midpoint]
  mix_safe m (mix_safe m ((coil_norm s).trans_lt h) k)
    (mix_safe m k (norm_shrinkRadius_smul_lt_one (red.safe.trans (by norm_num))))

lemma firstPath_zero (r) : firstPath r 0 = coilPlane r := by simp [firstPath, mix]

lemma firstPath_one (r) : firstPath r 1 = X := by simp [firstPath, mix]

lemma secondPath_zero (s) : secondPath s 0 = coilPlane s := by simp [secondPath, mix]

lemma secondPath_one (s) : secondPath s 1 = Y := by simp [secondPath, mix]

lemma branches_ne {r s} (n : r ≠ s) {u} (m : u ∈ seg) :
    firstPath r u ≠ secondPath s u := by
  intro h
  rcases m.1.eq_or_lt with e|l
  · rw [← e, firstPath_zero, secondPath_zero] at h
    exact n (congrArg Prod.snd (zip2.injective h))
  rcases m.2.eq_or_lt with e|k
  · rw [e, firstPath_one, secondPath_one] at h
    have a := congrArg (fun v : Skein.Euclidean 2 => v 1) h
    norm_num [X, Y, StrandType.center, meridianOffset, coilPlane, zip2_snd, shrinkRadius] at a
  have a := congrArg (fun v : Skein.Euclidean 2 => v 0) h
  simp [firstPath, secondPath, mix, X, Y, StrandType.center, coilPlane, zip2_fst, midpoint] at a
  linarith [mul_pos l (sub_pos.mpr k)]

abbrev step := Real.smoothTransition

lemma step_ok (x) : step x ∈ seg :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

lemma smoothAt_rescale (x) : SmoothAt R R (CoilCancellation.rescale ∘ step) x :=
  have c : ContDiff ℝ ∞ (CoilCancellation.rescale ∘ step) :=
    (show ContDiff ℝ ∞ CoilCancellation.rescale by unfold CoilCancellation.rescale; fun_prop).comp Real.smoothTransition.contDiff
  Eventually.of_forall fun _ => c.contDiffAt.contMDiffAt

lemma smoothAt_firstPath (r x) : SmoothAt R (TangleCategory.Euclidean 2) (firstPath r ∘ step) x :=
  have c : ContDiff ℝ ∞ (firstPath r ∘ step) :=
    (show ContDiff ℝ ∞ _ by unfold firstPath mix; fun_prop).comp Real.smoothTransition.contDiff
  Eventually.of_forall fun _ => c.contDiffAt.contMDiffAt

lemma smoothAt_secondPath (s x) : SmoothAt R (TangleCategory.Euclidean 2) (secondPath s ∘ step) x :=
  have c : ContDiff ℝ ∞ (secondPath s ∘ step) :=
    (show ContDiff ℝ ∞ _ by unfold secondPath mix; fun_prop).comp Real.smoothTransition.contDiff
  Eventually.of_forall fun _ => c.contDiffAt.contMDiffAt

variable [T2Space M.X] (t : CoilEmbedding o)
variable {r s : ℝ}

abbrev pair (hr : |r| < 1) (hs : |s| < 1) (ne : r ≠ s) (x : ℝ) : ColoredLink M where
  blue := t.orientedFrame (firstPath r (step x)) false (CoilCancellation.rescale (step x))
  red := t.orientedFrame (secondPath s (step x)) true (CoilCancellation.rescale (step x))
  compactFramingBlue := t.tidy_orientedFrame (positive (step_ok x)) (firstPath_safe hr (step_ok x)) false
  compactFramingRed := t.tidy_orientedFrame (positive (step_ok x)) (secondPath_safe hs (step_ok x)) true
  disjointSupports := by
    have p := positive (step_ok x)
    have k := firstPath_safe hr (step_ok x)
    have l := secondPath_safe hs (step_ok x)
    rw [t.supp_orientedFrame p k, t.supp_orientedFrame p l]
    exact Set.disjoint_left.mpr fun _ a b => branches_ne ne (step_ok x)
      (((t.rowSet_mem k).mp a).2.symm.trans ((t.rowSet_mem l).mp b).2)

abbrev single (hr : |r| < 1) (x : ℝ) : ColoredLink M :=
  .blueLink _ (t.tidy_orientedFrame (positive (step_ok x)) (firstPath_safe hr (step_ok x)) true)

variable (hr : |r| < 1) (hs : |s| < 1) (ne : r ≠ s)

lemma firstPath_family (h : |r| < 1) :
    CompactFamily R M seg
      (fun x => t.levelFrame (CoilCancellation.rescale (step x)) (firstPath r (step x))) :=
  t.levelFrame_family compact_seg (fun _ _ => smoothAt_rescale _)
    (fun _ _ => smoothAt_firstPath _ _)
    (fun _ _ => positive (step_ok _)) (fun _ _ => firstPath_safe h (step_ok _))

lemma pair_run : ColoredLink.SmoothFamily (pair t hr hs ne) :=
  ⟨reverse_family (firstPath_family t hr),
    t.levelFrame_family compact_seg (fun _ _ => smoothAt_rescale _)
      (fun _ _ => smoothAt_secondPath _ _)
      (fun _ _ => positive (step_ok _)) (fun _ _ => secondPath_safe hs (step_ok _))⟩

lemma single_run : ColoredLink.SmoothFamily (single t hr) :=
  ⟨firstPath_family t hr,
    ⟨fun _ _ => regularFamilyAt_zero, _, (CompactFraming.zero M).compact, fun _ _ => Subset.rfl⟩⟩

lemma step0 : step 0 = 0 := by simp [step]

lemma step1 : step 1 = 1 := by simp [step]

lemma rescale_zero : CoilCancellation.rescale 0 = 1 := by norm_num [CoilCancellation.rescale]

lemma rescale_one : CoilCancellation.rescale 1 = 100 := by norm_num [CoilCancellation.rescale]

lemma pair_model : pair t hr hs ne 1 = t.initialFrame.unchangedFrame.correctedDiagram := by
  apply ColoredLink.ext
  · change t.orientedFrame (firstPath r (step 1)) false (CoilCancellation.rescale (step 1)) =
      t.shrink.strand (low false) + 0
    rw [step1, rescale_one, firstPath_one, add_zero]
    exact t.shrink_orientedFrame (low false).safe false
  change t.orientedFrame (secondPath s (step 1)) true (CoilCancellation.rescale (step 1)) =
    t.shrink.strand red
  rw [step1, rescale_one, secondPath_one]
  exact t.shrink_orientedFrame red.safe true

lemma single_model : single t hr 1 = t.initialFrame.initial := by
  refine ColoredLink.ext ?_ rfl
  change t.orientedFrame (firstPath r (step 1)) true (CoilCancellation.rescale (step 1)) =
    t.shrink.strand (low true) + 0
  rw [step1, rescale_one, firstPath_one, add_zero]
  exact t.shrink_orientedFrame (low true).safe true

lemma gradedRelation_cancellation (F : Realizability) {m n : ColoredLink M}
    (c : StrandExchange o t.f r s m n (.empty _)) :
    GradedRelation o m n 0 := by
  have hr := (coil_norm r).trans_lt c.short_r
  have hs := (coil_norm s).trans_lt c.short_t
  have a : ColoredLink.Isotopic m t.initialFrame.unchangedFrame.correctedDiagram := by
    refine ⟨_, ?_, pair_model t c.short_r c.short_t c.ne, pair_run ..⟩
    refine ColoredLink.ext (Eq.trans ?_ (t.coil_eq hr c.negative).symm)
      (Eq.trans ?_ (t.coil_eq hs c.positive).symm)
    · change t.orientedFrame (firstPath r (step 0)) false (CoilCancellation.rescale (step 0)) = _
      rw [step0, rescale_zero, firstPath_zero]
    change t.orientedFrame (secondPath s (step 0)) true (CoilCancellation.rescale (step 0)) = _
    rw [step0, rescale_zero, secondPath_zero]
  have b : ColoredLink.Isotopic n t.initialFrame.initial := by
    refine ⟨_, ?_, single_model t c.short_r, single_run ..⟩
    refine ColoredLink.ext (Eq.trans ?_ (t.coil_eq hr c.aligned).symm) c.off.symm
    change t.orientedFrame (firstPath r (step 0)) true (CoilCancellation.rescale (step 0)) = _
    rw [step0, rescale_zero, firstPath_zero]
  simpa only [neg_zero, zero_add] using
    ((GradedRelation.move a).trans (plain_return F t.initialFrame)).trans (GradedRelation.move b).symm

end CoilCancellation

theorem exchangeLaw_of_realizability (F : Realizability) : ExchangeLaw := by
  intro X f r t m n c
  exact CoilCancellation.gradedRelation_cancellation ⟨f, c.pos _, c.inj⟩ F c

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
