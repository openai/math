import OAI.Geometry.ExoticSphere.Diagram.ResolutionColors

/-!
Coloring diagrams in the two overlaps identifies the endpoint colors of the adjoining charts.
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

namespace CuspColoringData
open ResolutionColors ReversedPatch

abbrev near (e) := axialInterval e (11/20) (17/25)

abbrev far (e) := axialInterval e (18/25) (4/5)

abbrev both (e) := axialInterval e (11/20) (4/5)

abbrev band : Set ℝ := {x | |x| ∈ Icc (11/20) (4/5)}

abbrev free : Set ℝ := {x | ∀ e, ¬ |x - (endBox e).axialCenter| < 1/50}

lemma free_iff {x} : x ∈ free ↔ |x| ≤ 17/25 ∨ 18/25 ≤ |x| := by
  have w : x ∈ free ↔ ¬ |-x - 7/10| < 1/50 ∧ ¬ |x - 7/10| < 1/50 := by
    rw [show -x - 7/10 = -(x - -(7/10)) by ring, abs_neg]
    exact ⟨fun h => ⟨h false,h true⟩,fun ⟨f,t⟩ => by rintro (_|_); exact f; exact t⟩
  rw [w, abs_lt, abs_lt]
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]; grind
  rw [abs_of_nonneg h]; grind

variable {e : Bool} {x : ℝ}

lemma near_of (h : x ∈ near e) :
    east x = e ∧ x ∈ band ∧ x ∈ free ∧ inOuterBand x = false :=
  let ⟨k, l, r⟩ := intervalX_interval (by norm_num) h
  ⟨k, ⟨l, r.trans (by norm_num)⟩, free_iff.mpr (.inl r), decide_eq_false (by linarith)⟩

lemma far_of (h : x ∈ far e) :
    east x = e ∧ x ∈ band ∧ x ∈ free ∧ inOuterBand x = true :=
  let ⟨k, l, r⟩ := intervalX_interval (by norm_num) h
  ⟨k, ⟨(by norm_num : (11 : ℝ)/20 ≤ 18/25).trans l, r⟩, free_iff.mpr (.inr l), decide_eq_true (by linarith)⟩

lemma both_of (h : x ∈ both e) : east x = e ∧ x ∈ band :=
  intervalX_interval (by norm_num) h

lemma near_inc : near e ⊆ both e := fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩

lemma axialPoint_d (e) : middleBox.axialPointX e ∈ near e := by
  cases e <;> norm_num [middleBox, near, axialInterval, intervalX, AxialBox.axialPointX]

lemma axialPoint_near (e) : (endBox e).axialPointX (!e) ∈ near e := by
  cases e <;> norm_num [endBox, near, axialInterval, intervalX, AxialBox.axialPointX]

lemma axialPoint_far (e) : (endBox e).axialPointX e ∈ far e := by
  cases e <;> norm_num [endBox, far, axialInterval, intervalX, AxialBox.axialPointX]

lemma axialPoint_east (e s) : east ((endBox e).axialPointX s) = e := by
  obtain rfl | rfl : s = e ∨ s = (!e) := by cases e <;> cases s <;> simp
  · exact (far_of (axialPoint_far _)).1
  exact (near_of (axialPoint_near _)).1

abbrev coloringData (q : Bool) : ColoringData (Bool ⊕ Unit) where
  support := {p | axisCoord p ∈ band ∧ ∃ j : StrandType, j.On p ∧
    (j ∈ lowerStrands (inOuterBand (axisCoord p)) ∧ axisCoord p ∈ free ∨ j ∈ topLane q)}
  endpoints e := strandsAtX (resolutionLaws q) (innerBox.axialPointX e)
  localEndpoints := Sum.elim
    (fun e s => strandsAtX (lowerStrands (wide e s)) ((endBox e).axialPointX s))
    (fun _ s => strandsAtX (lanes q true) (middleBox.axialPointX s))
  label := Sum.elim (fun e => markedMatching (endColoring e)) (fun _ => markedMatching (bend q))

variable {q : Bool}

lemma entry_near (j) (i : j ∈ lowerStrands false) :
    MapsTo j.atX (near e) (coloringData q).support := by
  intro x m
  obtain ⟨_, b, k, w⟩ := near_of m
  exact ⟨b, j, rfl, .inl ⟨show j ∈ lowerStrands (inOuterBand x) by rw [w]; exact i, k⟩⟩

lemma entry_far (j) (i : j ∈ lowerStrands true) :
    MapsTo j.atX (far e) (coloringData q).support := by
  intro x m
  obtain ⟨_, b, k, w⟩ := far_of m
  exact ⟨b, j, rfl, .inl ⟨show j ∈ lowerStrands (inOuterBand x) by rw [w]; exact i, k⟩⟩

lemma entry_top (j) (i : j ∈ topLane q) :
    MapsTo j.atX (both e) (coloringData q).support :=
  fun _ m => ⟨(both_of m).2, j, rfl, .inr i⟩

def writes (a : ColorPair q) : (coloringData q).LocalColors
  | .inl e => colorPair a e
  | .inr _ => a.1

lemma right (a : ColorPair q) : (coloringData q).Color (colorAt a) (writes a) := by
  constructor
  · rintro p ⟨b, j, o, _⟩
    have z : 0 < |axisCoord p| := lt_of_lt_of_le (by norm_num) b.1
    exact (ResolutionColors.ct a j o (abs_pos.mp z)).continuousWithinAt
  rintro (e|_) s
  · exact (lowerStrands_read a (axialPoint_east e s) _).trans (boundaryColor_endColoring e
        (colorPair a e) s).symm
  exact lanes_read a (near_of (axialPoint_d s)).1 _

section
variable {f : Solid → Bool} {c : (coloringData q).LocalColors}
    (h : (coloringData q).Color f c)

abbrev pair (c : (coloringData q).LocalColors) (e : Bool) : Bool × Bool := c (.inl e)

abbrev readBack (c : (coloringData q).LocalColors) : ColorPair q :=
  (c (.inr ()), (CuspColoringData.pair c false).2, (CuspColoringData.pair c true).2)

include h

lemma color (e s) :
    readX f (lowerStrands (wide e s)) ((endBox e).axialPointX s) =
      edges (wide e s) (CuspColoringData.pair c e).1 (CuspColoringData.pair c e).2 :=
  (h.seal_eq (.inl e) s).trans (boundaryColor_endColoring ..)

lemma at_near (m : x ∈ near e) :
    readX f (lowerStrands false) x = edges false (CuspColoringData.pair c e).1
      (CuspColoringData.pair c e).2 := by
  have k := color h e (!e)
  rw [wide_left] at k
  exact (readX_same h.ct (intervalX_pr _ _ _) entry_near m (axialPoint_near e)).trans k

lemma at_far (m : x ∈ far e) :
    readX f (lowerStrands true) x = edges true (CuspColoringData.pair c e).1
      (CuspColoringData.pair c e).2 := by
  have k := color h e e
  rw [wide_right] at k
  exact (readX_same h.ct (intervalX_pr _ _ _) entry_far m (axialPoint_far e)).trans k

lemma writes_eq : writes (readBack c) = c := by
  funext i
  rcases i with (e|_)
  swap; · rfl
  let a := readBack c
  change colorPair a e = CuspColoringData.pair c e
  refine Prod.ext ?_ (by cases e <;> rfl)
  have d : readX (colorAt a) (lanes q true) (middleBox.axialPointX e) = readX f _ _ :=
    ((right a).seal_eq (.inr ()) e).trans (h.seal_eq (.inr ()) e).symm
  have t :
      readX (colorAt a) (lowerStrands false) (middleBox.axialPointX e) =
        readX f (lowerStrands false) (middleBox.axialPointX e) :=
    readX_congr.mpr <| by
      intro j i
      obtain rfl : j = low true := List.mem_singleton.mp i
      exact readX_congr.mp d _ List.mem_cons_self
  rw [lowerStrands_read a (near_of (axialPoint_d e)).1, at_near h (axialPoint_d e)] at t
  exact (List.cons.inj t).1

lemma unique {g} (k : (coloringData q).Color g c) :
    EqOn f g (coloringData q).support := by
  rintro p ⟨b, j, o, a⟩
  have m : axisCoord p ∈ both (east (axisCoord p)) := by
    change intervalX _ _ ∈ Icc _ _
    rw [intervalX_east]; exact b
  rw [o]
  rcases a with ⟨i,s⟩|t
  · apply readX_congr.mp _ j i
    rcases free_iff.mp s with n|n
    · have t : axisCoord p ∈ near _ := ⟨m.1, by rw [intervalX_east]; exact n⟩
      rw [(near_of t).2.2.2, at_near h t, at_near k t]
    have t : axisCoord p ∈ far _ := ⟨by rw [intervalX_east]; exact n, m.2⟩
    rw [(far_of t).2.2.2, at_far h t, at_far k t]

  let e := east (axisCoord p)
  apply readX_congr.mp _ j t
  rw [readX_same h.ct (intervalX_pr _ _ _) entry_top m (near_inc (axialPoint_d e)),
    readX_same k.ct (intervalX_pr _ _ _) entry_top m (near_inc (axialPoint_d e))]
  have d : readX f (lanes q true) (middleBox.axialPointX e) = readX g _ _ :=
    (h.seal_eq (.inr ()) e).trans (k.seal_eq (.inr ()) e).symm
  exact readX_congr.mpr fun _ i => readX_congr.mp d _ (List.mem_cons_of_mem _ i)

end

def matchResolution (q) : (coloringData q).MatchesTarget (resolutionColoring q) where
  markingEquiv := ⟨fun _ => (), fun _ => ⟨.inl false, ()⟩, by
    rintro ⟨((_|_)|_),i⟩; rfl; exact Empty.elim i; exact Empty.elim i,fun _ => rfl⟩
  globalColor := colorAt
  localColors := writes
  fine := fine q
  right := right
  lips := lips
  marks := by
    rintro x ⟨((_|_)|_),i⟩; rfl; exact Empty.elim i; exact Empty.elim i
  surj {g c} h :=
    ⟨readBack c,
      (unique h (by have t := right (readBack c); rw [writes_eq h] at t; exact t)).symm,
      congrFun (writes_eq h)⟩

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o}
variable {s : ExteriorSupport d q} {r : ReversedPatch s} {w : Frame M} (z : FilledResolution r w)
include z

lemma depicts_raw (p) :
    p ∈ innerBox.body ∧ (∀ i, p ∉ (resolutionBoxes i).interior) ∧ p ∈ TangleCategory.support (d.chart.read w) ↔
    p ∈ (coloringData q).support := by
  have type (m : p ∈ innerBox.body) (n : ∀ i, p ∉ (resolutionBoxes i).interior) :
      MatchesStrandsAt (d.chart.read w) (lowerStrands (inOuterBand (axisCoord p)) ++ topLane q) p :=
    wide_lowerStrands .. ▸ z.field (innerBox_within_outerBox m) (fun e => n (.inl e))
  have narrow (j : StrandType) (a : j.On p) : AxialBox.dist 0 p < 3/5 := by
    rw [a, atX, AxialBox.dist_point, sub_zero]; exact j.abs_y

  have G : p ∈ innerBox.body ↔ |axisCoord p| ≤ 4/5 ∧ AxialBox.dist 0 p ≤ 4/5 := by
    simp [AxialBox.body, innerBox]
  have D : p ∈ middleBox.interior ↔ |axisCoord p| < 11/20 ∧ AxialBox.dist 0 p < 13/20 := by
    simp [AxialBox.interior, middleBox]
  constructor
  · rintro ⟨m, n, k⟩
    obtain ⟨j, i, a⟩ := (type m n).present.mp k
    refine ⟨⟨not_lt.mp fun lt => n (.inr ()) (D.mpr ⟨lt, (narrow j a).trans (by norm_num)⟩),
      (G.mp m).1⟩, j, a, ?_⟩
    rcases List.mem_append.mp i with u|u
    · refine .inl ⟨u, fun e x => n (.inl e) ⟨x, ?_⟩⟩
      change AxialBox.dist (-(1/2)) p < 7/100
      rw [a, atX, AxialBox.dist_point]
      exact (lowerStrands_short u).trans (by norm_num)
    exact .inr u
  rintro ⟨b, j, a, k⟩
  have m := G.mpr ⟨b.2, (narrow j a).le.trans (by norm_num)⟩
  have n : ∀ i, p ∉ (resolutionBoxes i).interior := by
    rintro (e|_) h
    · rcases k with ⟨_,f⟩|t
      · exact f e h.1
      obtain ⟨_, rfl⟩ := mem_top.mp t
      have : AxialBox.dist (-(1/2)) p < 7/100 := h.2
      rw [a, atX, AxialBox.dist_point] at this
      norm_num [y] at this
    exact b.1.not_gt (D.mp h).1
  exact ⟨m, n, (type m n).present.mpr ⟨j, List.mem_append.mpr (k.imp_left And.left), a⟩⟩

variable [T2Space M.X]

lemma depicts : (coloringData q).Depicts (E := resolutionBoxes) z.spread where
  support x := (BoxChart.skin (E := resolutionBoxes) z.spread x).trans (depicts_raw z _)
  endpoints := (inner_ordered q).seals
  localEndpoints := by
    rintro (e|_) s
    · exact lowerStrands_endpoints (B := endBox e) e s rfl rfl
    exact (middle_ordered q).seals s

lemma aligns :
    EquivalentMatching (plug z.spread (MarkedChart.a ∘ d.resolutionPlacements q))
      (markedMatching (resolutionColoring q)) := by
  rw [show MarkedChart.a ∘ d.resolutionPlacements q = (coloringData q).label from funext (by rintro (_|_) <;> rfl)]
  exact .same (ColoringData.same (matchResolution q) (depicts z))

end CuspColoringData
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
