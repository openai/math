import OAI.Geometry.ExoticSphere.CrossingBounds.PairEnclosure
import OAI.Geometry.ExoticSphere.CrossingBounds.RoundedSmoothing

/-!
The two-slot enclosure and the initial braid establish the reduction estimates for successive
crossings.
-/

/-! Final geometry of `InitialAndTransitionBounds`. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Diagram
  Skein.FramedCurve
open Skein.WeightedTangle.Crossing (standardEnds endConfig)

namespace Enclosure

inductive EndpointKind
  | pole (b : Bool)
  | flag (b : Bool)

def endpointCoord : EndpointKind → ℝ
  | .pole b => poleOffset b
  | .flag b => endpointOffset b

lemma endpointCoord_size (t) : |endpointCoord t| ≤ 64 := by
  cases t
  · rw [endpointCoord, abs_poleOffset]; norm_num
  · exact (endpointOffset_size _).le

def endpointCount : Bool → ℕ
  | false => 2
  | true => 4

def endpointList : (full : Bool) → Fin (endpointCount full) → EndpointKind
  | false => ![.pole false,.pole true]
  | true => ![.flag false,.pole false,.pole true,.flag true]

lemma pole_tagged (f b) : ∃ j, endpointList f j = .pole b := by
  cases f
  · cases b
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩
  · cases b
    · exact ⟨(1 : Fin 4), rfl⟩
    · exact ⟨(2 : Fin 4), rfl⟩

lemma flag_tagged (b) : ∃ j, endpointList true j = .flag b := by
  cases b
  · exact ⟨(0 : Fin 4), rfl⟩
  · exact ⟨(3 : Fin 4), rfl⟩

lemma endpoint_isPole (j : Fin 2) : ∃ b, endpointList false j = .pole b := by
  fin_cases j
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

lemma flag_only {f} {j : Fin (endpointCount f)} {b}
    (e : endpointList f j = .flag b) : f = true := by
  cases f
  · obtain ⟨a, k⟩ := endpoint_isPole j
    cases k.symm.trans e
  · rfl

lemma tag_order (f) : StrictMono (fun j => endpointCoord (endpointList f j)) := by
  cases f
  · intro (i : Fin 2) (j : Fin 2) h
    fin_cases i <;> fin_cases j <;>
      norm_num [endpointList, endpointCoord, poleOffset, sign] at *
  intro (i : Fin 4) (j : Fin 4) h
  fin_cases i <;> fin_cases j <;>
    norm_num [endpointList, endpointCoord, poleOffset, endpointOffset, sign, Fin.lt_def] at *

variable {m : ℕ} (i : Fin m) (d : Bool)

def crossingProfile : EndpointKind → Bool
  | .pole b => oddIndex (leg i b)
  | .flag b => decide (b = d)

lemma crossingProfile_flag (b) : sign (crossingProfile i d (.flag b)) = sign d * sign b := by
  cases b <;> cases d <;> norm_num [crossingProfile, sign]

def endpointFrame (b : Bool) : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 :=
  Units.mk0 (40 : ℝ) (by norm_num) • Boundary.signedFrame b

lemma endpointFrame_val (b x) :
    endpointFrame b x = (40 : ℝ) • Boundary.signedFrame b x := rfl

lemma endpointFrame_pull (b v) :
    axes (endpointFrame b (normalCoords v)) =
      (depth v, -sign b * span v / 2) := by
  rw [endpointFrame_val, map_smul, Boundary.signedFrame_apply]
  cases b
  · change ((40 : ℝ)*v.2, 40*v.1.2) = _
    dsimp [depth, span, sign, cond]
    congr 1; ring
  change ((40 : ℝ)*v.2, 40*(-v.1.2)) = _
  dsimp [depth, span, sign, cond]
  congr 1; ring

def endpointData (f : Bool) : Disk.Barrel.Boundary :=
  Boundary.make (fun j => endpointCoord (endpointList f j) / 80)
    (fun j => by rw [abs_div]; linarith [endpointCoord_size (endpointList f j)])
    (fun _ _ h => div_lt_div_of_pos_right (tag_order f h) (by norm_num))
    (fun j => endpointFrame (crossingProfile i d (endpointList f j)))
    (by intro; rw [endpointFrame_val, Boundary.signedFrame_vertical]; norm_num [firstUnit, zip2_fst, zip2_snd])

lemma endpointData_frame (f) (j : Fin (endpointCount f)) :
    (endpointData i d f).frame j = endpointFrame (crossingProfile i d (endpointList f j)) :=
  Boundary.make_frame ..

lemma endpointData_y (f) (j : Fin (endpointCount f)) :
    (endpointData i d f).y j = endpointCoord (endpointList f j)/80 := rfl

lemma endpointData_plus (f) (j : Fin (endpointCount f)) :
    (endpointData i d f).plus j = crossingProfile i d (endpointList f j) := by
  have h := (endpointData i d f).frame_dir j
  rw [endpointData_frame, endpointFrame_val, Boundary.signedFrame_apply] at h
  revert h
  cases (endpointData i d f).plus j <;> cases crossingProfile i d (endpointList f j) <;>
    norm_num [firstUnit, zip2_fst, zip2_snd]

lemma endpointData_line (f) (p) :
    p ∈ TangleCategory.support (endpointData i d f).line ↔
      ∃ j : Fin (endpointCount f), span p = endpointCoord (endpointList f j) ∧ depth p = 0 := by
  rw [Boundary.line_iff]
  exact exists_congr fun _ => and_congr
    (by rw [endpointData_y, span]; constructor <;> intro <;> linarith) depth_zero.symm

lemma endpointData_read (f) (j : Fin (endpointCount f)) {p}
    (k : span p = endpointCoord (endpointList f j)) (z : depth p = 0) (v) :
    axes ((endpointData i d f).line p v) =
      (depth v, -sign (crossingProfile i d (endpointList f j)) * span v / 2) := by
  rw [show p = ((axisCoord p, (endpointData i d f).y j), 0) from
      Prod.ext (Prod.ext rfl (by rw [endpointData_y, ← k, span]; ring)) (depth_zero.mp z),
    Boundary.line_at, endpointData_frame, endpointFrame_pull]

def hasLoopEnds (d r : Bool) := decide (r = d)

def port : Ends :=
  ⟨endpointData i d (hasLoopEnds d false), endpointData i d (hasLoopEnds d true)⟩

lemma cap : (port i d).side (!d) = endpointData i d false := by cases d <;> rfl

lemma cap_two : ((port i d).side (!d)).n = 2 := by rw [Enclosure.cap]; rfl

lemma cap_seal : ∀ j, ∃ b, (port i d).endpoint (!d) j =
    chartCoords (sign (!d)*50) (poleOffset b) 0 := by
  unfold Ends.endpoint
  rw [Enclosure.cap]
  intro (j : Fin 2)
  obtain ⟨b, e⟩ := endpoint_isPole j
  use b
  rw [Boundary.endpoint, endpointData_y, e, endpointCoord, chartCoords]
  cases d <;> norm_num [sign]

variable [EvenSize m]

lemma cap_endpointCoord : ((port i d).side (!d)).charge = 0 := by
  rw [Enclosure.cap, Boundary.charge_eq]
  change ∑ j : Fin 2, (if (endpointData i d false).plus j then (1 : ℤ) else -1) = 0
  rw [Fin.sum_univ_two, endpointData_plus, endpointData_plus]
  change (if oddIndex i then (1 : ℤ) else -1) + (if oddIndex (successor i) then 1 else -1) = 0
  rw [oddIndex_successorIndex]
  cases oddIndex i <;> decide

def End (r : Bool) (p) := |sign r * scale p - 50| < 1/2

omit [EvenSize m] in
lemma lining_near {r p} (h : End r p) :
    (port i d).piecewiseFrame p = (endpointData i d (hasLoopEnds d r)).line p := by
  obtain ⟨l, g⟩ := abs_lt.mp h
  change -(1/2) < sign r * (50 * axisCoord p) - 50 at l
  cases r
  · exact ite_eq_left (by dsimp [sign, cond] at l; linarith : axisCoord p < 0)
  · exact ite_eq_right (by dsimp [sign, cond] at l; linarith : ¬ axisCoord p < 0)

variable {i d}

lemma End.near {r p} (h : End r p) : ∀ᶠ q in 𝓝 p, End r q :=
  (((continuous_const.mul ct_scale).sub continuous_const).abs).continuousAt.eventually
    (gt_mem_nhds h)

lemma ambientCategory_alt {p} (h : p ∈ rim) :
    (∃ r, End r p) ∨ 1 ≤ ‖normalCoords p‖ := by
  by_cases w : ‖normalCoords p‖ < 1
  · have a := le_antisymm h.1.1 (le_of_not_gt fun n => h.2 ⟨n, w⟩)
    rw [axle_norm] at a
    obtain ⟨r, g⟩ := abs_pick (scale p)
    exact .inl ⟨r, abs_lt.mpr (by constructor <;> linarith)⟩
  exact .inr (not_lt.mp w)

variable (M : AnnularWords.Models) (x : Bool → State.Entry)

private lemma chartDiagram_end {p r} (h : Safe p) (c : OutsideSlots i d p) (g : End r p) :
    chartDiagram M i d x p = (port i d).piecewiseFrame p := by
  rw [lining_near _ _ g]
  have sub :
      p ∈ TangleCategory.support (chartDiagram M i d x) → p ∈ TangleCategory.support (endpointData i d
          (hasLoopEnds d r)).line := by
    rw [chartDiagram_support M x h c, endpointData_line]
    rintro (⟨k,e⟩|e)
    · obtain ⟨b, _, l, z⟩ := detect i d h e
      obtain ⟨j, t⟩ := pole_tagged (hasLoopEnds d r) b
      exact ⟨j, by rw [t]; exact l, z⟩
    obtain ⟨rfl, ⟨b, l⟩, z⟩ := (exit_iff i d h g).mp e
    rw [hasLoopEnds, decide_eq_true rfl]
    obtain ⟨j, t⟩ := flag_tagged b
    exact ⟨j, by rw [t]; exact l, z⟩
  by_cases m : p ∈ TangleCategory.support (endpointData i d (hasLoopEnds d r)).line
  · obtain ⟨j, l, z⟩ := (endpointData_line ..).mp m
    refine ContinuousLinearMap.ext (fun v => axes.injective ?_)
    rw [endpointData_read i d _ j l z]
    cases e : endpointList (hasLoopEnds d r) j with
    | pole b =>
      rw [crossingProfile, sign_oddIndex]
      rw [e] at l
      exact chartDiagram_mark M x h c b l z v
    | flag b =>
      have s : r = d := of_decide_eq_true (flag_only e)
      subst r
      rw [e] at l
      rw [crossingProfile_flag]
      exact chartDiagram_exit M x h c g b l z v
  exact (not_not.mp (mt sub m)).trans (not_not.mp m).symm

variable (i d)

lemma hem : (enclosureChart M i d).boundaryGerm (port i d) ((centerState i d).filledLink M x) := by
  apply mem_nhdsSet_iff_forall.mpr
  intro p h
  have s := (safe h.1).near
  have c : ∀ᶠ q in 𝓝 p, OutsideSlots i d q := (fits M i d).outsideSlots_ambientCategory h
  rcases ambientCategory_alt h with ⟨r,g⟩|w
  · filter_upwards [s, c, g.near] with q sq cq gq
    exact chartDiagram_end M x sq cq gq
  filter_upwards [s, c, (port i d).lining_zero w,
    continuous_normalCoords.norm.continuousAt.eventually
      (lt_mem_nhds ((by norm_num : (9:ℝ)/10 < 1).trans_le w))] with q sq cq z l
  refine Eq.trans ?_ z.symm
  exact not_not.mp fun n => lt_asymm ((chartDiagram_flat M x sq cq n).2) l

lemma slotDiagram :
    Disk.Barrel.Configuration crossingBoundary (port i d) (slot M i d) (chartDiagram M i d x) :=
  (fits M i d).nest (hem i d M x)

lemma planar : (slotDiagram i d M x).Planar where
  slots := slot_clear M i d
  level := by
    rintro p ⟨⟨hp, g⟩, s⟩
    have c : OutsideSlots i d p := ((fits M i d).mem_localExterior_iff hp).mp s
    exact depth_zero.mp (chartDiagram_flat M x (safe hp) c g).1

end Enclosure
end CrossingBounds

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Diagram
  Skein.FramedCurve
open Skein.WeightedTangle.Crossing (standardEnds endConfig)

namespace Enclosure

variable (M : AnnularWords.Models) {m : ℕ} [EvenSize m] (i : Fin m) (d : Bool)
variable (x : Bool → State.Entry)

lemma away {s y z}
    (h : ∀ b, 1 ≤ |y - poleOffset b + alternatingSign (leg i b) * s|) :
    chartCoords s y z ∈ Disk.Barrel.exterior (slot M i d) := by
  rw [exterior_iff]
  rintro b ⟨p, w, e⟩
  change Enclosure.inset i b p = chartCoords s y z at e
  have a := congrArg span e
  have k := congrArg scale e
  rw [Enclosure.inset, span_box, span_box, slotChartY, shaft_axialCoord] at a
  rw [Enclosure.inset, scale_box, scale_box] at k
  rw [k] at a
  have l := h b
  rw [← a, add_sub_cancel_left, sub_add_cancel] at l
  exact w.1.not_ge l

lemma chord_skin (y) (hy : |y| ≤ 49) :
    chartCoords 0 y 0 ∈ (slotDiagram i d M x).support := by
  have h := in_box (s := 0) (by norm_num) (hy.trans (by norm_num))
  have a : chartCoords 0 y 0 ∈ Disk.Barrel.exterior (slot M i d) := by
    apply Enclosure.away
    intro b
    rw [mul_zero, add_zero]
    have g := abs_sub (y : ℝ) (y-poleOffset b)
    rw [sub_sub_cancel, abs_poleOffset] at g
    linarith
  have c : OutsideSlots i d _ := ((fits M i d).mem_localExterior_iff h).mp a
  refine ⟨⟨h, (chartDiagram_support M x (safe h) c).mpr (.inr ?_)⟩, a⟩
  rw [onLoop_iff _ _ (safe h), bentCoord, span_box, scale_box, bendCoord_middle _
      (hy.trans (by norm_num)),
    heightAdjustment_low (hy.trans (by norm_num)),depth_box,mul_zero]
  exact ⟨rfl, rfl⟩

lemma pole_mem_exterior (b s) (l : 1 ≤ |s|) (r : |s| ≤ 50) :
    chartCoords s (poleOffset b) 0 ∈ (slotDiagram i d M x).support := by
  have h := in_box r ((abs_poleOffset b).trans_le (by norm_num))
  have a : chartCoords s (poleOffset b) 0 ∈ Disk.Barrel.exterior (slot M i d) := by
    apply Enclosure.away
    intro f
    by_cases e : f = b
    · rw [e, sub_self, zero_add, abs_mul, abs_n, one_mul]
      exact l
    have g := abs_sub
      (poleOffset b - poleOffset f + alternatingSign (leg i f)*s) (alternatingSign (leg i f)*s)
    have w : |poleOffset b - poleOffset f| = 100 := by
      revert e
      cases b <;> cases f <;> norm_num [poleOffset, sign]
    rw [add_sub_cancel_right, w, abs_mul, abs_n] at g
    linarith
  have c : OutsideSlots i d _ := ((fits M i d).mem_localExterior_iff h).mp a
  exact ⟨⟨h, (chartDiagram_support M x (safe h) c).mpr
    (.inl ⟨_, pole i d b (span_box ..) (depth_box ..)⟩)⟩, a⟩

section
variable {M i d x}
variable (a : LocallyConstantColor (slotDiagram i d M x).support)

lemma chord_color (y) (hy : |y| ≤ 49) :
    a.color (chartCoords 0 y 0) = a.color (chartCoords 0 0 0) :=
  isPreconnected_Icc.constant
    (a.continuousOn.comp (show ContinuousOn (fun t => chartCoords 0 t 0) (Icc (-49) 49) by
        unfold chartCoords; fun_prop)
      (fun _ h => chord_skin M i d x _ (abs_le.mpr h)))
    (abs_le.mp hy) (by norm_num : (0 : ℝ) ∈ Icc (-49) 49)

lemma pole_color_eq (b r) :
    a.color (chartCoords (sign r * 50) (poleOffset b) 0) =
      a.color (chartCoords (sign r) (poleOffset b) 0) := by
  rw [← mul_one (sign r)]
  rw [mul_assoc, one_mul]
  have c : Continuous (fun t => chartCoords (sign r * t) (poleOffset b) 0) := by
    unfold chartCoords; fun_prop
  refine isPreconnected_Icc.constant (a.continuousOn.comp c.continuousOn ?_)
    (by norm_num : (50 : ℝ) ∈ Icc 1 50) (by norm_num : (1 : ℝ) ∈ Icc 1 50)
  rintro t ⟨l, k⟩
  apply pole_mem_exterior <;> rw [abs_scale, abs_of_pos (by linarith)] <;> assumption

end

def endpointIndex (side strand : Bool) : Fin 2 := if strand = side then 1 else 0

lemma endpointIndex_flip (side strand) :
    endpointIndex (!side) (!strand) = endpointIndex side strand := by
  cases side <;> cases strand <;> rfl

lemma perm_endpointIndex (side strand) :
    Crossing.permutation side (endpointIndex side strand) = strand := by
  cases side <;> cases strand <;> rfl

def endpoint (side strand : Bool) :=
  (endConfig side).endpoint side (endpointIndex side strand)

lemma endpoint_axle (side strand) : axisCoord (endpoint side strand) = sign side := by
  cases side <;> rfl

lemma endpoint_arc (side strand) :
    splitCoords (endpoint side strand) = arc Crossing.collision strand (sign side) := by
  have u : Wall side (axialCoord (splitCoords (endpoint side strand))) := by
    rw [shaft_axialCoord, endpoint_axle]
    cases side
    · change (-1 : ℝ) < -(3/4); norm_num
    · change (3/4 : ℝ) < 1; norm_num
  have y := Crossing.permutation_footprint side (endpointIndex side strand)
  rw [perm_endpointIndex] at y
  rw [← endpoint_axle side strand, ← shaft_axialCoord]
  apply Eq.symm
  apply (wall_arc u).mpr
  rw [y, endpoint, Boundary.endpoint, Crossing.endConfig_y]
  rfl

def loopEndpoint (b side) :=
  (slot M i d b).f (endpoint side (oddIndex (leg i b)))

def poleEndpoint (b side) :=
  (slot M i d b).f (endpoint side (negativeCrossing (leg i b)))

lemma loopEndpoint_eq (b side) :
    loopEndpoint M i d b side =
      chartCoords 0 (poleOffset b + sign side) 0 := by
  change Enclosure.inset i b (endpoint side (oddIndex (leg i b))) = _
  rw [Enclosure.inset, endpoint_arc, slotChartS_loopArc, slotChartY_loopArc]
  rfl

lemma poleEndpoint_eq (b side) :
    poleEndpoint M i d b side =
      chartCoords (alternatingSign (leg i b) * sign side) (poleOffset b) 0 := by
  change Enclosure.inset i b (endpoint side (negativeCrossing (leg i b))) = _
  rw [Enclosure.inset, endpoint_arc, slotChartY, negativeCrossing_S, axialCoord_arc, ← mul_assoc,
      ← sq, sq_n,
    one_mul, sub_self, add_zero]
  rfl

def link (isCapCup side : Bool) : Bool := cond isCapCup side (!side)

abbrev InteriorDiagram (isCapCup : Bool) :=
  (slotDiagram i d M x).Coloring (fun _ => seamColoring isCapCup)

section
variable {M i d x}

lemma through (a : InteriorDiagram M i d x false) (b strand) :
    a.color ((slot M i d b).f (endpoint false strand)) =
      a.color ((slot M i d b).f (endpoint true (!strand))) := by
  let row (s) (j : Fin 2) := a.color ((slot M i d b).f ((endConfig s).endpoint s j))
  have h : List.ofFn (row false) = List.ofFn (row true) :=
    (a.west b).symm.trans (a.east b)
  have g := congrFun (List.ofFn_injective h) (endpointIndex false strand)
  change row false (endpointIndex false strand) = row true (endpointIndex true (!strand))
  exact g.trans (congrArg (row true) (endpointIndex_flip false strand).symm)

private lemma constant_pair {f : Fin 2 → Bool} {c} (h : [c, c] = List.ofFn f) (u v) :
    f u = f v := by
  have e : (fun _ => c) = f := List.ofFn_injective (by rw [← h]; rfl)
  rw [← e]

lemma caps (a : InteriorDiagram M i d x true) (b side u v) :
    a.color ((slot M i d b).f (endpoint side u)) =
      a.color ((slot M i d b).f (endpoint side v)) := by
  let row (s) (j : Fin 2) := a.color ((slot M i d b).f ((endConfig s).endpoint s j))
  change row side (endpointIndex side u) = row side (endpointIndex side v)
  cases side
  · exact constant_pair (f := row false) (a.west b) ..
  · exact constant_pair (f := row true) (a.east b) ..

lemma loop_pole_color {isCapCup} (a : InteriorDiagram M i d x isCapCup) (b side) :
    a.color (loopEndpoint M i d b side) =
      a.color (poleEndpoint M i d b (link isCapCup side)) := by
  cases isCapCup
  · cases side
    · exact Enclosure.through a b (oddIndex (leg i b))
    have g := Enclosure.through a b (!(oddIndex (leg i b)))
    rw [Bool.not_not] at g
    exact g.symm
  · exact caps a b side _ _

end

def exitSide (isCapCup : Bool) := cond (oddIndex i) (!isCapCup) isCapCup

lemma exit_sign (isCapCup b : Bool) :
    alternatingSign (leg i b) * sign (link isCapCup (!b)) = sign (!(exitSide i isCapCup)) := by
  cases b
  · change alternatingSign i * _ = _
    rw [alternatingSign, exitSide]
    cases oddIndex i <;> cases isCapCup <;> norm_num [sign, link]
  change alternatingSign (successor i) * _ = _
  rw [alternatingSign, oddIndex_successorIndex, exitSide]
  cases oddIndex i <;> cases isCapCup <;> norm_num [sign, link]

lemma color_reduction (isCapCup) (e : d = exitSide i isCapCup) :
    (slotDiagram i d M x).BlankSeam (fun _ => seamColoring isCapCup) (!d) where
  planar := planar ..
  two := cap_two ..
  zero := cap_endpointCoord ..
  color := by
    intro a j k
    have l (u) : a.color ((port i d).endpoint (!d) u) = a.color (chartCoords 0 0 0) := by
      obtain ⟨b, v⟩ := cap_seal i d u
      have s := loop_pole_color a b (!b)
      rw [loopEndpoint_eq, poleEndpoint_eq, exit_sign, ← e] at s
      rw [v, pole_color_eq a.toLocallyConstantColor, ← s]
      exact chord_color a.toLocallyConstantColor _ (by cases b <;> norm_num [poleOffset, sign])
    exact (l j).trans (l k).symm

def reductionWindow (isCapCup) (e : d = exitSide i isCapCup) :
    ReductionWindow i ((crossingCircuit M m).transition i).centerOp.pack isCapCup where
  boundary := port i d
  chart := slot M i d
  wire := chartDiagram M i d x
  inner := slotDiagram i d M x
  outer := State.outer (hem i d M x)
  slide t := ((movingState i d t).op M).pack
  smooth := movingState_smoothFamily i d M
  start := by rw [movingState_zero]; rfl
  finish := by
    rw [movingState_one]
    exact (fits M i d).combine (hem i d M x)
  test := ⟨_, color_reduction M i d x isCapCup e⟩
  lower := lowers M i d (hem i d M x)

end Enclosure

lemma initialAndTransitionBounds (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :
    InitialAndTransitionBounds (crossingCircuit M m) where
  braid := first_braid M m
  windows i isCapCup := ⟨Enclosure.reductionWindow M i _ (fun _ => Crossing.straight) isCapCup rfl⟩

end CrossingBounds

end

end OAI.Geometry.ExoticSphere
