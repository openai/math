module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.DrapeVeil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy

/-!
# Keeping score on the bridge pencils

`Gauge` has the underlying chart expressions for depths and retreat
widths from the two edges. Here are the requirements for implementing
these as fields on Cartesian positions, and the associated sleeve data.
That implementation will include descending from a pair of charts,
one for each wing, with a little care: while respecting the overlap
of their images and the winding identifications within each, we must
still render by real algorithms.

This file does not address how much various motions cost in relation to
these scales, or the geometry of how the activated locations meet.
Rather, it allows working with the chart expressions themselves in such
calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Keeper

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KLinear
open Ultra ZoomCalc

open Silo Stage
open Zinc (p)
open Room (Pin)

variable [Request] [Design] [Forecast]

/-- Both edges, in the world coordinates (`true` indicates roof).
Separate fields for each pencil. -/
class Charts where
  D [Zoom] : Track → Brochure → Bool → Pin → K
  E [Zoom] : Track → Brochure → Bool → Pin → K

section

variable [Zoom] [Block] [Grain] [Tube]
variable (i : Track) (b : Brochure) (e : Bool) (v : K) (q : KV 4)

/-- Domain of the formulas. On the bridge we orient the two
overlapping charts oppositely. On each mate we use them in disjoint
hemispheres. -/
structure Core : Prop where
  slab : q ∈ (plate i).slab 0.001
  side : i ≠ 0 → 0.25 ≤ Wing.sign e * run i b e v q 3

def cost (top w : Bool) (t : K) (r : KV 4) :=
  if i ≠ 0 ∧ w = true then Zinc.gamma b.hall else edgeE i b top t r

/-- Valuation at the pose: approach the two retreating edges on
their respective scales, using also the gate at terminations. -/
def score (w : Bool) :=
  min 30 (max (-70) (min (min
    (topD i b v q / cost i b true w v q - 50)
    (botD i b v q / cost i b false w v q - 50)) (gate i b e v q - 80)))

def window : Panel :=
  if i = 0 then .wide else .upper

/-- Eye for the panel on its patch. -/
def light (d : K) :=
  min 1 (max 0 (2 - |d| / p ^ 20))

end

section
variable [Zoom] [Block] [Grain] [Tube]

variable (i : Track) (b : Brochure)

/-- Tests involving only the world fields and the generated sleeve.
No circulation back to the charts required for some of these. -/
structure Kept [Charts] (s : K → Sleeve K) (s' : Print → Ledger ℝ → Sleeve ℝ) : Prop where
  apron (t) : (s t).apron = (s t).val false
  bounds (t w x) : (s t).val w x ∈ Set.Icc (-70) 30
  visible (P) : Wallet.Visible b (fun t => (s t).panel P)
  lifts (w) : Lifts (fun x : Pin => (s x.1).val w x.2)
  link {t} {l : Hy (Ledger ℝ)} : (b.ledger t).Link l → (s t).Link (s' b.print l)
  echo {t u z} : Wallet.Tick b t u z → ∀ w x,
    (s u).val w (AxK.shiftT z x) = (s t).val w x
  rot : Wallet.Still b → ∀ t z w x, (s t).val w (AxK.rot z x) = (s t).val w x
  rev : Wallet.Still b → ∀ t w x, (s t).val w (AxK.rev x) = (s t).val w x
  liftsD (top) : Lifts (Charts.D i b top)
  liftsE (top) : Lifts (Charts.E i b top)
  pos (top x) : 0 < Charts.E i b top x
  depth (t x P) : ((s t).panel P).depth x = Charts.D i b true (t,x)
  retreat (t x P) : ((s t).panel P).retreat x = Charts.E i b true (t,x)
  blank {P} : P ≠ window i → ∀ t x, ((s t).panel P).eye x = 0
  normal (t x P) :
    let r := difZ (fun y => Charts.D i b true (t,y)) x
    let g := (s t).panel P
    0.3 ≤ g.eye x → 1 ≤ |r (Room.Zones.ray x)| →
      ∀ j, g.normal x j = r (Pi.single j 1) / r (Room.Zones.ray x)
  D {e v q} : Core i b e v q → ∀ top,
    Charts.D i b top (pin i b e v q) = edgeD i b top v q
  E {e v q} : Core i b e v q → ∀ top,
    Charts.E i b top (pin i b e v q) = edgeE i b top v q
  holD {e v q} : Core i b e v q → ∀ top, HolAt (Charts.D i b top) (pin i b e v q)
  holE {e v q} : Core i b e v q → ∀ top, HolAt (Charts.E i b top) (pin i b e v q)
  value {e v q} : Core i b e v q → ∀ w, (s v).val w (pin i b e v q).2 = score i b e v q w
  eye {e v q} : Core i b e v q → |run i b e v q 3| ≤ 0.62 →
    (i ≠ 0 → 0.48 ≤ Wing.sign e * run i b e v q 3) →
    ((s v).panel (window i)).eye (pin i b e v q).2 = light (topD i b v q)
  support {v w x} : -70 < (s v).val w x →
    ∃ e q, Core i b e v q ∧ pin i b e v q = (v,x) ∧ board.viable i (q 2) ∧ 10 ≤ gate i b e v q
  patch {v P x} : 0 < ((s v).panel P).eye x →
    P = window i ∧ ∃ e q, Core i b e v q ∧ pin i b e v q = (v,x) ∧ board.viable i (q 2) ∧
      |run i b e v q 3| ≤ 0.64 ∧ (i ≠ 0 → 0.478 ≤ Wing.sign e * run i b e v q 3) ∧
      |topD i b v q| ≤ 2 * p ^ 20

/-- Tests for the slot of this track. -/
abbrev Guarded [PiecerAll] [Charts] :=
  Kept i b (Wallet.silk (role i) b i.val)
    (fun x l => (Piecer.piece (role i)).sleeveRaw x l i.val)

end

section
variable [Block] [Grain] [Tube] [PiecerAll] [Charts] [Aperture] [Vista] [Bell] [Rider]

/-- The sleeve implementation succeeds for the relay. Hypotheses
on the bridge supplied in the handoff include `Glows` (chart
geometry, precision, width and representation), `Follows`
(symmetries) and `Markers` (representation of a boundary). -/
class Safe : Prop where
  safe [AlmanacTables] [Zoom] [Desk] [Calendar] {v : Province} {a : Stagebill} {i : Track} :
    v.OK → a.OK v → Lantern.Glows (stick i) a.b (Lantern.cost a) → Follows (stick i) a.b →
    Locale a.b → Aeon.Season Calendar.dw Calendar.slow a.b → Arch.Markers a →
    Guarded i a.b

end

section
open scoped Buoy
variable [Zoom] [Block] [Grain] [Tube]

/-! ## Pose tests -/

variable {i : Track} {b : Brochure} {e : Bool} {v : K} {q : KV 4}

omit [Block] in
lemma Core.outer (h : Core i b e v q) : q ∈ (plate i).slab 0 :=
  Plate.slab_mono (by norm_num) h.slab

lemma Core.gate (l : Locale b)
    (u : q ∈ (plate i).slab 0) (r : board.viable i (q 2)) (h : 0 ≤ gate i b e v q) :
    Core i b e v q :=
  let a := l.on u r h
  ⟨Plate.slab_mono (by norm_num) a.1,
   fun hi => le_trans (by norm_num) (a.2.2.2 hi).1⟩

lemma Core.make (l : Locale b) (u : q ∈ (plate i).slab 0)
    (w : q 2 ∈ Plate.width 0.001) (y : |run i b e v q 3| < 0.96)
    (m : i ≠ 0 → 0.25 ≤ Wing.sign e * run i b e v q 3) :
    Core i b e v q :=
  ⟨⟨w, ((l.shape ..).aff_bounds u y).trans (by norm_num)⟩, m⟩

lemma Core.mk_viable (l : Locale b) (u : q ∈ (plate i).slab 0)
    (r : board.viable i (q 2)) (y : |run i b e v q 3| < 0.96)
    (m : i ≠ 0 → 0.25 ≤ Wing.sign e * run i b e v q 3) :
    Core i b e v q :=
  Core.make l u (by klinear (expand := [Plate.width]) [board.width i r]) y m

/-! ## Depth and valuation -/

variable {w : Bool} {dw : ℝ} {μ : K} (y : Aeon.Season dw μ b)

omit [Tube] in
lemma cost_false (i b) (top : Bool) (v q) :
    cost i b top false v q = edgeE i b top v q := ite_eq_right (by simp)

omit [Tube] in
lemma cost_zero (w b) (top : Bool) (v q) :
    cost 0 b top w v q = edgeE 0 b top v q := ite_eq_right (by simp)

lemma score_bounds (i b e v q w) :
    score i b e v q w ∈ Set.Icc (-70) 30 :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

lemma score_zero (b e v q w) : score 0 b e v q w = score 0 b e v q false := by
  simp only [score, cost_zero]

lemma score_gate (h : -70 < score i b e v q w) :
    10 < gate i b e v q := by
  klinear (expand := [score]) [h]

include y

omit [Tube] in
lemma cost_pos (i top w v q) : 0 < cost i b top w v q :=
  if h : i ≠ 0 ∧ w = true then by rw [cost, ite_eq_left h]; exact pow_pos y.coins.d.pos _
  else by rw [cost, ite_eq_right h]; exact y.edge_pos ..

omit [Tube] in
lemma cost_gamma (i top w v q) : cost i b top w v q ≤ Zinc.gamma b.hall := by
  unfold cost
  split
  · exact le_rfl
  · exact y.edge_small ..

lemma le_score {α : K} (aa : α ∈ Set.Ioc (-70) 30) :
    α ≤ score i b e v q w ↔
      α + 80 ≤ gate i b e v q ∧
      ∀ top, (α + 50) * cost i b top w v q ≤ edgeD i b top v q := by
  rw [score, le_min_iff, and_iff_right aa.2, le_max_iff, or_iff_right aa.1.not_ge,
    le_min_iff, le_min_iff, le_sub_iff_add_le, le_sub_iff_add_le, le_sub_iff_add_le,
    le_div_iff₀ (cost_pos y ..), le_div_iff₀ (cost_pos y ..), Bool.forall_bool, and_comm]
  exact and_congr_right (fun _ => and_comm)

lemma score_edge (h : -70 < score i b e v q w) (top) :
    -20 * cost i b top w v q < edgeD i b top v q :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_right (by klinear [h]) (cost_pos y ..))
    (((le_score y ⟨h, (score_bounds ..).2⟩).mp le_rfl).2 top)

lemma viable_score [GenericTheory] (t : Tiny b.hall) (h : -70 < score i b e v q w) :
    board.viable i (q 2) := by
  have k (top) : -p ≤ edgeD i b top v q := by
    buoy (expand := [Zinc.gamma]) t [score_edge y h top, cost_gamma y i top w v q]
      with [b.hall.d ^ s 272]
  exact y.viable t (k true) (k false)

omit [Tube] in
lemma edge_gap [GenericTheory] (t : Tiny b.hall) (i v q) :
    0.99 * p^3 ≤ topD i b v q + botD i b v q := by
  rw [bottomD]
  have g : K.real (board.lo i) ≤ K.real (board.hi i) - p ^ 3 := by
    rw [show p = K.real board.p from rfl, ← map_pow, ← map_sub]
    exact K.real_strictMono.monotone (board.lo_box i).2
  buoy t [g, y.top_approx t i v q]

omit [Tube] in
lemma viable_top [GenericTheory] (t : Tiny b.hall)
    (h : |topD i b v q| ≤ p) : board.viable i (q 2) :=
  y.viable t (abs_le.mp h).1 (by klinear [edge_gap y t i v q, (abs_le.mp h).2, pow_nonneg p_pos.le 3])

end

/-! ## The eye -/

section

omit [Request] [Design] [Forecast]
variable [Zoom] [Grain]

lemma light_bounds (d) : light d ∈ Set.Icc 0 1 := by
  klinear (expand := [light]) []

lemma light_one {d : K} (h : |d| ≤ p ^ 20) : light d = 1 := by
  klinear (expand := [light]) [(div_le_one (pow_pos p_pos _)).mpr h]

lemma light_pos {d : K} (h : 0 < light d) : |d| ≤ 2 * p ^ 20 :=
  (div_le_iff₀ (pow_pos p_pos _)).mp (by klinear (expand := [light]) [h])

lemma light_high {d d' : K} (h : High 0 (d - d')) : High 0 (light d - light d') := by
  have lo : Low 0 (p ^ 20) := by
    simpa using ((ExactPrice.real Grain.pos.ne').pow 20).low
  have a : High 0 (|d|/p^20 - |d'|/p^20) := by
    rw [← sub_div]
    simpa using (h.of_abs_le (abs_abs_sub_abs_le_abs_sub d d')).div lo
  exact a.of_abs_le (by klinear (expand := [light]) [])

end

/-! ## Usage -/

variable [Zoom] [Block] [Grain] [Tube]

variable [PiecerAll] [Charts] {i : Track} {b : Brochure}

open Wallet (silk shut)

/-- To hand off to the sleeve tests one still has to pay for a
certain width of valuation. -/
lemma Guarded.well (h : Guarded i b)
    (slot : i.val ∈ (Piecer.piece (role i)).slots)
    (width : ∀ {x y}, Wallet.jacket b (role i) x y → ∀ a,
      High 0 (shut ((silk (role i) b i.val y.1).val a y.2) -
              shut ((silk (role i) b i.val x.1).val a x.2))) :
    Wallet.Well (role i) b i.val where
  panel := h.visible
  lifts := h.lifts
  link_panel l := (h.link l).panel
  link_val l := (h.link l).val
  minor k := by rw [role] at k; split at k <;> exact absurd k (by decide)
  pole k := by rw [role] at k; split at k <;> cases k
  echo := h.echo
  rot _ g v z x := ⟨_,slot,(h.rot g v z _ x).symm⟩
  rev _ g v x := ⟨_,slot,(h.rev g v _ x).symm⟩
  width := width

omit [PiecerAll] in
lemma Kept.val_zero {s s'} (h : Kept 0 b s s') (v w) :
    (s v).val w = (s v).val false := by
  funext x
  by_cases a : ∃ u, -70 < (s v).val u x
  · obtain ⟨u,a⟩ := a
    obtain ⟨e,q,c,k,_⟩ := h.support a
    rw [← show (pin 0 b e v q).2 = x from congrArg Prod.snd k, h.value c, h.value c, score_zero _ _ _ _ w]
  · push Not at a
    exact (le_antisymm (a w) (h.bounds ..).1).trans (le_antisymm (h.bounds ..).1 (a false))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Keeper
