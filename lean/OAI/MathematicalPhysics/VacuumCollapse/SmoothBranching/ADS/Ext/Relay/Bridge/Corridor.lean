module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Compass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Lining
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Solid cores and corridors

To place the long bridge and its three split-off mates — and
measure acquisition there — we start with geographic tests
(on latitude and radius), and scores of **poses** (positions
on the ruling charts, also including spectator). These are the
first and second sections here. We tie them together in the third.
Examples:

* `Geography.focus`: out of reach of solid cores, we can charge a
  single edge. `Crowned.sound`: the core-free contact position;
  `Geography.clear_scope`: still chargeable throughout the nudge.
* `Grant.vacant_at`: aboard means we can be seated, i.e.
  have a pose at the position, even with a given unwrapping.
* `award`: valuation computed from a pose.
* `Grant.glimpse`, `Grant.paid`: into the corridor
  (via `Seen`). `Grant.loaded`, `Grant.face_only`:
  reading the valuation there.

Continues in `Drive` (slopes, walk rules) and `Account`
(in particular, translating to actual slot valuations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Buoy ZoomCalc.KLinear

open Ultra Set ZoomCalc

/-!
## Contact geometry

For testing sleeve contacts it's important to leverage rough chart positions,
which do not need unwrapping or inversion of the rays.
Here are geographic predicates, independent of the sleeve and strict tests
on the rays or switch collars. They give some room on which one can then
apply the exact tests as needed.

Our coarse strategy is:

* A slot really commands a geographic core (`Strong`). Payments on core
  points won't need contacts.
* Thus, on an exposed slot, there's **only one** aperture inequality of
  concern (`Focus`, `Clear`), and no need for gate cap near here. There's
  a reach of this even throughout the neighborhood of the contact,
  even if the slot is scanning elsewhere in the nudge.
* Moreover when we can exclude cores of the whole group, a slot in
  contact at its top edge must be on its proper stretch (interval of
  leadership). This is important: two contacts only meet this way at
  adjacent tracks, and between their launch latitudes, hence moving head
  on.

Our inputs are `Tiny h` and witnessing a gate on `wire`. This is the
same geography every day. We are interested in points near some bridge
or mate layer, so that `y` is genuinely absolute latitude.
-/

section Corridors

open scoped ZoomCalc.Ferry

/-! ### Speed stability -/

namespace Plate.Ready
open scoped TrigBox

variable {f : Plate} (h : f.Ready)
include h

open Real

private lemma deriv_speed {y r : ℝ} (hy : y ∈ Icc (-0.97) 0.97) (hr : r ∈ Icc (-1) 1) :
    ∃ v, HasDerivAt (f.speed r) v y ∧ |v| ≤ 1e6 := by
  have s : HasDerivAt f.span _ y := (lap_deriv h.band hy).sub_const _
  have l : HasDerivAt (f.label r) _ y := (((s.sinh.const_mul _).const_sub _).div
    s.cosh (cosh_pos _).ne').const_add _
  have c := hasDerivAt_cos y
  have p : 0 < cos y ^ 2 - f.pitch ^ 2 := by trigbox [hy, h.pitch]
  have u : HasDerivAt (lapRate f.pitch) _ y :=
    c.div (((c.pow 2).sub_const _).sqrt p.ne') (Real.sqrt_pos_of_pos p).ne'
  refine ⟨_, (((l.sub_const _).mul s.sinh).add (s.cosh.const_mul _)).mul u, ?_⟩
  simp [label, lapRate]
  trigbox [hy, h.pitch, hr, h.vel, h.span_bounds hy]

private lemma speed_unary {r x y : ℝ}
    (hx : x ∈ Icc (-0.97) 0.97) (hy : y ∈ Icc (-0.97) 0.97) (hr : r ∈ Icc (-1) 1) :
    |f.speed r x - f.speed r y| ≤ 1e6 * |x - y| := by
  wlog e : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge e)
  have sub := Icc_subset_Icc hy.1 hx.2
  obtain ⟨z, m, v⟩ := secant (f := f.speed r) (f' := _root_.deriv (f.speed r)) e fun z hz => by
    obtain ⟨_, d, _⟩ := h.deriv_speed (sub hz) hr
    rwa [d.deriv]
  obtain ⟨_, d, l⟩ := h.deriv_speed (sub m) hr
  rw [v, d.deriv, abs_mul]
  exact mul_le_mul_of_nonneg_right l (abs_nonneg _)

lemma speed_lip [Zoom] {x y r s : K} (hx : |x| < 0.97) (hy : |y| < 0.97) :
    |r| < 1 → |f.speedK r x - f.speedK s y| ≤ 1e6 * |x - y| + 4 * |r - s| := by
  have : |x| < 0.97 → |y| < 0.97 → |r| < 1 →
      |f.speedK r x - f.speedK s y| ≤ 1e6 * |x - y| + 4 * |r - s| := by
    ferry [x, y, r, s] via [speed_reads]
    · intro x y r s hx hy hr
      have hy := abs_le.mp hy.le
      apply le_trans (abs_sub_le _ (f.speed r y) _)
      refine add_le_add (h.speed_unary (abs_le.mp hx.le) hy (abs_le.mp hr.le)) ?_
      rw [speed, speed, slope_sub, f.orbit_label, f.orbit_label, abs_mul]
      exact mul_le_mul_of_nonneg_right (h.gain_box hy) (abs_nonneg _)
    all_goals assumption
  exact this hx hy

end Plate.Ready

namespace Mercury

open Zinc Bay

/-! ### Geographic predicates -/

variable [Zoom]

section Data
variable [Grain]
variable (h : Hall K) (wire : K → K) (i : Track) (x : KV 4)

abbrev crownGap := board.head i (h.R x) (y x)
abbrev heelGap := board.foot i (h.R x) (y x)
abbrev sweep := (plate i).speedK (h.R x) (y x)

/-- The smaller geographic aperture depth. -/
def margin := min (crownGap h i x) (heelGap h i x)

/-- Identifies the tighter aperture. -/
def badge := decide (crownGap h i x ≤ heelGap h i x)

/-- Arch clearance. -/
def archGap := h.R x - dock wire (y x)

/-- Gate clearance. -/
def clearance :=
  if i = 0 then archGap h wire x else min (archGap h wire x) (y x - 0.47)

/-- In the corridor. -/
structure Aboard : Prop where
  margin : -p ≤ margin h i x
  clearance : 0 ≤ clearance h wire i x

variable [Request] [Design] [Block]

/-- Geographic coverage to get our solid inclusion. -/
def Strong :=
  p ^ 39 ≤ margin h i x ∧ 300 * stripe h ≤ clearance h wire i x

/-- Single inequality position: ample gate clearance and a tight edge. For contacts. -/
structure Clear : Prop where
  depth : margin h i x ∈ Icc (-(p ^ 17)) (p ^ 36)
  ample : 500 * stripe h ≤ clearance h wire i x
  edge : i ≠ 0 → badge h i x
  inlet : i ≠ 0 → 0.479 ≤ y x

/-- Focus of a contact. Better than `Clear`, to trade off for nudges. -/
structure Focus : Prop where
  depth : margin h i x ∈ Icc (-(p ^ 18)) (p ^ 39)
  ample : 1e4 * stripe h ≤ clearance h wire i x
  edge : i ≠ 0 → badge h i x
  inlet : i ≠ 0 → 0.48 ≤ y x

end Data

/-- Fixed geography with its witnessing gate. -/
structure Geography [Request] [Design] [Block] [Grain]
    (h : Hall K) (wire : K → K) : Prop where
  tiny : Tiny h
  curve : ∃ g : Gate, wire = g.rail

section

variable (h : Hall K) (wire : K → K) (i : Track) (x : KV 4)

lemma y_lat : |y x| < 0.97 := by klinear (expand := [y]) [crownYK_bounds (lat x)]

lemma y_abs : |y x| = y x := abs_of_nonneg (crownYK_bounds _).1

lemma gate_test :
    clearance h wire i x ≤ archGap h wire x ∧
    (i ≠ 0 → clearance h wire i x ≤ y x - 0.47) ∧
    (clearance h wire i x = archGap h wire x ∨
      (i ≠ 0 ∧ clearance h wire i x = y x - 0.47)) := by
  unfold clearance
  split
  · exact ⟨le_rfl, by intro; contradiction, Or.inl rfl⟩
  · exact ⟨min_le_left .., fun _ => min_le_right ..,
      (min_choice ..).imp_right (And.intro (by assumption))⟩

lemma zero_gate : clearance h wire 0 x = archGap h wire x := rfl

variable [Grain]

lemma badge_iff : badge h i x ↔ crownGap h i x ≤ heelGap h i x := by simp [badge]

lemma sum_depths : p ^ 3 ≤ crownGap h i x + heelGap h i x :=
  board.depth_gap ..

lemma roof_depth :
    (crownGap h i x ≤ board.topK i (y x) - h.R x ∧
      board.topK i (y x) - h.R x ≤ 4 * crownGap h i x) ∨
    (4 * crownGap h i x ≤ board.topK i (y x) - h.R x ∧
      board.topK i (y x) - h.R x ≤ crownGap h i x) :=
  board.roof_depth i (y_lat x) _

end

variable [Grain]

lemma Aboard.gap {h wire i x} (a : Aboard h wire i x) : 0 ≤ archGap h wire x :=
  a.clearance.trans (gate_test ..).1

variable [Request] [Design] [Block]

lemma Geography.stripes {h wire} (g : Geography h wire) :
    stripe h = h.d ^ s 621 ∧ 0 < stripe h :=
  ⟨rfl, g.tiny.stripe_pos⟩

/-- For these corridors: simple inequality chaining with the scales hierarchy. -/
scoped macro &"deckhand" r:(&" report")? ppSpace g:term:max
    " [" hs:term,* "]" : tactic => do
  let h ← `(Geography.stripes $g)
  let hs := hs.getElems.push h
  `(tactic| buoy $[report%$r]? (expand := [margin]) (Geography.tiny $g) [$hs,*])

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
variable {i j : Track} {x : KV 4}
include g

lemma strong_aboard (a : Strong h wire i x) : Aboard h wire i x := by
  constructor <;> deckhand g [a.1, a.2]

lemma aboard (a : Clear h wire i x) : Aboard h wire i x := by
  constructor <;> deckhand g [a.depth, a.ample]

lemma clear (a : Focus h wire i x) : Clear h wire i x := by
  refine ⟨?_, ?_, a.edge, fun m => le_trans (by norm_num) (a.inlet m)⟩
  · deckhand g [a.depth]
  · deckhand g [a.ample]

lemma berth (n : -p ≤ margin h i x) : board.Berth i (h.R x) (y x) := by
  refine ⟨y_lat x, ?_, ?_⟩ <;> deckhand g [n]

lemma room (a : Aboard h wire i x) :
    y x < 0.93 ∧ h.R x ∈ Icc 0.021 0.2401 ∧
    (i ≠ 0 → 0.47 ≤ y x ∧ h.R x ≤ 0.212) := by
  obtain ⟨t, rfl⟩ := g.curve
  have b := g.berth a.margin
  have c : 0 ≤ sill i t (h.R x) (y x) := a.clearance
  klinear [b.on t (le_trans (by norm_num) c), b.cap, b.bound, a.clearance,
    gate_test h t.rail i x]

lemma bounds (a : Aboard h wire i x) : |h.R x| < 1 ∧ y x ≤ 0.95 := by
  klinear [g.room a]

lemma front (a : Aboard h wire i x) (w : archGap h wire x ≤ 1e-5) :
    y x ∈ Icc 0.38 0.93 := by
  obtain ⟨t, rfl⟩ := g.curve
  klinear (expand := [archGap]) [w, (g.berth a.margin).roomy t, y_abs x, g.room a]

lemma roomy_gap (c : crownGap h i x ≤ 1e-5) (n : -p ≤ margin h i x) (b : y x ≤ 0.918) :
    0.0002 ≤ archGap h wire x := by
  obtain ⟨t, rfl⟩ := g.curve
  exact (g.berth n).end_top t c (by rwa [y_abs])

lemma speed (w : -p ≤ margin h i x) :
    |sweep h i x| ≤ 25 ∧ (0.38 ≤ y x → sweep h i x ∈ Icc (-2) (-0.1)) :=
  ⟨(g.berth w).slope_bound, fun hy => ((g.berth w).speeds hy).1⟩

/-! ### Tight edges -/

section
variable (c : Clear h wire i x)
include c

lemma tight : (badge h i x → crownGap h i x = margin h i x ∧ p ^ 4 ≤ heelGap h i x) ∧
    (¬ badge h i x → heelGap h i x = margin h i x ∧ p ^ 4 ≤ crownGap h i x) := by
  deckhand g [c.depth, badge_iff h i x, sum_depths h i x]

lemma low (a : ¬ badge h i x) : y x < 0.42 := by
  have : i = 0 := by by_contra e; exact a (c.edge e)
  subst i
  obtain ⟨t, rfl⟩ := g.curve
  have b := g.aboard c
  exact (le_abs_self _).trans_lt ((g.berth b.margin).edge t
    (by deckhand g [a, g.tight c, c.depth]) (by klinear (expand := [archGap]) [b.gap]))

lemma high (a : badge h i x) (w : archGap h wire x ≤ 1e-5) : 0.918 < y x := by
  by_contra! u
  have := g.roomy_gap (by deckhand g [a, g.tight c, c.depth]) (g.aboard c).margin u
  klinear [this, w]

lemma top_of (m : 0.42 ≤ y x) : badge h i x := by
  by_contra u
  exact m.not_gt (g.low c u)

lemma radial_tight (a : badge h i x) : |h.R x - board.topK i (y x)| < p ^ 6 := by
  deckhand g [a, g.tight c, c.depth, roof_depth h i x]

end

/-! ### From one track to its neighbor

Top heights all differ very little (much less than any track's
thickness). Thus, near one top height, if one track wins,
it gives coverage by a core.
-/

lemma roof_diff (x : KV 4) (i j : Track) :
    |board.topK i (y x) - board.topK j (y x)| ≤ 22 * p ^ 4 := by
  deckhand g [board.nearK (y_lat x) i, board.nearK (y_lat x) j]

lemma bridge_leads (m : i ≠ 0) (t : y x ≤ 0.48) :
    board.topK i (y x) + 0.00009 * p ^ 4 ≤ board.topK 0 (y x) := by
  deckhand g [(board.changeK (y_lat x) i m).2, t]

lemma mate_leads (m : i ≠ 0) (t : 0.4902 ≤ y x) :
    board.topK 0 (y x) + 0.00009 * p ^ 4 ≤ board.topK i (y x) := by
  deckhand g [(board.changeK (y_lat x) i m).1, t]

lemma neighbor (c : Clear h wire i x) (t : badge h i x)
    (e : board.topK i (y x) + 0.5 * p ^ 6 ≤ board.topK j (y x)) :
    Strong h wire j x := by
  constructor
  · have a : |h.R x - board.topK i (y x)| ≤ p ^ 7 := by
      deckhand g [t, g.tight c, c.depth, roof_depth h i x]
    deckhand g [a, e, roof_depth h j x, sum_depths h j x, g.roof_diff x i j]
  · have m : j ≠ 0 → 0.479 ≤ y x := by
      intro hj
      by_cases mi : i = 0
      · subst i; deckhand g [e, g.bridge_leads (x := x) hj]
      exact c.inlet mi
    deckhand g [m, c.ample, gate_test h wire i x, gate_test h wire j x]

lemma stretch (c : Clear h wire i x) (t : badge h i x)
    (void : ∀ j, ¬ Strong h wire j x) : board.stretchK (y x) i := by
  have a (j) : board.topK j (y x) < board.topK i (y x) + 0.5 * p ^ 6 :=
    lt_of_not_ge fun e => void j (g.neighbor c t e)
  exact board.on_stretchK (y_lat x) (fun _ => ⟨fun _ => a _, fun _ => a _⟩)

/-- The mate's inlet latitude or bottom edge is buried in
the bridge (or already at the arch). -/
lemma shelter (m : i ≠ 0) (n : -(p ^ 9) ≤ margin h i x)
    (k : y x ≤ 0.48 ∨ heelGap h i x ≤ p ^ 9) :
    p ^ 5 ≤ margin h 0 x := by
  have s : crownGap h 0 x + heelGap h 0 x = 0.168 := by
    klinear (expand := [crownGap, heelGap, Board.head, Board.foot]) [board.hi_zero, board.lo_zero]
  deckhand g [s, n, k, g.bridge_leads (x := x) m, board.mate_gap i (h.R x) (y x) m,
    roof_depth h i x, roof_depth h 0 x, g.roof_diff x i 0]

lemma duty (n : -(p ^ 9) ≤ margin h i x)
    (e : clearance h wire i x ≤ 300 * stripe h ∨ (i ≠ 0 ∧ heelGap h i x ≤ p ^ 9))
    (gap : 1e4 * stripe h ≤ archGap h wire x) :
    i ≠ 0 ∧ p ^ 5 ≤ margin h 0 x := by
  have m : i ≠ 0 ∧ (y x ≤ 0.48 ∨ heelGap h i x ≤ p ^ 9) := by
    deckhand g [e, gap, gate_test h wire i x]
  exact ⟨m.1, g.shelter m.1 n m.2⟩

/-- Neither arch nor bridge is covering the contact;
get a focus of this track if its own core cannot be used. -/
lemma focus (n : -(p ^ 18) ≤ margin h i x)
    (gap : 1e4 * stripe h ≤ archGap h wire x)
    (vb : ¬ Strong h wire 0 x) (v : ¬ Strong h wire i x) :
    Focus h wire i x := by
  have k (m : i ≠ 0) : ¬ (y x ≤ 0.48 ∨ heelGap h i x ≤ p ^ 9) := by
    intro a
    have t := g.shelter m (by deckhand g [n]) a
    apply vb
    exact ⟨by deckhand g [t], by deckhand g [gap, zero_gate h wire x]⟩
  have c : 1e4 * stripe h ≤ clearance h wire i x := by
    deckhand g [gap, k, gate_test h wire i x]
  have d : margin h i x ≤ p ^ 39 := by
    by_contra! a
    exact v ⟨a.le, by deckhand g [c]⟩
  exact ⟨⟨n, d⟩, c, by deckhand g [k, d, badge_iff h i x], by klinear [k]⟩

lemma early (c : Clear h wire 0 x) (t : badge h 0 x)
    (m : i ≠ 0) (head : crownGap h i x ≤ 3 * p ^ 6) :
    y x < 0.4902 := by
  deckhand g [t, g.radial_tight c t, g.mate_leads (x := x) m, head, roof_depth h i x]

lemma chest (r : 0.108 ≤ h.R x) (ht : h.R x ≤ ridgeK 0.24 (y x) - 0.0001) :
    Strong h wire 0 x ∧ p ^ 6 ≤ margin h 0 x := by
  obtain ⟨t, rfl⟩ := g.curve
  have depth : p ^ 6 ≤ margin h 0 x := by
    rw [← board.topK_zero] at ht
    deckhand g [r, ht, board.bank_all (y x),
      board.floor_depth 0 (y_lat x) (h.R x), roof_depth h 0 x]
  have path : 0.01 ≤ clearance h t.rail 0 x := by
    rw [zero_gate, archGap]
    klinear [r, t.dock_box (y x)]
  exact ⟨by constructor <;> deckhand g [depth, path], depth⟩

end Geography

/-! ### Stability -/

structure Nudge (h : Hall K) (δ : K) (w x : KV 4) : Prop where
  latitude : |y w - y x| ≤ 1000 * δ
  radial : |h.R w - h.R x| ≤ δ

section
omit [Request] [Design] [Block] [Grain]
variable {h : Hall K} {δ : K} {w x : KV 4}

lemma Nudge.mono {ε} (n : Nudge h δ w x) (e : δ ≤ ε) : Nudge h ε w x :=
  ⟨by klinear [n.latitude, e], n.radial.trans e⟩

end

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
variable {i : Track} {δ : K} {w x : KV 4}
include g

lemma sweep_nudge (a : Aboard h wire i x) (n : Nudge h δ w x) :
    |sweep h i w - sweep h i x| ≤ 2e9 * δ := by
  klinear [n.latitude, n.radial, (board.ready i).speed_lip (s := h.R w) (y_lat x)
    (y_lat w) (g.bounds a).1]

lemma progress_nudge (a : -p ≤ margin h i x) (n : Nudge h δ w x) :
    |crownGap h i w - crownGap h i x| ≤ 3e4 * δ ∧
    |heelGap h i w - heelGap h i x| ≤ 3e4 * δ := by
  unfold crownGap heelGap Board.head Board.foot
  klinear [n.latitude, n.radial, ((board.ready i).secRadius (r := h.R x) (s := h.R w)
    (y_lat x) (y_lat w) (by klinear [(g.berth a).label])).2]

lemma margin_nudge (a : -p ≤ margin h i x) (n : Nudge h δ w x) :
    |margin h i w - margin h i x| ≤ 3e4 * δ := by
  unfold margin
  klinear [g.progress_nudge a n]

lemma badge_nudge (a : Clear h wire i x) (n : Nudge h (p ^ 100) w x) :
    badge h i w = badge h i x := by
  apply Bool.eq_iff_iff.mpr
  deckhand g [badge_iff h i w, g.tight a, a.depth, g.progress_nudge (g.aboard a).margin n]

variable [ArcTheory] [IntegrationTheory]

lemma clearance_nudge (n : Nudge h δ w x) (i : Track) :
    |clearance h wire i w - clearance h wire i x| ≤ 2000 * δ := by
  obtain ⟨t, rfl⟩ := g.curve
  unfold clearance archGap
  split <;> klinear [n.latitude, n.radial, t.dock_lip (y w) (y x)]

omit [ArcTheory] [IntegrationTheory] in
lemma focus_nudge (f : Focus h wire i x) (n : Nudge h (p ^ 100) w x)
    (c : 500 * stripe h ≤ clearance h wire i w) :
    Clear h wire i w := by
  refine ⟨?_, c, (g.badge_nudge (g.clear f) n).symm ▸ f.edge, ?_⟩
  · deckhand g [g.margin_nudge (g.aboard (g.clear f)).margin n, f.depth]
  · deckhand g [f.inlet, n.latitude]

lemma focus_small (f : Focus h wire i x) (n : Nudge h (h.d ^ s 623) w x) :
    Clear h wire i w :=
  g.focus_nudge f (n.mono (by deckhand g []))
    (by deckhand g [f.ample, g.clearance_nudge n i])

end Geography

/-! ### High contacts and roof coverage -/

variable [Peaks]

/-- The ridge and a dominance fact coming from wall geometry. -/
structure Crowned (h : Hall K) (wire : K → K) : Prop extends Geography h wire where
  mid (x : KV 4) : Peaks.mid.k |lat x| = max (board.topK 0 (y x)) (board.topK 1 (y x))
  late {x : KV 4} : K.real board.y₁ - 3 * p ≤ y x → Peaks.mid.k |lat x| + p ≤ Zinc.peak x

omit [Request] [Design] [Block] in
lemma ridge_mid [Mounts] (x : KV 4) :
    Peaks.mid.k |lat x| = max (board.topK 0 (y x)) (board.topK 1 (y x)) := by
  rw [Mounts.eq]
  change peakK board.p (crownYK |lat x|) = _
  rw [crownYK_abs, board.peakK]
  rfl

namespace Crowned

variable {h : Hall K} {wire} (c : Crowned h wire) {x : KV 4}
include c

omit [Request] [Design] [Block] c in
lemma mid_le (x : KV 4) : Peaks.mid.k |lat x| ≤ Zinc.peak x :=
  le_max_of_le_left (le_max_left ..)

lemma two_three (e : y x < K.real board.y₁ - 3 * p) :
    board.topK 2 (y x) ≤ Zinc.peak x - 0.5 * p ^ 6 ∧
    board.topK 3 (y x) ≤ Zinc.peak x - p ^ 6 := by
  have e₂ : y x < K.real (board.turn 1) - K.real board.p := by
    change _ < K.real board.y₁ - _
    deckhand c.toGeography [e]
  have e₃ : y x < K.real (board.turn 2) - K.real board.p := by
    change _ < K.real board.y₂ - _
    deckhand c.toGeography [e, board.loc₁, board.loc₂]
  have a : board.topK 2 (y x) ≤ board.topK 1 (y x) - 0.5 * p ^ 6 :=
    (board.sandwichK (y_lat x) 1).2 e₂
  have b : board.topK 3 (y x) ≤ board.topK 2 (y x) - 0.5 * p ^ 6 :=
    (board.sandwichK (y_lat x) 2).2 e₃
  klinear [a, b, c.mid x, mid_le x]

lemma late_beats (l : K.real board.y₁ - 3 * p ≤ y x) (i : Track) :
    board.topK i (y x) ≤ Zinc.peak x - p ^ 2 := by
  deckhand c.toGeography [c.roof_diff x i 0, c.mid x, c.late l]

lemma dominates (i : Track) (x : KV 4) : board.topK i (y x) ≤ Zinc.peak x := by
  rcases lt_or_ge (y x) (K.real board.y₁ - 3 * p) with e | l
  · rcases Board.tracks i with rfl | rfl | rfl | rfl <;>
      deckhand c.toGeography [c.two_three e, c.mid x, mid_le x]
  deckhand c.toGeography [c.late_beats l i]

lemma first_two {i : Track} (n : Zinc.peak x - p ^ 8 ≤ board.topK i (y x)) :
    (i = 0 ∨ (i = 1 ∧ 0.4899 ≤ y x)) ∧ y x ≤ 0.567 := by
  have e : y x < K.real board.y₁ - 3 * p := by
    by_contra! l
    deckhand c.toGeography [c.late_beats l i, n]
  refine ⟨?_, by deckhand c.toGeography [e, board.loc₁]⟩
  rcases Board.tracks i with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · refine .inr ⟨rfl, ?_⟩
    deckhand c.toGeography [n, (board.changeK (y_lat x) 1 (by decide)).2, c.dominates 0 x]
  · deckhand c.toGeography [n, c.two_three e]
  · deckhand c.toGeography [n, c.two_three e]

/-- Near the peak our corridor has a comfortable clearance
and is restricted to the two relevant top edges. -/
lemma near {i : Track} (k : Zinc.peak x - p ^ 9 ≤ h.R x)
    (n : -(p ^ 9) ≤ margin h i x) :
    0.0002 ≤ clearance h wire i x ∧ badge h i x ∧
    (i = 0 ∨ (i = 1 ∧ 0.4899 ≤ y x)) ∧ y x ≤ 0.567 := by
  have a := c.first_two (i := i) (x := x) (by deckhand c.toGeography [k, n, roof_depth h i x])
  have s : crownGap h i x ≤ p ^ 9 := by
    deckhand c.toGeography [k, c.dominates i x, roof_depth h i x]
  refine ⟨?_, by deckhand c.toGeography [s, badge_iff h i x, sum_depths h i x], a⟩
  have r : 0.0002 ≤ archGap h wire x := by
    apply c.roomy_gap (i := i) <;> deckhand c.toGeography [s, n, a]
  klinear [gate_test h wire i x, a, r]

lemma owns (o : owner h x = .bridge) :
    Zinc.peak x = Peaks.mid.k |lat x| ∧ y x ≤ 0.567 := by
  have e : Zinc.peak x = Peaks.mid.k |lat x| := by
    unfold owner at o
    split at o; contradiction
    split at o
    next t => exact t.2
    · contradiction
  exact ⟨e, by deckhand c.toGeography [e, c.late (x := x), board.loc₁]⟩

lemma cover (o : owner h x = .bridge) (r : roof h x)
    (cut : Zinc.cut x = Zinc.peak x - p ^ 30) :
    ∃ i : Track, 0.0002 ≤ clearance h wire i x ∧
      0.1 * h.d ^ s 271.7 ≤ margin h i x := by
  obtain ⟨i, e⟩ : ∃ i, Zinc.peak x = board.topK i (y x) := by
    rw [(c.owns o).1, c.mid]
    rcases max_choice (board.topK 0 (y x)) (board.topK 1 (y x)) with e | e <;> exact ⟨_, e⟩
  have w : 0.1 * h.d ^ s 271.7 ≤ margin h i x := by
    deckhand c.toGeography [e, r.1, r.2, cut, sum_depths h i x, roof_depth h i x]
  exact ⟨i, (c.near (by deckhand c.toGeography [r.1, cut]) (by deckhand c.toGeography [w])).1, w⟩

end Crowned
end Mercury

end Corridors

/-!
## Single-pose economics

We organize here some recurring estimates of a single pose's valuation.
Each edge has a normalized score, itself clamped to [-70,30].
We work out stability under price-small changes, by scale estimates that
hold uniformly, including at the grazing edge.

`Mercury.Fresh` collects the data about one day that we'll be using,
independent of motions between years or details about who is querying.
-/

section Scores

open ZoomCalc.Cart

namespace Mercury

open Silo Zinc

/-! ### Arithmetic of valuation -/

variable [Zoom]

/-- Clamp with displacement. `D/E = 50` exactly tracks the zero
of this value; large values are good. -/
def rate (a : K) : K := min 30 (max (-70) (a - 50))

lemma rate_bounds (a : K) : rate a ∈ Icc (-70) 30 := by unfold rate; klinear

lemma rate_min (a b : K) : rate (min a b) = min (rate a) (rate b) := by unfold rate; klinear

lemma rate_bound {x a : K} (h : -70 < a) (v : a ≤ rate x) : a + 50 ≤ x := by
  klinear (expand := [rate]) [h, v]

lemma rate_full {x : K} (h : 80 ≤ x) : rate x = 30 := by
  klinear (expand := [rate]) [h]

lemma rate_full_ratio {d e : K} (p : 0 < e) (h : 80 * e ≤ d) : rate (d / e) = 30 :=
  rate_full ((le_div_iff₀ p).mpr h)

lemma rate_scale {e : K} (ep : 0 < e) (d : K) :
    rate (d / e) * e = min (30 * e) (max (-70 * e) (d - 50 * e)) := by
  rw [rate, min_mul_of_nonneg _ _ ep.le, max_mul_of_nonneg _ _ ep.le, sub_mul,
    div_mul_cancel₀ _ ep.ne']

lemma high_rate {x y : K} (k : High 0 (x - y)) : High 0 (rate x - rate y) :=
  k.of_abs_le (by klinear (expand := [rate]))

lemma high_min {x y a b : K} (h : High 0 (x - y)) (k : High 0 (a - b)) :
    High 0 (min x a - min y b) :=
  (h.abs.add k.abs).of_abs_le (by klinear)

/-- Stable even for large quotients since we clipped:
measure numerator and denominator movements both against E.
We compare after multiplying back by each respective E. -/
lemma high_ratio {d d' e e' : K} {s : ℝ}
    (p : 0 < e) (p' : 0 < e') (low : Low s e)
    (hd : High s (d' - d)) (he : High s (e' - e)) :
    High 0 (rate (d' / e') - rate (d / e)) := by
  have k : High s (rate (d' / e') * e' - rate (d / e) * e) := by
    rw [rate_scale p' _, rate_scale p _]
    have h := he.abs.mul_price (Price.ofNat 100)
    rw [add_zero] at h
    change High s (|e' - e| * 100) at h
    exact (hd.abs.add h).of_abs_le (by klinear)
  have a := he.mul_price ((Price.ofNat 100).of_abs_le (show |rate (d' / e')| ≤ |100| by
    klinear [rate_bounds (d' / e')]))
  rw [add_zero, mul_comm, mul_sub] at a
  have x := (a.sub_symm.sub_trans k).div low
  rwa [← sub_mul, mul_div_cancel_right₀ _ p.ne', sub_self] at x

variable [Request] [Design] [Forecast] [Block] [Grain]

section Data
variable (b : Brochure) (i : Track)

/-- Charge, whether or not we are using the special wide upper chamber valuation. -/
def pay (wide k : Bool) (v : K) (q : KV 4) :=
  if wide ∧ i ≠ 0 then gamma b.hall else edgeE i b k v q

def face (wide k : Bool) (v : K) (q : KV 4) :=
  rate (edgeD i b k v q / pay b i wide k v q)

/-- Label valuation before considering either end of the corridor. -/
def portion (wide : Bool) (v : K) (q : KV 4) :=
  min (face b i wide true v q) (face b i wide false v q)

lemma face_along (wide k : Bool) (v : K) {q r : KV 4} (j : ∀ l, l ≠ 3 → q l = r l) :
    face b i wide k v q = face b i wide k v r := by
  obtain ⟨d, e⟩ := edge_along i b k v j
  simp only [face, pay, d, e]

lemma portion_along (wide : Bool) (v : K) {q r : KV 4} (j : ∀ l, l ≠ 3 → q l = r l) :
    portion b i wide v q = portion b i wide v r :=
  congrArg₂ min (face_along _ _ _ _ _ j) (face_along _ _ _ _ _ j)

variable [Tube]

/-- Predicted valuation at the pin. -/
def award (e wide : Bool) (v : K) (q : KV 4) :=
  min (portion b i wide v q) (rate (gate i b e v q - 30))

lemma award_eq (e wide : Bool) (v : K) (q : KV 4) :
    award b i e wide v q =
      rate (min (min (topD i b v q / pay b i wide true v q)
        (botD i b v q / pay b i wide false v q)) (gate i b e v q - 30)) := by
  rw [rate_min, rate_min]; rfl

lemma award_face (e wide k : Bool) (v : K) (q : KV 4) :
    award b i e wide v q ≤ face b i wide k v q := by
  cases k <;> klinear (expand := [award, portion])

variable {b i}

lemma award_gate {e wide : Bool} {v : K} {q : KV 4} {a : K} (k : -70 < a)
    (u : a ≤ award b i e wide v q) :
    a + 80 ≤ gate i b e v q := by
  klinear (expand := [award, rate]) [u, k]

lemma award_portion {e : Bool} {v : K} {q : KV 4}
    (g : 110 ≤ gate i b e v q) (wide : Bool) :
    award b i e wide v q = portion b i wide v q := by
  unfold award
  rw [rate_full (by klinear [g])]
  exact min_eq_left ((min_le_left ..).trans (rate_bounds _).2)

end Data

variable [Tube]

structure Fresh (b : Brochure) (dw : ℝ) (μ : K) : Prop
    extends Aeon.Season dw μ b, Locale b where
  lamp : ∃ w, ∀ i, Lantern.Glows (stick i) b w
  clock : μ ≤ 1

namespace Fresh

open Wallet

variable {b : Brochure} {dw : ℝ} {μ : K} (f : Fresh b dw μ)
include f

/-! ### Fees

In particular, we'll sometimes allow changes priced above 10 times the
"deep" fee (less demanding than even `awl`). It affords easy comparisons
of movements at various distances, even cost measured against a retreat.
-/

lemma deep_pos : 0 < b.slip.fee.deep := by eprice [f.card.deep_lb, f.dw_nn]

lemma stripe_low : Low (dw * s 621) (stripe b.hall) := (f.coins.d.pow _).low

lemma step_cost : dw * s 635 < b.slip.fee.deep := by eprice [f.card.deep_lb, f.dw_nn]

lemma radial_low : Low (dw * s 400) b.hall.s := by
  intro k
  have v := k.abs_lt (f.coins.d.pow (s 400)).low
  klinear [v, f.tiny.s_lo, pow_pos f.tiny.d_pos (s 400)]

lemma allowance : 10 * b.slip.fee.deep < b.slip.old := by
  eprice [f.deep_pos, f.card.deep_finer, f.card.finer_old]

lemma allowance_x : 10 * b.slip.fee.deep < b.slip.x := by
  eprice [f.allowance, f.card.rate, f.deep_pos]

lemma depth_cost : 10 * b.slip.fee.deep < Lantern.depth b := by
  unfold Lantern.depth
  eprice [f.allowance_x, f.deep_pos]

lemma awl_cost : 10 * b.slip.fee.deep < awl b := by
  unfold awl
  split
  · eprice [f.allowance_x, f.deep_pos]
  · eprice [f.allowance, f.deep_pos]

lemma jacket_cost {r : Role} (hr : r ≠ .pole) {x y}
    (j : jacket b r x y) : High (10 * b.slip.fee.deep) (y - x) := by
  rcases j with v | ⟨e, v, _⟩
  · exact v.high (by eprice [f.allowance_x, f.deep_pos])
  · rw [ite_eq_right hr] at v
    exact high_prod_iff.mpr ⟨by simp [e], v.high f.awl_cost⟩

lemma past_cost : dw * s 272 < b.slip.fee.past :=
  f.card.past_lb

/-! ### Widths -/

lemma gamma_pos : 0 < gamma b.hall := pow_pos f.tiny.d_pos _

lemma gamma_low : Low (dw * s 272) (gamma b.hall) :=
  (f.coins.d.pow _).low

section
variable (i : Track) (wide k : Bool)

lemma pay_pos (v q) : 0 < pay b i wide k v q := by
  unfold pay
  split
  · exact f.gamma_pos
  exact f.edge_pos i k v q

lemma pay_low (v q) : Low (burden i b) (pay b i wide k v q) := by
  unfold pay
  split
  · exact f.gamma_low.mono (f.past_cost.trans (f.burden_past i)).le
  exact f.edge_low i k v q

lemma pay_small (v q) : pay b i wide k v q ≤ b.hall.d ^ s 272 := by
  unfold pay
  split
  · exact le_rfl
  exact f.edge_small ..

lemma edge_discount (v q) : edgeE i b k v q ≤ gamma b.hall / 1000 := by
  have u := ((f.edge_high i k v q).mul_price (Price.ofNat 1000)).mono
    (show dw * s 272 ≤ _ by eprice [f.past_cost])
  have v : |edgeE i b k v q * 1000| < |gamma b.hall| := u.abs_lt f.gamma_low
  klinear [v, f.gamma_pos]

variable [GenericTheory] [ArcTheory] [IntegrationTheory] {v w : K} {q r : KV 4}

lemma pay_high {l} (vw : High l (w - v)) (step : High l (r - q)) :
    High l (pay b i wide k w r - pay b i wide k v q) := by
  unfold pay
  split
  · rw [sub_self]; exact High.zero
  exact f.edgeE_high i k vw step

lemma face_step
    (vw : High (burden i b) (w - v)) (step : High (burden i b) (r - q)) :
    High 0 (face b i wide k w r - face b i wide k v q) :=
  high_ratio (f.pay_pos ..) (f.pay_pos ..) (f.pay_low i wide k v q)
    (f.edgeD_high i k vw step) (f.pay_high i wide k vw step)

lemma portion_step (vw : High (burden i b) (w - v)) (step : High (burden i b) (r - q)) :
    High 0 (portion b i wide w r - portion b i wide v q) :=
  high_min (f.face_step i wide true vw step) (f.face_step i wide false vw step)

lemma award_step (vw : High b.slip.fee.deep (w - v)) (step : High b.slip.fee.deep (r - q))
    {e} (gv : High 0 (gate i b e w r - gate i b e v q)) :
    High 0 (award b i e wide w r - award b i e wide v q) :=
  high_min (f.portion_step i wide (vw.mono (f.burden_deep i).le)
    (step.mono (f.burden_deep i).le)) (high_rate (by simpa only [sub_sub_sub_cancel_right]))

end

variable {i : Track} {v : K} {q : KV 4} {wide e : Bool}

/-! ### Award thresholds -/

lemma claim (k : Bool) {a : K} (t : -70 < a) (h : a ≤ award b i e wide v q) :
    (a + 50) * pay b i wide k v q ≤ edgeD i b k v q :=
  (le_div_iff₀ (f.pay_pos ..)).mp (rate_bound t (h.trans (award_face ..)))

lemma faces (h : -70 < award b i e wide v q) :
    -20 * b.hall.d ^ s 272 ≤ topD i b v q ∧ -20 * b.hall.d ^ s 272 ≤ botD i b v q := by
  have a (k : Bool) : -20 * b.hall.d ^ s 272 ≤ edgeD i b k v q := by
    have r := f.claim k h le_rfl
    apply le_trans _ r
    exact le_trans (mul_le_mul_of_nonpos_left (f.pay_small i wide k v q) (by norm_num))
      (mul_le_mul_of_nonneg_right (by klinear [h]) (f.pay_pos ..).le)
  exact ⟨a true, a false⟩

lemma award_claim (k : Bool) (h : -12 ≤ award b i e false v q) :
    38 * edgeE i b k v q ≤ edgeD i b k v q := by
  have a := f.claim k (by norm_num) h
  rw [show (-12 : K) + 50 = 38 by norm_num] at a
  exact a

lemma face_full (k : Bool) (h : 80 * b.hall.d ^ s 272 ≤ edgeD i b k v q) (wide : Bool) :
    face b i wide k v q = 30 :=
  rate_full_ratio (f.pay_pos ..) (by klinear [h, f.pay_small i wide k v q])

lemma award_badge (g : 110 ≤ gate i b e v q) (k : Bool)
    (h : 80 * b.hall.d ^ s 272 ≤ edgeD i b (!k) v q) (wide : Bool) :
    award b i e wide v q = face b i wide k v q := by
  rw [award_portion g, portion]
  cases k
  · rw [f.face_full true h, min_eq_right]
    exact (rate_bounds _).2
  · rw [f.face_full false h, min_eq_left]
    exact (rate_bounds _).2

lemma award_full (g : 110 ≤ gate i b e v q)
    (ht : 80 * b.hall.d ^ s 272 ≤ topD i b v q)
    (hb : 80 * b.hall.d ^ s 272 ≤ botD i b v q) (wide : Bool) :
    award b i e wide v q = 30 := by
  rw [f.award_badge g true hb, f.face_full true ht]

lemma award_min (g : 60 ≤ gate i b e v q)
    (d : ∀ k, 38 * edgeE i b k v q ≤ edgeD i b k v q) :
    -20 ≤ award b i e false v q := by
  have a (k : Bool) : -12 ≤ face b i false k v q := by
    have h : (38 : K) ≤ edgeD i b k v q / pay b i false k v q :=
      (le_div_iff₀ (f.pay_pos ..)).mpr (d k)
    klinear (expand := [face, rate]) [h]
  klinear (expand := [award, portion, rate]) [a true, a false, g]

variable {w : K}

lemma clock_lip (e : Bool) (a : q ∈ (plate i).slab 0) (k : |w - v| ≤ 1) :
    size (run i b e w q - run i b e v q) ≤ |w - v| := by
  have id (x : KV 4) : shift 0 0 x = x := by simp [shift, vec4_eta]
  obtain ⟨_, l⟩ := f.lamp
  have d := ((l i).drift e).le (v := v) (w := w) (t := 0) (z := 0)
    (Or.inr ⟨le_rfl, by klinear, by klinear, k⟩) a
  rw [id, id] at d
  exact d.trans (mul_le_of_le_one_right (abs_nonneg _) (by buoy f.tiny))

lemma clock_step [GenericTheory] (e : Bool) (a : q ∈ (plate i).slab 0)
    (k : High b.slip.fee.deep (w - v)) :
    High b.slip.fee.deep (run i b e w q - run i b e v q) := by
  apply high_size.mp
  refine k.of_abs_le ?_
  rw [abs_of_nonneg (size_nonneg _)]
  apply f.clock_lip e a
  simpa using ((k.mono f.deep_pos.le).abs_lt ExactPrice.one.low).le

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma step {r} (a : q ∈ (plate i).slab 0) (u : r ∈ (plate i).slab 0)
    (k : High b.slip.fee.deep (w - v))
    (d : High b.slip.fee.deep (run i b e w r - run i b e v q)) :
    High b.slip.fee.deep (r - q) :=
  ((f.shape ..).high u a).mp (d.sub_trans (f.clock_step e a k).sub_symm)

end Fresh

/-! ### Pairing the days

For two days, a position reached from the two charts (same
unwrapping) comes from very nearly the same pose, even at the
resolution of yesterday's retreat width. Hence the **old** score
at the **new** pose is still a good reading of yesterday's score
(before gate). Also the apertures D for the two days, each read at
their own pose, agree at that resolution.
-/

structure FreshPair (y z : Brochure) (dw : ℝ) (μ : K) : Prop where
  before : Fresh y dw μ
  after : Fresh z dw μ
  abides (i : Track) : Lantern.Abides (stick i) y z
  change : Aeon.Evolving dw μ y z

namespace FreshPair

variable {y z : Brochure} {dw : ℝ} {μ : K} (g : FreshPair y z dw μ)
variable {i : Track} {e : Bool} {v : K} {q r : KV 4}
include g

/-- Retreat shrinks even between arbitrary labels. -/
lemma shrink (i : Track) (k : Bool) (v w : K) (q r : KV 4) :
    High 0 (edgeE i z k w r / edgeE i y k v q) := by
  simpa using (g.change.shrink i k ..).div (g.before.edge_low i k v q)

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (a : q ∈ (plate i).slab 0) (b : r ∈ (plate i).slab 0)
  (k : run i z e v r = run i y e v q)
include a b k

lemma close : High (burden i y) (r - q) := by
  apply ((g.after.shape i e v).high b a).mp
  rw [k]
  refine (((g.abides i).run e v a).high ?_).sub_symm
  linarith only [g.before.burden_deep i, g.before.depth_cost, g.before.deep_pos]

lemma change_portion :
    High 0 (portion y i false v q - portion y i false v r) :=
  g.before.portion_step i false (by simp) (g.close a b k).sub_symm

lemma drift (t : Bool) :
    High 0 ((edgeD i z t v r - edgeD i y t v q) / edgeE i y t v q) := by
  have h := (g.change.edge_move i t v r).sub_trans
    (g.before.edgeD_high i t (v := v) (by simp) (g.close a b k))
  simpa using h.div (g.before.edge_low i t v q)

end FreshPair

/-! ### Derivative of an aperture inequality

In launch coordinates: within tiny Lipschitz error we just have
constant minus second-index coordinate (measuring top; use
the opposite for bottom). Then `tip_rate` gives us the rule for
a spatial derivative over points instead of poses. It asks
only that the derivative pulls back correctly, not how we
evaluate the depth at the point; no issues of longitude seams
or multiple possible poses.
-/

/-- Reverse a bottom comparison to top orientation. -/
def tip (k : Bool) (x : K) : K := if k then x else -x

def amount (b : Brochure) (i : Track) (k : Bool) (α v : K) (q : KV 4) :=
  edgeD i b k v q - α * edgeE i b k v q

namespace Fresh

variable {b : Brochure} {dw : ℝ} {μ : K} (f : Fresh b dw μ)
variable [GenericTheory] [ArcTheory] [IntegrationTheory]
variable {α : K} (ah : α ∈ heights)
include f ah

private lemma tip_change (i : Track) (k : Bool) (v : K) (q r : KV 4) :
    |(tip k (amount b i k α v r) + r 2) - (tip k (amount b i k α v q) + q 2)| ≤
      (3 * b.hall.d ^ s 257) * size (r - q) := by
  have nn := size_nonneg (r - q)
  have cs : |v - v| ≤ size (r - q) := by simpa
  have ae : |α * edgeE i b k v r - α * edgeE i b k v q| ≤ b.hall.d ^ s 257 * size (r - q) := by
    rw [← mul_sub, abs_mul]
    apply (mul_le_mul (show |α| ≤ 100 by klinear (expand := [heights]) [ah])
      (f.retreat_lip f.tiny f.clock cs le_rfl i k) (abs_nonneg _) (by norm_num)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by buoy f.tiny) nn
  rw [mul_assoc]
  unfold amount
  cases k
  · simp [tip, edgeD, bottomD]
    klinear [ae]
  · have a := f.top_lip f.tiny f.clock cs (show size (r - q) ≤ _ from le_rfl) i
    rw [mul_assoc] at a
    simp [tip, edgeD]
    klinear [a, ae]

variable {i : Track} {k e : Bool} {v : K} {q : KV 4} {z : K}

private lemma tip_speed {w : KV 4} (p : HasDifZ (amount b i k α v) q w z) :
    |tip k z + w 2| ≤ (3 * b.hall.d ^ s 257) * size w := by
  have d : HasDifZ (fun q => tip k (amount b i k α v q)) q w (tip k z) := by
    cases k
    · exact p.neg
    · exact p
  rw [← size_k]
  apply Plate.Shape.lip_dif (d.add ((HasDifZ.id (x := q) (v := w)).apply 2))
  apply Filter.Eventually.of_forall
  intro r
  rw [size_k]
  exact f.tip_change ah i k v q r

/-- Estimate a spatial aperture velocity. Here `w` is the tangent in
unwrapped coordinates and `z` is the derivative at this tangent. We
assume that we know how the latter pulls back to derivatives in pose
coordinates. -/
lemma tip_rate [ElemTheory] (a : q ∈ (plate i).slab 2e-6) (w : KV 4)
    (dz : ∀ r, difZ (run i b e v) q r = w → HasDifZ (amount b i k α v) q r z)
    (wm : size w ≤ 2e6) :
    let x := run i b e v q
    let σ := (Wing.sign e : K)
    let y := σ * x 3
    let stretch := coshK ((plate i).spanK y)
    let glyph := (plate i).speedK (x 2) y * (σ * w 3) - w 2
    |tip k z * stretch - glyph| ≤ p ^ 50 := by
  intro x σ y stretch glyph
  have s := f.shape i e v
  have hy : |y| < 0.97 := (s.view (Plate.slab_mono (by norm_num) a)).lat
  -- Differentiate backwards to pose coordinates.
  let r := difZ ((plate i).root (run i b e v)) x w
  have rw' : difZ (run i b e v) q r = w := s.root_cancel a w
  have rr : size r ≤ 300 * 2e6 :=
    (s.root_diff_le a w).trans (by klinear [wm])
  -- The derivative for us just reads -r₂ up to small error.
  have d := (f.tip_speed ah (dz r rw')).trans
    (mul_le_mul_of_nonneg_left rr (by buoy f.tiny))
  -- Meanwhile -r₂ is computed by the glyph, up to stretch and small error.
  have rr' := s.rateRoot a (by norm_num) wm
  have rad : |(-glyph) / stretch - r 2| ≤ 300 * 2e6 * b.hall.d ^ ADS.s 280 := by
    unfold glyph
    rw [neg_sub]
    exact rr'.near (by decide : (2 : Fin 4) ≠ 1)
  have h : stretch ∈ Icc 1 4 := (board.ready i).stretchK hy
  have t : |tip k z + (-glyph) / stretch| ≤ p ^ 51 := by buoy f.tiny [d, rad]
  have n := mul_le_mul t (show |stretch| ≤ 4 by klinear [h]) (abs_nonneg _)
    (by buoy f.tiny)
  rw [← abs_mul, add_mul, div_mul_cancel₀ _ (by klinear [h])] at n
  buoy f.tiny [n]

end Fresh

/-! ### Comparing rates in a rescue -/

def brisk (b : Brochure) := b.hall.d ^ s 625 / b.slip.width.deep

def mild (b : Brochure) := 1000000000 / b.slip.width.wide

namespace Fresh

variable {b : Brochure} {dw : ℝ} {μ : K} (f : Fresh b dw μ)
include f

lemma brisk_pos : 0 < brisk b := div_pos (pow_pos f.tiny.d_pos _) f.card.stamps.deep.pos

lemma mild_pos : 0 < mild b := div_pos (by norm_num) f.card.stamps.wide.pos

lemma ratio : High 0 (mild b / brisk b) := by
  have d := f.card.stamps.deep
  have a : Low (dw * s 625 - b.slip.fee.deep) (brisk b) :=
    (f.coins.d.pow _).low.div d.price d.pos.ne'
  have c : Price (0 - b.slip.fee.wide) (mild b) := (Price.ofNat _).div f.card.stamps.wide.low
  apply ((c.high (show dw * s 625 - b.slip.fee.deep < _ by
    eprice [f.card.order, f.card.deep_lb, f.card.narrow_deep, f.dw_nn])).div a).mono
  simp

lemma mild_le (k : Bool) (v q) {x : K} (h : -1000000000 ≤ x) :
    -mild b ≤ x / edgeE 0 b k v q := by
  have le : b.slip.width.wide ≤ edgeE 0 b k v q := by
    cases k
    · exact le_rfl
    · exact f.floorE_ge f.taxed v q
  rw [neg_le, ← neg_div]
  exact div_le_div₀ (by klinear) (by klinear [h]) f.card.stamps.wide.pos le

end Fresh
end Mercury

end Scores

/-!
## Chart, position, award

To apply the coarse geometry to the slot economics we need
to know that the seats (the useful part of the chart)
coincide with the nominal corridor, to suitable accuracy.
We also have to know that useful seats remain in the chart,
even under all kinds of nudges to be used.

A `Grant` means a day that is fresh, and matches the fixed geography
as used in the main tests.
-/

section Charts

open ZoomCalc.Cart

namespace Mercury

open AxK Bay Silo Zinc

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Zoom]

/-- One day matching our geography. -/
structure Grant (h : Hall K) (wire : K → K) (dw : ℝ) (μ : K) (b : Brochure) : Prop
    extends Fresh b dw μ where
  hall : b.hall = h
  cable : rail b = wire

/-- At some chart position. -/
structure Seat (b : Brochure) (i : Track) (x : Room.Pin) (e : Bool) (q : KV 4) : Prop where
  cart_eq : cart b.hall.s (run i b e x.1 q) = x.2
  slab : q ∈ (plate i).slab 0
  viable : board.viable i (q 2)
  gate : 0 ≤ gate i b e x.1 q

lemma Seat.pin_eq {b i x e q} (m : Seat b i x e q) : pin i b e x.1 q = x :=
  Prod.ext rfl m.cart_eq

section

omit [Request] [Design] [Forecast] [Block] [Grain] [Tube]

lemma abs_wing (e : Bool) : |(Wing.sign e : K)| = 1 := by cases e <;> simp [Wing.sign]

lemma hand_wing (x : KV 4) : hand x = (Wing.sign (south x) : K) := by
  unfold hand
  cases south x <;> rfl

end

/-- Compatible unwrapping of a geographic location. -/
structure Frame (h : Hall K) (i : Track) (x : KV 4) (e : Bool) (z : KV 4) : Prop where
  spool : Spool h x z
  band : |z 3| < 0.96
  face : i ≠ 0 → 0.47 ≤ Wing.sign e * z 3

namespace Frame

variable [AxK.Theory] {h : Hall K} {i : Track} {x : KV 4} {e : Bool} {z : KV 4}
  (f : Frame h i x e z)
include f

section
omit [Request] [Design] [Forecast] [Block] [Grain] [Tube]

lemma compass : Compass h x := f.spool.compass f.band

lemma abs : |Wing.sign e * z 3| = y x := by
  rw [abs_mul, abs_wing, one_mul, f.spool.y_eq f.band]

lemma pole (m : i ≠ 0) : Wing.sign e * z 3 = y x :=
  (abs_of_nonneg (by klinear [f.face m])).symm.trans f.abs

lemma side (m : i ≠ 0) : e = south x := by
  have a := f.face m
  rw [← f.spool.lat, f.compass.signed, hand_wing] at a
  revert a
  cases e <;> cases south x <;> simp [Wing.sign] <;> klinear [y_nonneg x]

end

omit [Request] [Design] [Forecast] [Block] [Tube] in
lemma depths :
    board.head i (z 2) (Wing.sign e * z 3) = crownGap h i x ∧
    board.foot i (z 2) (Wing.sign e * z 3) = heelGap h i x := by
  unfold crownGap heelGap
  rw [f.spool.R_eq]
  by_cases m : i = 0
  · subst i
    rw [← f.abs, board.head_zero_abs, board.foot_zero_abs]
    exact ⟨rfl, rfl⟩
  · rw [f.pole m]
    exact ⟨rfl, rfl⟩

lemma gate_location
    {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure} (c : Grant h wire dw μ b)
    {v q} (hz : run i b e v q = z) :
    gate i b e v q = clearance h wire i x / stripe h := by
  rw [gate, hz, c.hall, c.cable]
  unfold gateWith clearance archGap dock
  dsimp only
  rw [f.abs, y_abs, f.spool.R_eq]
  split
  · rfl
  next m => rw [f.pole m]

end Frame

namespace Geography

omit [Forecast] [Tube]

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
  {i : Track} {x : KV 4} {e : Bool} (a : Aboard h wire i x)
include g a

lemma compass : Compass h x :=
  ⟨g.tiny.small_s, by klinear [g.bounds a], by klinear [g.bounds a]⟩

variable [AxK.Theory]

lemma frame {z} (s : Spool h x z) (k : i ≠ 0 → e = south x) :
    Frame h i x e z where
  spool := s
  band := by rw [← s.lat, (g.compass a).unsigned]; exact (g.compass a).band
  face m := by
    rw [k m, ← hand_wing, ← s.lat, (g.compass a).signed, ← mul_assoc, ← sq, ← sq_abs, hand_abs,
      one_pow, one_mul]
    exact ((g.room a).2.2 m).1

variable [GenericTheory] {δ : K} {x' : KV 4}

lemma nudge (s : Shifts h δ x' x) (d : δ ≤ 1e-7) :
    Nudge h δ x' x :=
  ⟨((g.compass a).shift (g.bounds a).2 (g.bounds a).1.le s d).2.2, s.radial⟩

omit [AxK.Theory] [GenericTheory] in
lemma south_same (m : i ≠ 0) (s : Shifts h δ x' x) (d : δ ≤ 1e-7) :
    south x' = south x :=
  (g.compass a).south_same (by klinear [g.room a, m])
    (by klinear [s.spatial 3 (by decide), d])

end Geography

namespace Grant

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Grant h wire dw μ b)
include c

lemma geo : Geography h wire := ⟨c.hall ▸ c.tiny, c.cable ▸ c.curves⟩

variable {i : Track} {x : Room.Pin} {e : Bool} {q : KV 4}

/-! ### Location of seats -/

section

variable (m : Seat b i x e q)
include m

lemma inside : q ∈ (plate i).slab 0.004 := (c.on m.slab m.viable m.gate).1

lemma frame : Frame h i x.2 e (run i b e x.1 q) := by
  obtain ⟨_, a, r, t⟩ := c.on m.slab m.viable m.gate
  exact ⟨⟨c.geo.tiny.small_s, by rw [← c.hall, m.cart_eq], by klinear [r], by klinear [a]⟩,
    a.trans (by norm_num), fun k => (t k).1⟩

variable [AxK.Theory]

lemma gate_location : gate i b e x.1 q = clearance h wire i x.2 / stripe h :=
  (c.frame m).gate_location c rfl

lemma gate_iff (k : K) :
    k ≤ gate i b e x.1 q ↔ k * stripe h ≤ clearance h wire i x.2 := by
  rw [c.gate_location m, le_div_iff₀ c.geo.stripes.2]

variable [GenericTheory]

lemma depths :
    |topD i b x.1 q - crownGap h i x.2| ≤ h.d ^ s 279 ∧
    |botD i b x.1 q - heelGap h i x.2| ≤ h.d ^ s 279 := by
  rw [← (c.frame m).depths.1, ← (c.frame m).depths.2, ← c.hall]
  exact c.geographic c.tiny i e x.1 (c.shape ..) m.slab

end

variable [AxK.Theory]

/-! ### Chairs available -/

section

variable {z : KV 4} (a : Aboard h wire i x.2) (f : Frame h i x.2 e z)
include a f

private lemma vacant_label {k} (d : |(plate i).prompt (Wing.sign e) z 2 - k| ≤ b.hall.d ^ s 280) :
    board.viable i k := by
  change |(plate i).labelK _ _ - k| ≤ _ at d
  obtain ⟨r, t⟩ := f.depths
  unfold Board.head at r; unfold Board.foot at t
  rw [c.hall] at d
  unfold Board.viable
  deckhand c.geo [a.margin, d, r, t]

lemma porch : (plate i).porch (Wing.sign e) z := by
  have k : board.viable i ((plate i).prompt (Wing.sign e) z 2) :=
    c.vacant_label a f (by buoy c.tiny)
  refine ⟨f.band.trans (by norm_num), Plate.slab_mono (show (0.000001 : K) ≤ 0.004 by norm_num)
    ⟨board.width i k, ?_⟩⟩
  change |K.real (plate i).start + (plate i).spanK (Wing.sign e * z 3)| ≤ _
  have b := (show (plate i).Ready from board.ready i).lapBoxK
    (show |Wing.sign e * z 3| < 0.96 by rw [abs_mul, abs_wing, one_mul]; exact f.band)
  klinear (expand := [Plate.spanK]) [b]

variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma vacant_at : ∃ q, Seat b i x e q ∧ run i b e x.1 q = z := by
  have s := c.shape i e x.1
  obtain ⟨m, r⟩ := s.root_spec (c.porch a f)
  refine ⟨_, ⟨?_, m, c.vacant_label a f ((s.root_pos
    (c.porch a f)).near (by decide : (2 : Fin 4) ≠ 1)), ?_⟩, r⟩
  · rw [r, c.hall, f.spool.cart_eq]
  rw [f.gate_location c r]
  exact div_nonneg a.clearance c.geo.stripes.2.le

end

section
variable [GenericTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

lemma vacant (a : Aboard h wire i x.2) : ∃ e q, Seat b i x e q := by
  obtain ⟨z, s⟩ := (c.geo.compass a).unwrap
  obtain ⟨q, m, _⟩ := c.vacant_at a (c.geo.frame a s (fun _ => rfl))
  exact ⟨_, q, m⟩

end

/-! ### Rich positions -/

end Grant

/-- Geographic reach from a valuation past -70 (also reached by a raised flag). -/
structure Paid (h : Hall K) (wire : K → K) (i : Track) (x : KV 4) : Prop where
  margin : -21 * h.d ^ s 272 ≤ margin h i x
  ample : 10 * stripe h ≤ clearance h wire i x

/-- Seen, possibly through a glimpse. -/
structure Seen (h : Hall K) (wire : K → K) (i : Track) (x : KV 4) : Prop where
  margin : -(p ^ 19) ≤ margin h i x
  ample : 9 * stripe h ≤ clearance h wire i x

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
  {i : Track} {x : KV 4}
include g
omit [Forecast] [Tube]

lemma seen (a : Paid h wire i x) : Seen h wire i x := by
  constructor <;> deckhand g [a.margin, a.ample]

lemma seen_aboard (a : Seen h wire i x) : Aboard h wire i x := by
  constructor <;> deckhand g [a.margin, a.ample]

lemma paid_aboard (a : Paid h wire i x) : Aboard h wire i x :=
  g.seen_aboard (g.seen a)

end Geography

namespace Grant

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Grant h wire dw μ b)
include c
variable {i : Track} {x : Room.Pin} {e : Bool} {q : KV 4}
variable [AxK.Theory] [GenericTheory]

section
variable (m : Seat b i x e q)
include m

lemma paid {w} (k : -70 < award b i e w x.1 q) : Paid h wire i x.2 := by
  have a := c.faces k
  rw [c.hall] at a
  exact ⟨by deckhand c.geo [a, c.depths m],
    (c.gate_iff m 10).mp (by klinear [k, award_gate k le_rfl])⟩

lemma loaded (a : 0.1 * h.d ^ s 271.7 ≤ margin h i x.2)
    (d : 110 * stripe h ≤ clearance h wire i x.2) (w : Bool) :
    award b i e w x.1 q = 30 := by
  apply c.award_full ((c.gate_iff m _).mpr d) <;>
    rw [c.hall] <;> deckhand c.geo [a, c.depths m]

lemma rich (a : Strong h wire i x.2) (w : Bool) :
    award b i e w x.1 q = 30 :=
  c.loaded m (by deckhand c.geo [a.1]) (by deckhand c.geo [a.2]) w

variable (a : Clear h wire i x.2)
include a

omit [GenericTheory] in
lemma portion_only (w : Bool) : award b i e w x.1 q = portion b i w x.1 q :=
  award_portion ((c.gate_iff m 110).mpr (by deckhand c.geo [a.ample])) w

lemma tightD :
    edgeD i b (badge h i x.2) x.1 q ∈ Icc (-(p ^ 16)) (p ^ 35) ∧
    p ^ 5 ≤ edgeD i b (!(badge h i x.2)) x.1 q := by
  cases k : badge h i x.2
  · change botD .. ∈ _ ∧ _ ≤ topD ..
    deckhand c.geo [a.depth, c.depths m, (c.geo.tight a).2 (by simp [k])]
  · change topD .. ∈ _ ∧ _ ≤ botD ..
    deckhand c.geo [a.depth, c.depths m, (c.geo.tight a).1 k]

lemma face_only (w : Bool) :
    award b i e w x.1 q = face b i w (badge h i x.2) x.1 q := by
  apply c.award_badge ((c.gate_iff m 110).mpr (by deckhand c.geo [a.ample]))
  rw [c.hall]
  deckhand c.geo [c.tightD m a]

end

section
variable (sl : q ∈ (plate i).slab 0)
  (k : cart b.hall.s (run i b e x.1 q) = x.2)
  (v : board.viable i (q 2))
  (lat : |run i b e x.1 q 3| ≤ 0.918)
  (sg : i ≠ 0 → 0.471 ≤ Wing.sign e * run i b e x.1 q 3)
include sl k v lat sg

/-- Near the top edge and away from known end latitudes. -/
lemma perch (d : |topD i b x.1 q| ≤ p ^ 11) :
    Seat b i x e q ∧ 200 ≤ gate i b e x.1 q ∧ p ^ 5 ≤ botD i b x.1 q := by
  have a : 200 ≤ gate i b e x.1 q := by
    have r := (c.berth sl v e x.1).end_top c.toLocale.dowel
      (by buoy c.tiny [d, (c.geographic c.tiny i e x.1 (c.shape ..) sl).1])
      (by rwa [abs_mul, abs_wing, one_mul])
    rw [c.toLocale.gate_eq, le_div_iff₀ c.tiny.stripe_pos, sill]
    split <;> rename_i m <;> klinear [r, m, sg, c.tiny.stripe_small]
  have m : Seat b i x e q := ⟨k, sl, v, by klinear [a]⟩
  exact ⟨m, a, by deckhand c.geo [d, c.depths m, sum_depths h i x.2]⟩

/-- Support of a glimpse near the top edge also counts as seen. -/
lemma glimpse (d : |topD i b x.1 q| ≤ 2 * p ^ 20) :
    Seat b i x e q ∧ Seen h wire i x.2 := by
  obtain ⟨m, a, bot⟩ := c.perch sl k v lat sg (by buoy c.tiny [d])
  refine ⟨m, ?_, ?_⟩
  · deckhand c.geo [d, bot, c.depths m]
  · deckhand c.geo [(c.gate_iff m 200).mp a]

end

end Grant

/-! ### Small movement of a pin -/

namespace Grant

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Grant h wire dw μ b)
include c
variable [GenericTheory] [AxK.Theory]

private lemma distance {x x' : KV 4} (k : High (10 * b.slip.fee.deep) (x' - x)) :
    let D := size (x' - x)
    let δ := 3 * D / h.s
    High b.slip.fee.deep δ ∧ δ ≤ h.d ^ s 635 ∧ D ≤ δ ∧ Shifts h δ x' x := by
  intro D δ
  have d : D ≤ δ := by
    apply (le_div_iff₀ c.geo.tiny.s_pos).mpr
    rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by klinear [c.geo.tiny.small_s]) (size_nonneg _)
  have l : Low (dw * s 400) h.s := c.hall ▸ c.radial_low
  have t : High b.slip.fee.deep δ := (((Price.ofNat 3).mul_high (high_size.mpr k)).div l).mono
    (by eprice [c.step_cost, c.dw_nn])
  have s : Low (dw * s 635) (h.d ^ s 635) := c.hall ▸ (c.coins.d.pow _).low
  exact ⟨t, by deckhand c.geo [(t.mono c.step_cost.le).abs_lt s], d,
    R_lip c.geo.tiny.s_pos .., fun j _ => (entry_sub _ _ j).trans d⟩

variable {i : Track} {x : Room.Pin} {e : Bool} {q : KV 4}

variable [ArcTheory] [IntegrationTheory] [ElemTheory]

/-- From a seat move the pin slightly and get another seat.
Control the pose motion, thus also the change of score. -/
lemma slide (m : Seat b i x e q) (a : Seen h wire i x.2)
    {x' : Room.Pin} (k : High (10 * b.slip.fee.deep) (x' - x)) :
    ∃ q', Seat b i x' e q' ∧ High b.slip.fee.deep (q' - q) ∧ ∀ w,
      High 0 (award b i e w x'.1 q' - award b i e w x.1 q) := by
  -- The R sensitivity is affordable and we still have gate clearance.
  let δ := 3 * size (x'.2 - x.2) / h.s
  obtain ⟨hi, d, r, s⟩ := c.distance k.snd
  have l : δ ≤ 1e-7 := d.trans (by deckhand c.geo [])
  have o := c.geo.seen_aboard a
  have n := c.geo.nudge o s l
  have cl := c.geo.clearance_nudge n i
  have o' : Aboard h wire i x'.2 := by
    constructor
    · deckhand c.geo [a.margin, d, c.geo.margin_nudge o.margin n]
    · deckhand c.geo [a.ample, d, cl]
  -- Unwrap the new position consistently, get the new seat.
  have z := (c.frame m).spool
  have ds : size (x'.2 - x.2) ≤ 0.001 := r.trans (l.trans (by norm_num))
  have z' : Spool h x'.2 (spool h (run i b e x.1 q 1) x'.2) :=
    ⟨z.small, z.cart_spool ds, (c.geo.compass o').radial, show |latitude x'.2| ≤ _ by
      klinear [(c.geo.compass o').unsigned, (c.geo.compass o').band]⟩
  obtain ⟨q', m', e'⟩ := c.vacant_at o' (c.geo.frame o' z'
    (fun i0 => ((c.frame m).side i0).trans (c.geo.south_same o i0 s l).symm))
  -- Use shape (bi-Lipschitz, plus spectator motion).
  have xv : High b.slip.fee.deep (x'.1 - x.1) := k.fst.mono (by eprice [c.deep_pos])
  have t := c.step (e := e) m.slab m'.slab xv (by
    rw [e', ← high_size]
    exact hi.of_abs_le (by
      rw [abs_of_nonneg (size_nonneg _)]
      exact (z.lip ds).trans (le_abs_self _)))
  refine ⟨q', m', t, fun w => c.award_step i w xv t ?_⟩
  -- Only the gate term remains.
  rw [c.gate_location m', c.gate_location m, ← sub_div]
  have low : Low (dw * ADS.s 621) (stripe h) := c.hall ▸ c.stripe_low
  exact ((((Price.ofNat 2000).mul_high hi).of_abs_le
    (cl.trans (le_abs_self _))).div low).mono (by eprice [c.step_cost, c.dw_nn])

end Grant

/-! ### Queries

Here we have a whole neighborhood covered by clear positions.
This is for the case when a reply is due, and uses only geography,
a seen point somewhere in the nudge, and that certain cores cannot
be called on.

Low queries have very precise location, including against the arch
rail. High queries have a different precision: we determine the track
(almost), and have generous clearance at its ends. This is because
they take place near the ridge and we have an extra assumption about
where it can follow bridge or mate tracks.
-/

omit [Forecast] [Tube]
variable [Peaks]

structure Sound (h : Hall K) (wire : K → K) (i : Track) (q : Query) : Prop where
  focus : Focus h wire i q.x.2
  high : q.high →
    Top h q ∧ 0.0002 ≤ clearance h wire i q.x.2 ∧ badge h i q.x.2 ∧
    (i = 0 ∨ (i = 1 ∧ 0.4899 ≤ y q.x.2)) ∧ y q.x.2 ≤ 0.567

namespace Crowned

variable {h : Hall K} {wire : K → K} (c : Crowned h wire)
include c

variable {x : KV 4} {i : Track}

lemma paid_top (a : Paid h wire i x) :
    h.R x < Zinc.peak x + h.d ^ s 271.7 := by
  deckhand c.toGeography [a.margin, c.dominates i x, roof_depth h i x]

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory]

lemma sound {q : Query} {w : Room.Pin}
    (hi : q.high → Top h q ∨ Zinc.polar q.x.2)
    (n : w ∈ Zinc.nudge h q) (a : Seen h wire i w.2)
    (vb : ¬ Strong h wire 0 q.x.2) (v : ¬ Strong h wire i q.x.2)
    (gap : Aboard h wire i q.x.2 → 1e4 * stripe h ≤ archGap h wire q.x.2) :
    Sound h wire i q := by
  have g := c.toGeography
  have o := g.seen_aboard a
  have δ := (g.tiny.nudge_shift n).symm
  have d : h.d ^ s 255 ≤ 1e-7 := by deckhand g []
  have wid : -(p ^ 18) ≤ margin h i q.x.2 := by
    deckhand g [a.margin, g.margin_nudge o.margin (g.nudge o δ d)]
  by_cases l : q.high = false
  · have sm := g.nudge o (g.tiny.box_shift (g.tiny.low_box l n)).symm (by deckhand g [])
    have o' : Aboard h wire i q.x.2 := by
      constructor
      · deckhand g [wid]
      · deckhand g [a.ample, g.clearance_nudge sm i]
    exact ⟨g.focus wid (gap o') vb v, by simp [l]⟩
  have comp := ((g.compass o).shift (g.bounds o).2 (g.bounds o).1.le δ d).1
  have t : Top h q := (hi (by simpa using l)).resolve_right fun e =>
    by klinear [e.2, comp.u_far]
  have r : Zinc.peak q.x.2 - p ^ 9 ≤ h.R q.x.2 := by
    have b := t.2
    unfold crown gamma at b
    deckhand g [b, comp.cut]
  have u := c.near (i := i) r (by deckhand g [wid])
  exact ⟨g.focus wid (by deckhand g [u.1, (gate_test h wire i q.x.2).1]) vb v, fun _ => ⟨t, u⟩⟩

end Crowned

/-- Slightly enlarged nudge. -/
structure Scope (h : Hall K) (q : Query) (w : Room.Pin) : Prop where
  moves : Shifts h (h.d ^ s 254) w.2 q.x.2
  low : q.high = false → Shifts h (h.d ^ s 648) w.2 q.x.2

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
variable {q : Query} {w : Room.Pin}

include g

variable [AxK.Theory] [GenericTheory]
section
omit [Peaks]

lemma box_scope (k : w ∈ box h q) : Scope h q w :=
  ⟨(g.tiny.box_shift k.2).mono (by deckhand g []),
    fun _ => (g.tiny.box_shift k.2).mono (by deckhand g [])⟩

lemma nudge_scope (k : w ∈ Zinc.nudge h q) : Scope h q w :=
  ⟨(g.tiny.nudge_shift k).mono (by deckhand g []),
    fun l => (g.tiny.box_shift (g.tiny.low_box l k)).mono (by deckhand g [])⟩

lemma nudge_germ (k : w ∈ Zinc.nudge h q) :
    ∀ᶠ x in nhdsZ w, Scope h q x := by
  obtain ⟨p, l⟩ := exists_low (pow_pos g.tiny.d_pos (s 650)).ne'
  refine mem_nhdsZ.mpr ⟨p, fun x d => ?_⟩
  have d' := (high_size.mpr (show High p (x.2 - w.2) from (mem_disc.mp d).snd)).abs_lt l
  have a := g.tiny.box_shift (x' := x.2) (x := w.2) (by deckhand g [d'])
  have step {u v} (t : Shifts h u w.2 q.x.2) (e : h.d ^ s 649 + u ≤ v) :
      Shifts h v x.2 q.x.2 :=
    ⟨by klinear [a.radial, t.radial, e], fun i l => by klinear [a.spatial i l, t.spatial i l, e]⟩
  exact ⟨step (g.tiny.nudge_shift k) (by deckhand g []),
    fun l => step (g.tiny.box_shift (g.tiny.low_box l k)) (by deckhand g [])⟩

lemma here (q : Query) : Scope h q q.x :=
  g.nudge_scope (.inl rfl)

end

variable {i : Track} (ok : Sound h wire i q)
include ok

omit [AxK.Theory] [GenericTheory] in
lemma center : Clear h wire i q.x.2 := g.clear ok.focus

lemma badge_scope (s : Scope h q w) :
    badge h i w.2 = badge h i q.x.2 :=
  g.badge_nudge (g.center ok)
    ((g.nudge (g.aboard (g.center ok)) s.moves (by deckhand g [])).mono (by deckhand g []))

variable [ArcTheory] [IntegrationTheory]

lemma clear_scope (s : Scope h q w) : Clear h wire i w.2 := by
  have o := g.aboard (g.center ok)
  cases u : q.high
  · exact g.focus_small ok.focus ((g.nudge o (s.low u) (by deckhand g [])).mono (by deckhand g []))
  have n := g.nudge o s.moves (by deckhand g [])
  exact g.focus_nudge ok.focus (n.mono (by deckhand g []))
    (by deckhand g [(ok.high u).2.1, g.clearance_nudge n i])

end Geography

end Mercury

end Charts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
