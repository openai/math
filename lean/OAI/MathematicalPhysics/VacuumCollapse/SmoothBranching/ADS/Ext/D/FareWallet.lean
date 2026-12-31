module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.RSiloPrize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Mask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Earnings after L acquisition

What it means to use, and to earn, the next pair of effective equations
in the low-projection era in ADS dann. Also dstations. We are inside a
single generation (a pair of years), after the acquisition down to L.
The L-tier transaction programs are now spending on both equations.

* `Purse.Ready` — allowed station winds. The wind meets global charges
  sufficient to run the WKB chamber, qualifies for the sharp entry
  width, has the right periods, and pledges a constraint (`tent`) on
  where program slots can be used.
* `Purse.Storm` — such a wind earning the vacuum equation. Its
  **surrogate** equation at the two-tier price.
* `Purse.Lee` — the optical companion. Fix the spectator to zero.
  Use the graph associated to the surrogate effective Hamiltonian.
  One comparison plate rides through both price regions.
* `Purse.Valid` — a number of checks for purposes of earning.
  See also `Treaty` for recovery resolutions and blank studio comparison.

Why the surrogate? On the inside we don't mind missing the higher
program terms: we've budgeted their multiple cost. On the outside
they agree exactly: arrange, with the tent pledge, that samples cannot
see spending there. The surrogate is suitable for propagating both
frequency constraints (ledger test) and **exact** agreement on the
rear (tape test), even when the actual solutions can see nonlocal
edits. We can always pass to the actual earnings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical ComplexConjugate

inductive Report
  | surrogate
  | actual

variable [Zoom] [Request] [Design] [Forecast]

/-- Data needed to formulate earnings. -/
structure Purse where
  h : Hall K
  /-- Current year. -/
  y : Slip
  /-- Next year. The L aperture and depth here are that year's. -/
  z : Slip
  active : Studio
  blank : Studio
  tent : Sky → active.Slot → Set K4
  /-- Spatial energy graph at spectator 0. -/
  graph : Report → Wind active → Plate.Fn K

namespace Purse

variable (r : Purse)

abbrev width (q : ℚ) : ℝ := r.z.x * c q
abbrev door (φ : K) := r.z.dial.door r.h.ann φ
abbrev wall := 1e-7 * r.z.dial.Ldiam
abbrev start := 3 * r.z.dial.a
abbrev inAp := r.z.dial.Admit r.h.ann 240
abbrev port (l : ℝ) := r.h.aperture + K.real l / r.y.X
abbrev stipend (l : ℝ) := r.z.x * 0.06 * r.y.page.K * (1+l)
abbrev deck := r.door (-0.001 * r.z.dial.Ldiam)
abbrev slack (l : ℝ) := r.stipend l - r.width 78

def tier (l : ℝ) (x : K4) :=
  if r.inAp x then (55+l)*r.z.year.p 0 else (8+2*l)*r.z.year.P 31
def outer (φ : K) : Set K4 := {x | x ∈ r.door φ ∧ ¬ r.inAp x}

def vac : Report → Wind r.active → Sky → MF
  | .surrogate, w, a => (w.take a).F1
  | .actual, w, a => (w.take a).F

def prize (d : Report) (w : Wind r.active) : Prize K KC :=
  ⟨r.vac d w 0, r.graph d w⟩

structure Ready (t : ℝ) (c : Cadence) (w : Wind r.active) : Prop where
  lo : 13 ≤ t
  hi : t ≤ 30
  beats : w.Beats c r.y.time r.h.mz
  g_symm (a x) : (w.metric (c.project a) x).IsSymm
  g_real (a x i j) : conj (w.metric (c.project a) x i j) = w.metric (c.project a) x i j
  paired (a) : r.active.PairedProgram (w.program (c.project a)) (w.program (c.project a))
  g_joint : UniformZ (r.width 75) (fun q : Sky × K4 => w.metric (c.project q.1) q.2)
  f_joint (i) : UniformZ (r.width 75) (fun q : Sky × K4 => w.program (c.project q.1) i q.2)
  g_price (a) :
    Price (r.z.x * r.z.page.v 225) (w.metric (c.project a) - r.active.venue (c.project a))
  f_price (a i) : Price (t * r.z.year.p 0) (w.program (c.project a) i)
  awakens (a i x) : w.program (c.project a) i x ≠ 0 → x ∈ r.tent (c.project a) i

structure Storm (φ : K) (l t : ℝ) (c : Cadence) (w : Wind r.active) : Prop
    extends r.Ready t c w where
  pays (a x) : x ∈ r.door φ → Price (r.tier l x) ((w.take (c.project a)).F1 x)

structure Keel (l b : ℝ) (p : Plate K) : Prop where
  valid : p.Valid b
  timeS : Plate.Time r.y.time.merged p.S
  timeH : Plate.Time r.y.time.merged p.H
  spinS : Plate.Spin r.h.mz p.S
  spinH : Plate.Spin r.h.mz p.H
  small (z) : z ∈ Plate.band → z.1 ∈ r.door (-0.001 * r.z.dial.Ldiam) →
    Price (r.stipend l) (p.S z)

structure Lee (φ : K) (l b : ℝ) (w : Wind r.active) (p : Plate K) : Prop
    extends r.Keel l b p where
  pays (x) : x ∈ r.door φ → ∀ ξ, ξ ⬝ᵥ ξ = 1 → r.h.Cone (r.port l) x ξ →
    Price (r.tier l x) (p.target (x, ξ) - r.graph .surrogate w (x, ξ))

/-! ## Editing the plate

Basic vocabulary. No relative halo on a here-edited set.
-/

def box (d : K) : Set K4 :=
  {x | -0.001 * r.z.dial.Ldiam ≤ r.h.level x ∧ r.h.level x ≤ d}

def Axis (d : K) (p : Plate K) : Prop :=
  ∀ z ∈ Plate.slit, z.1 ∈ r.box d → Plate.AxialAt p.H z

def Calm (d : K) (p : Plate K) : Prop :=
  ∀ z ∈ Plate.slit, |r.h.level z.1| ≤ d → p.S z = 0

def Patch (d : K) (p q : Plate K) : Prop :=
  ∀ z ∈ Plate.slit, z.1 ∉ r.box d → p.S z = q.S z ∧ p.H z = q.H z

/-! ## Validated purse

Only a low part of the verification is needed here; e.g. we don't even
need to test that `y, z` are successive steps of a calendar.

* wide doors (ordinary and exterior)
* locality on the ordinary door for the tape
* agreement with actual outside the aperture, price of the optical
  discrepancy everywhere, locality rule for the surrogate graph
* movement of the plate
* rotational reduction on vacuum prices
-/

/-- Qualification of the call at one sky, no support restriction. -/
structure Charged (w : Wind r.active) (a : Sky) : Prop where
  fine : (w.take a).Fine
  bid : r.active.Bid r.z.year 0 ∅ a (w.metric a) (w.program a)
  symm : r.active.Symm (w.take a).g
  pair : (w.take a).Pair (w.take a)

def Sheltered (a : Sky) (f : r.active.Program) : Prop :=
  ∀ i x, f i x ≠ 0 → x ∈ r.tent a i

def SameOn (w w' : Wind r.active) (a : Sky) (U : Set K4) : Prop :=
  U.EqOn (w.metric a) (w'.metric a) ∧ ∀ i, U.EqOn (w.program a i) (w'.program a i)

/-- Admissible range of lower test levels for locality. -/
def At (φ : K) : Prop := Fuzzy r.start φ ∧ Fuzzy φ r.wall

/-- Prices of movement of plate maps at a point on the deck. -/
structure Drift (l : ℝ) (p : Plate K) (z : Plate.Pt K) : Prop where
  ofSrc : Price (r.slack l) (Plate.ofSrc p.S z - z)
  ofDst : Price (r.slack l) (Plate.ofDst p.S z - z)
  pos : Price (r.slack l) (p.pos z - z)
  back : Price (r.slack l) (p.back z - z)

structure Valid : Prop extends Treaty r.z.year r.active r.blank (r.door r.start) (r.outer r.start)
    where
  start_le_wall : r.start ≤ r.wall
  pos : 0 < r.y.X
  refine : Cadence.Refine r.y.time r.h.mz .entered .refinement
  merge : Cadence.Refine r.y.time r.h.mz .refinement .merged
  door_wide {φ} : Fuzzy r.start φ → doorWide r.z.year (r.door φ)
  outer_wide {φ} : Fuzzy r.start φ → doorWide r.z.year (r.outer φ)
  locality {φ} : r.At φ → r.active.air.Locality (r.door φ)
  exact_outer {a g f} : (r.active.single a g f).Fine →
    r.active.Symm (r.active.single a g f).g →
    (r.active.single a g f).Warm r.z.year → r.Sheltered a f →
    (r.outer r.start).EqOn (r.active.single a g f).F (r.active.single a g f).F1
  exact_graph {w} : r.Charged w 0 → r.Sheltered 0 (w.program 0) →
    ∀ z ∈ Plate.band, z.1 ∈ r.outer r.start →
      r.graph .actual w z = r.graph .surrogate w z
  graph_price {w} : r.Charged w 0 →
    Plate.Paid (60 * r.z.year.p 0) (r.graph .actual w - r.graph .surrogate w)
  rear {w w' φ} : r.Charged w 0 → r.Charged w' 0 → r.At φ → r.SameOn w w' 0 (r.door φ) →
    ∀ z ∈ Plate.band, z.1 ∈ r.door φ → r.graph .surrogate w z = r.graph .surrogate w' z
  drift {l b p} : r.Keel l b p → 0 ≤ l → b ≤ r.width 78 →
    ∀ z ∈ Plate.band, z.1 ∈ r.deck → r.Drift l p z
  move {p q φ l l' b} :
    r.Keel l b p → r.Keel l' b q → 0 ≤ l → 0 ≤ l' → b ≤ r.width 78 → Fuzzy r.start φ →
    (∀ z ∈ Plate.band, z.1 ∈ r.door φ → p.S z = q.S z ∧ p.H z = q.H z) →
    ∀ z ∈ Plate.band, z.1 ∈ r.door φ → p.target z = q.target z
  level_turn (a : Sky) (x) : r.h.level (a.turn.pos x) = r.h.level x
  ap_turn (a : Sky) (x) : r.inAp (a.turn.pos x) ↔ r.inAp x
  unmat (a : Sky) {p} {B : KM} : Price p B → Price p (a.turn.unmat B)
  rotate (d) {w a} :
    r.Charged w a → r.Charged w (.rest (a 2)) →
    r.vac d w a = a.turn.pull (r.vac d w (.rest (a 2)))

/-! ## Price facts -/

omit [Request] [Design] [Forecast] in
theorem band {ξ : Fin 3 → K} (unit : ξ ⬝ᵥ ξ = 1) (x) : (x, ξ) ∈ Plate.band := by
  refine (show ExactPrice 0 ξ from ⟨price_pi_iff.mpr ?_, ?_⟩)
  · intro i
    apply (Price.one (A := K)).of_abs_le
    rw [← sq_le_sq]
    have b : ξ i * ξ i ≤ ξ ⬝ᵥ ξ :=
      Finset.single_le_sum (f := fun j => ξ j * ξ j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    simpa only [unit, sq, one_mul] using b
  · intro h
    apply (ExactPrice.one (A := K)).low
    rw [← unit]
    exact High.sum (fun i _ => by
      simpa only [zero_add] using (high_pi_iff.mp h i).mul (high_pi_iff.mp h i))

theorem p_pos : 0 < r.z.year.p 0 :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Studio.slope_pos _)) (Studio.slope_p ..)

theorem P_pos : 0 < r.z.year.P 31 :=
  mul_pos (lt_of_lt_of_le (mul_pos (by norm_num) (Studio.slope_pos _)) (Studio.slope_p ..))
    (by positivity)

theorem width_lt_slack {l : ℝ} (hl : 0 ≤ l) : r.width 78 < r.slack l := by
  eprice [r.z.pos, hl]

theorem p_le_P : 100 * r.z.year.p 0 ≤ r.z.year.P 31 := by
  have e : r.z.year.p 31 = r.z.year.p 0 * (10^32 : ℝ)^(31 : Year.Rank).val := by
    simp only [Year.p, Fin.val_zero, pow_zero, mul_one]
  rw [Year.P, e, mul_assoc]
  rw [mul_comm 100]
  refine mul_le_mul_of_nonneg_left ?_ r.p_pos.le
  exact le_trans (by norm_num : (100:ℝ) ≤ 10^15) (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (one_le_pow₀ (by norm_num))))

theorem tier_mono {l l' : ℝ} (h : l ≤ l') (x) : r.tier l x ≤ r.tier l' x := by
  unfold tier
  split
  · exact mul_le_mul_of_nonneg_right (by gcongr) r.p_pos.le
  · exact mul_le_mul_of_nonneg_right (by gcongr) r.P_pos.le

theorem stipend_mono {l l' : ℝ} (h : l ≤ l') : r.stipend l ≤ r.stipend l' :=
  mul_le_mul_of_nonneg_left (by gcongr) (mul_nonneg
    (mul_nonneg r.z.pos.le (by norm_num)) (Nat.cast_nonneg _))

theorem tier_split {l : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) :
    (55+l)*(r.z.year.p 0) ≤ (8+2*l)*(r.z.year.P 31) :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith only [hi]) r.p_pos.le) <|
    r.p_le_P.trans <| le_mul_of_one_le_left r.P_pos.le (by linarith only [lo])

theorem tier_le {l : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (x) :
    r.tier l x ≤ (8+2*l)*(r.z.year.P 31) := by
  unfold tier; split
  · exact r.tier_split lo hi
  · exact le_rfl

theorem le_tier {l : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (x) :
    (55+l)*(r.z.year.p 0) ≤ r.tier l x := by
  unfold tier; split
  · exact le_rfl
  · exact r.tier_split lo hi

theorem tier_in {l : ℝ} (hi : l ≤ 1) {x} (hx : r.inAp x) :
    r.tier l x ≤ 60 * r.z.year.p 0 := by
  rw [tier, ite_eq_left hx]
  exact mul_le_mul_of_nonneg_right (by linarith only [hi]) r.p_pos.le

theorem width_le_78 : r.width 75 ≤ r.width 78 := by eprice [r.z.pos]

variable {r}
  {l l' t t' b b' : ℝ} {φ ψ d d' : K} {c c' : Cadence}
  {p p' : Plate K} {w w' : Wind r.active}
  {x : K4} {a : Sky}

namespace Valid

variable (v : r.Valid)
include v

theorem port_mono (h : l ≤ l') : r.port l ≤ r.port l' :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (K.real_strictMono.monotone h) v.pos.le)

theorem start_at : r.At r.start := ⟨.refl _, .of_le v.start_le_wall⟩
theorem wall_at : r.At r.wall := ⟨.of_le v.start_le_wall, .refl _⟩

theorem door_turn (a : Sky) : a.turn.pos x ∈ r.door φ ↔ x ∈ r.door φ := by
  have e : r.h.ann.level (a.turn.pos x) = r.h.ann.level x := v.level_turn a x
  simp only [door, Dial.door, Set.mem_ofPred_eq, e]

theorem tier_turn (a : Sky) : r.tier l (a.turn.pos x) = r.tier l x := by
  simp only [tier, v.ap_turn]

theorem finer : Cadence.Refine r.y.time r.h.mz .entered .merged :=
  v.refine.trans v.merge

theorem room : r.width 75 ≤ r.active.room := by
  rw [v.active.room]
  eprice [r.z.pos]

end Valid

/-! ## Monotonicity -/

theorem Ready.mono (h : r.Ready t c w) (lo : 13 ≤ t') (le : t' ≤ t) : r.Ready t' c w :=
  { h with
    lo := lo
    hi := le.trans h.hi
    f_price := fun a i => (h.f_price a i).mono (mul_le_mul_of_nonneg_right le r.p_pos.le) }

theorem Ready.refine (h : r.Ready t c w)
    (g : Cadence.Refine r.y.time r.h.mz c c') : r.Ready t c' w where
  lo := h.lo
  hi := h.hi
  beats := h.beats.refine g
  g_symm a := by simpa only [g.project] using h.g_symm (c'.project a)
  g_real a := by simpa only [g.project] using h.g_real (c'.project a)
  paired a := by simpa only [g.project] using h.paired (c'.project a)
  g_price a := by simpa only [g.project] using h.g_price (c'.project a)
  f_price a := by simpa only [g.project] using h.f_price (c'.project a)
  awakens a := by simpa only [g.project] using h.awakens (c'.project a)
  g_joint := g.uniform h.g_joint
  f_joint i := g.uniform (f := fun a => w.program a i) (h.f_joint i)

theorem Storm.mono (h : r.Storm φ l t c w) (d : Fuzzy φ ψ) (fee : l' ≤ l)
    (lo : 13 ≤ t') (le : t' ≤ t) : r.Storm ψ l' t' c w :=
  ⟨h.toReady.mono lo le, fun a x hx =>
    (h.pays a x (Dial.door_anti d hx)).mono (r.tier_mono fee _)⟩

theorem Storm.weaken (h : r.Storm φ l t c w) (d : Fuzzy φ ψ)
    (fee : l' ≤ l) : r.Storm ψ l' t c w :=
  h.mono d fee h.lo le_rfl

theorem Storm.refine (h : r.Storm φ l t c w)
    (g : Cadence.Refine r.y.time r.h.mz c c') : r.Storm φ l t c' w :=
  ⟨h.toReady.refine g, fun a => by simpa only [g.project] using h.pays (c'.project a)⟩

theorem Keel.mono (h : r.Keel l b p) (fee : l' ≤ l) (width : b ≤ b') :
    r.Keel l' b' p :=
  { h with
    valid := h.valid.mono width
    small := fun z hz hx => (h.small z hz hx).mono (r.stipend_mono fee) }

theorem Lee.mono (h : r.Lee φ l b w p) (v : r.Valid)
    (d : Fuzzy φ ψ) (fee : l' ≤ l) (width : b ≤ b') : r.Lee ψ l' b' w p :=
  ⟨h.toKeel.mono fee width, fun x hx ξ u k =>
    (h.pays x (Dial.door_anti d hx) ξ u ⟨k.1, k.2.trans (v.port_mono fee)⟩).mono (r.tier_mono fee _)⟩

theorem box_mono (k : d ≤ d') : r.box d ⊆ r.box d' :=
  fun _ u => ⟨u.1, u.2.trans k⟩

theorem Axis.mono (h : r.Axis d' p) (k : d ≤ d') : r.Axis d p :=
  fun z hz e => h z hz (box_mono k e)

theorem Calm.mono (h : r.Calm d' p) (k : d ≤ d') : r.Calm d p :=
  fun z hz e => h z hz (e.trans k)

theorem Patch.mono (h : r.Patch d p p') (k : d ≤ d') :
    r.Patch d' p p' :=
  fun z hz e => h z hz (fun b => e (box_mono k b))

theorem Patch.trans {p''} (h : r.Patch d p p') (k : r.Patch d p' p'') :
    r.Patch d p p'' :=
  fun z hz e => ⟨(h z hz e).1.trans (k z hz e).1, (h z hz e).2.trans (k z hz e).2⟩

theorem Patch.refl : r.Patch d p p :=
  fun _ _ _ => ⟨rfl, rfl⟩

/-! ## Calling the studio -/

theorem Ready.sheltered (h : r.Ready t c w) (a) :
    r.Sheltered (c.project a) (w.program (c.project a)) :=
  h.awakens a

theorem Ready.sheltered_zero (h : r.Ready t c w) :
    r.Sheltered 0 (w.program 0) := by simpa only [Cadence.project_zero] using h.sheltered 0

theorem Charged.warm (h : r.Charged w a) : (w.take a).Warm r.z.year :=
  h.bid.warm

section
variable [RawTheory]

theorem Ready.prudent (h : r.Ready t c w) (v : r.Valid) :
    Prudent r.z.year c.project t w where
  lo := h.lo
  hi := h.hi
  g_symm := h.g_symm
  g_real := h.g_real
  paired := h.paired
  g_price a := (h.g_price a).mono (by eprice [r.z.pos])
  f_price := h.f_price
  g_joint := h.g_joint.mono v.room
  f_joint i := (h.f_joint i).mono v.room

theorem Valid.charged (v : r.Valid) {π} (h : Prudent r.z.year π t w) (a) :
    r.Charged w (π a) :=
  ⟨h.fine v.active a, h.bid a, h.symm v.active a, h.pair v.active a⟩

theorem Ready.charged (h : r.Ready t c w) (v : r.Valid) (a) :
    r.Charged w (c.project a) :=
  v.charged (h.prudent v) a

theorem Ready.charged_zero (h : r.Ready t c w) (v : r.Valid) :
    r.Charged w 0 := by simpa only [Cadence.project_zero] using h.charged v 0

theorem Ready.scene (h : r.Ready t c w) (v : r.Valid) :
    (w.scene c.project).Fine :=
  (h.prudent v).scene v.active c.mild

end

/-! ## Restoration

Can use either report of the studio for checking the earnings.
-/

namespace Charged

variable (h : r.Charged w a) (v : r.Valid)
include h v

theorem vac_price [Logic.Theory] [RawTheory] :
    Price (60 * r.z.year.p 0) ((w.take a).F - (w.take a).F1) :=
  v.active.price_drop v.active.fancy h.fine h.bid

theorem vac_exact (s : r.Sheltered a (w.program a)) (hx : x ∈ r.outer r.start) :
    (w.take a).F x = (w.take a).F1 x :=
  v.exact_outer h.fine h.symm h.warm s hx

theorem vac_diff [Logic.Theory] [RawTheory] (s : r.Sheltered a (w.program a))
    (hi : l ≤ 1) (hx : x ∈ r.door r.start) (e : Report) :
    Price (r.tier l x) (r.vac e w a x - (w.take a).F1 x) := by
  cases e
  · rw [vac, sub_self]
    exact Price.zero
  by_cases k : r.inAp x
  · exact ((h.vac_price v).apply x).mono (r.tier_in hi k)
  rw [vac, h.vac_exact v s ⟨hx, k⟩, sub_self]
  exact Price.zero

end Charged

theorem Charged.graph_diff (h : r.Charged w 0) (v : r.Valid) (s : r.Sheltered 0 (w.program 0))
    (hi : l ≤ 1) {z} (hz : z ∈ Plate.band) (hx : z.1 ∈ r.door r.start) (e : Report) :
    Price (r.tier l z.1) (r.graph e w z - r.graph .surrogate w z) := by
  cases e
  · rw [sub_self]
    exact Price.zero
  by_cases k : r.inAp z.1
  · exact (v.graph_price h _ hz).mono (r.tier_in hi k)
  rw [v.exact_graph h s _ hz ⟨hx, k⟩, sub_self]
  exact Price.zero

section
variable [RawTheory]

theorem Lee.graph (h : r.Lee φ l b w p) (v : r.Valid) (k : r.Ready t c w)
    (low : Fuzzy r.start φ) (hi : l ≤ 1)
    (hx : x ∈ r.door φ) (ξ) (u : ξ ⬝ᵥ ξ = 1) (g : r.h.Cone (r.port l) x ξ) (e : Report) :
    Price (r.tier l x) (p.target (x, ξ) - r.graph e w (x, ξ)) :=
  (h.pays x hx ξ u g).sub_trans <| Price.sub_symm <|
    (k.charged_zero v).graph_diff v k.sheltered_zero hi (band u x) (Dial.door_anti low hx) e

theorem Keel.lee (h : r.Keel l b p) (v : r.Valid) (k : r.Ready t c w)
    (low : Fuzzy r.start φ) (hi : l ≤ 1) (e : Report)
    (pay : ∀ x ∈ r.door φ, ∀ ξ, ξ ⬝ᵥ ξ = 1 → r.h.Cone (r.port l) x ξ →
      Price (r.tier l x) (p.target (x, ξ) - r.graph e w (x, ξ))) :
    r.Lee φ l b w p :=
  ⟨h, fun x hx ξ u g => (pay x hx ξ u g).sub_trans <|
    (k.charged_zero v).graph_diff v k.sheltered_zero hi (band u x) (Dial.door_anti low hx) e⟩

variable [Logic.Theory]

theorem Storm.vac (h : r.Storm φ l t c w) (v : r.Valid)
    (low : Fuzzy r.start φ) (hi : l ≤ 1) (hx : x ∈ r.door φ) (e : Report) (a) :
    Price (r.tier l x) (r.vac e w (c.project a) x) := by
  have j := (h.charged v a).vac_diff v (h.sheltered a) hi (Dial.door_anti low hx) e
  simpa only [sub_add_cancel] using j.add (h.pays a x hx)

theorem Ready.storm (h : r.Ready t c w) (v : r.Valid)
    (low : Fuzzy r.start φ) (hi : l ≤ 1) (e : Report)
    (pay : ∀ a, ∀ x ∈ r.door φ, Price (r.tier l x) (r.vac e w (c.project a) x)) :
    r.Storm φ l t c w := by
  refine ⟨h, fun a x hx => ?_⟩
  have j := (h.charged v a).vac_diff v (h.sheltered a) hi (Dial.door_anti low hx) e
  simpa only [sub_add_cancel] using j.sub_symm.add (pay a x hx)

/-- Joint earnings in the prize vocabulary, at spectator zero. -/
theorem Storm.fits (h : r.Storm φ l t c w) (k : r.Lee φ l b w p) (v : r.Valid)
    (low : Fuzzy r.start φ) (hi : l ≤ 1) (hx : x ∈ r.door φ) (e : Report) :
    (r.prize e w).Fits r.h (r.port l) (r.tier l x) p x := by
  have j := h.vac v low hi hx e 0
  rw [Cadence.project_zero] at j
  exact ⟨price_matrix_iff.mp j, fun ξ u g => k.graph v h.toReady low hi hx ξ u g e⟩

end

/-! ## Reduction to rest skies -/

omit [Request] [Design] [Forecast] in
theorem projected_rest (c : Cadence) (a : Sky) :
    c.project (.rest (a 2)) = .rest (c.project a 2) := by
  cases c
  · rfl
  · rfl
  · simp [Cadence.project]

theorem Ready.turn_price [RawTheory] (h : r.Ready t c w) (v : r.Valid)
    (a : Sky) (e : Report)
    (pay : Price (r.tier l ((c.project a).turn.pos x))
      (r.vac e w (c.project (.rest (a 2))) ((c.project a).turn.pos x))) :
    Price (r.tier l x) (r.vac e w (c.project a) x) := by
  rw [v.tier_turn, projected_rest] at pay
  have k := h.charged v (.rest (a 2))
  rw [projected_rest] at k
  rw [v.rotate e (h.charged v a) k, Rotate.Iso.pull]
  exact v.unmat (c.project a) pay

section
variable [RawTheory]

theorem Ready.rest (h : r.Ready t c w) (v : r.Valid)
    (pay : ∀ s, ∀ x ∈ r.door φ, Price (r.tier l x) ((w.take (c.project (.rest s))).F1 x)) :
    r.Storm φ l t c w :=
  ⟨h, fun a _ hx => h.turn_price v a .surrogate (pay _ _ ((v.door_turn _).mpr hx))⟩

theorem Ready.zero (h : r.Ready t .merged w) (v : r.Valid)
    (pay : ∀ x ∈ r.door φ, Price (r.tier l x) ((w.take 0).F1 x)) :
    r.Storm φ l t .merged w :=
  h.rest v fun _ => by simpa only [Cadence.project, still_rest] using pay

theorem Ready.rest' [Logic.Theory] (h : r.Ready t c w) (v : r.Valid)
    (low : Fuzzy r.start φ) (hi : l ≤ 1) (e : Report)
    (pay : ∀ s, ∀ x ∈ r.door φ, Price (r.tier l x) (r.vac e w (c.project (.rest s)) x)) :
    r.Storm φ l t c w :=
  h.storm v low hi e fun a _ hx => h.turn_price v a e (pay _ _ ((v.door_turn _).mpr hx))

end

/-! ## Exact propagation

The surrogate deals well with edits further to the front.
If one has rear earnings and edits only strictly further forward,
to recheck the earnings one can ignore the rear.

For vacuum, this uses `Dish.eqOn_F1`, the tape argument.
For optics, use two other checks in validity: the exact graph
agreement on the rear, and the plate movement check.
The lemmas here keep the same fee for simplicity; one can
always lower the starting fee.
-/

theorem Valid.sameOn (v : r.Valid)
    (g : (r.door φ).EqOn (w.g (a 2)) (w'.g (a 2)))
    (f : ∀ i, (r.door φ).EqOn (w.f (a 2) i) (w'.f (a 2) i)) :
    r.SameOn w w' a (r.door φ) :=
  ⟨fun _ hx => congrArg a.turn.unmat (g ((v.door_turn _).mpr hx)),
   fun i _ hx => f i ((v.door_turn _).mpr hx)⟩

section

theorem Lee.reuse (h : r.Lee φ l b w p) (k : r.Keel l b p') (v : r.Valid)
    (hw : r.Charged w 0) (hw' : r.Charged w' 0)
    (rear : r.At φ) (lo : 0 ≤ l) (width : b ≤ r.width 78)
    (same : r.SameOn w w' 0 (r.door φ))
    (keep : ∀ z ∈ Plate.band, z.1 ∈ r.door φ → p.S z = p'.S z ∧ p.H z = p'.H z) :
    r.Lee φ l b w' p' := by
  refine ⟨k, fun x hx ξ u g => ?_⟩
  rw [← v.move h.toKeel k lo lo width rear.1 keep _ (band u x) hx,
    ← v.rear hw hw' rear same _ (band u x) hx]
  exact h.pays x hx ξ u g

variable [RawTheory] [Logic.Theory] [HullTheory]

theorem Valid.rear_vac (v : r.Valid)
    (hw : (w.take a).Fine) (hw' : (w'.take a).Fine)
    (rear : r.At φ) (same : r.SameOn w w' a (r.door φ)) :
    (r.door φ).EqOn (w.take a).F1 (w'.take a).F1 :=
  Dish.eqOn_F1 v.active (v.locality rear) hw hw' same.1 same.2

theorem Storm.reuse (h : r.Storm φ l t c w) (k : r.Ready t' c w') (v : r.Valid)
    (rear : r.At φ) (same : ∀ a, r.SameOn w w' (c.project a) (r.door φ)) :
    r.Storm φ l t' c w' := by
  refine ⟨k, fun a x hx => ?_⟩
  rw [← v.rear_vac (h.charged v a).fine (k.charged v a).fine rear (same a) hx]
  exact h.pays a x hx

end

theorem Patch.keep (h : r.Patch d p p') (gap : ¬ Fuzzy φ d) :
    ∀ z ∈ Plate.band, z.1 ∈ r.door φ → p.S z = p'.S z ∧ p.H z = p'.H z :=
  fun z hz hx => h z (Plate.band_subset_slit hz) fun hb => gap (hx.1.trans_right hb.2)

/-- Push the vacuum earnings forward once they are secured on the next layer. -/
theorem Storm.forward (h : r.Storm φ l t c w)
    (pay : ∀ a, ∀ x ∈ r.door ψ, ¬ Fuzzy φ (r.h.level x) →
      Price (r.tier l x) ((w.take (c.project a)).F1 x)) :
    r.Storm ψ l t c w := by
  refine ⟨h.toReady, fun a x hx => ?_⟩
  by_cases k : Fuzzy φ (r.h.level x)
  · exact h.pays a x ⟨k, hx.2⟩
  · exact pay a x hx k

/-- Push the optical earnings forward. -/
theorem Lee.forward (h : r.Lee φ l b w p)
    (pay : ∀ x ∈ r.door ψ, ¬ Fuzzy φ (r.h.level x) →
      ∀ ξ, ξ ⬝ᵥ ξ = 1 → r.h.Cone (r.port l) x ξ →
        Price (r.tier l x) (p.target (x, ξ) - r.graph .surrogate w (x, ξ))) :
    r.Lee ψ l b w p := by
  refine ⟨h.toKeel, fun x hx => ?_⟩
  by_cases k : Fuzzy φ (r.h.level x)
  · exact h.pays x ⟨k, hx.2⟩
  · exact pay x hx k

end Purse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
