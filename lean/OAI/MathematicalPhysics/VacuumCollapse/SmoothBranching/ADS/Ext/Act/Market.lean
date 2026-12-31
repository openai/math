module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Brief
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The market engine for activation

* Sell: unit steps with leakage accounting.
* Settle: peel, incidence repair, and outer passes.
* Layout: trim geometry for proposals.
-/
/-!
# Selling one pass

Within a pass, prices run up; at every step we appeal to a
correction engine. Here we do the induction, with its expiry
schedule à la ADS breact.

This controls both the gains and the price of what changes,
particularly any leakage that would have to reach an area
already at high price. `Sale.sell` (in the `Sale` namespace)
stops with a state that will permit peeling; this file doesn't
cover the peeling itself.

This is abstracted over the WKB billing apparatus: a predicate
of a legal state and what two kinds of transitions we can run on
it. In particular the billing for drives, which itself will
follow the schedule via `Ticket`, will be internal to this
predicate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section
open ZoomCalc Year Plate Rates

variable [Request] [Design] [Forecast]

theorem stop_cap (z : Year) (k : Rank) : z.stop k ≤ z.cap := by
  rarith [stop_le z k, P_max z k, cap_gap z, P_pos z 31]

theorem bank_cap (z : Year) (m : Cut) (k : Rank) : bank z m k ≤ z.cap :=
  (bank_le ..).trans (stop_cap ..)

theorem Schedule.current_cap (s : Schedule) : 54 * s.y.p s.j ≤ s.z.cap := by
  rarith [s.gap, toll_pos s.z, toll_gap s.z 0, stop_lower s.z 0, stop_cap s.z 0]

theorem Schedule.Expiry.cap {s : Schedule} {k : Rank} {t u : Trim} {q : ℝ}
    (h : s.Expiry t k u q) : q ≤ s.z.cap :=
  h.budget.trans (bank_cap ..)

variable [Zoom]

/-- One pass (with a schedule). -/
structure Sale extends Scene where
  z : Year
  j : Rank
  pair : Pair y z

namespace Sale
variable (a : Sale)

abbrev sched : Schedule := ⟨a.y, a.z, a.j, a.pair⟩

abbrev U (t : Trim) (k : Rank) := a.zone t a.j.castSucc k

abbrev earns (P : Suite K) (r : Shot) (t : Trim) (e f : ℝ) (v : K) (x : K4) :=
  r.Earn P (a.bright t a.j v) e f v x

/-- Earning a pair of prices in the zone. -/
def Win (P : Suite K) (r : Shot) (t : Trim) (k : Rank) (e f : ℝ) : Prop :=
  ∀ ⦃v x⦄, x ∈ a.U t k v → a.earns P r t e f v x

/-- Earning off a footprint. -/
def HighWin (P : Suite K) (r : Shot) (t : Trim) (k : Rank) (u : Trim) (q : ℝ) : Prop :=
  ∀ ⦃v x⦄, x ∈ a.U t k v → x ∉ a.plume u a.j v → a.earns P r t q q v x

/-- Intermediate earnings, while we are about to paint. -/
abbrev PaintWin (P : Suite K) (r : Shot) (t : Trim) (k : Rank) (d : ℝ) :=
  a.Win P r t k (d - a.y.x * c 160) (d + a.y.x)

/-- Control leakage at the halfway as well as the full step. -/
structure Leak (r s : Shot) (u : Trim) (d : ℝ) : Prop where
  fee (v x) : r.Fee s (d - a.y.p a.j) v x
  outside {v x} : x ∉ a.plume u a.j v → r.Fee s (d + a.z.cheap 0 / 2) v x
  far {v x} : x ∉ a.shadow u a.j v → r.Fee s a.z.cap v x
  still {v x} : x ∉ a.shadow u a.j v → r.bed v x = s.bed v x

/-- Corrections available. `good i b d t r` says we have a state
at step `i`, price `d`, trim `t`, with shot `r`. When `b = true`
this is a full step boundary; the next thing would be to brush.
Otherwise we're between brush and paint. -/
structure Corrections (P : Suite K) (good : ℕ → Bool → ℝ → Trim → Shot → Prop) : Prop where
  brush (i : Fin a.y.steps) {d k t u s} :
    a.sched.Focus d k → a.sched.Advance d t u → good i true d t s →
    a.Win P s t k d d → a.HighWin P s t k t (d + 4 * toll a.z) →
    ∃ r, good i false d u r ∧ a.Leak r s u d ∧ a.PaintWin P r u k d
  paint (i : Fin a.y.steps) {d k t u s} :
    a.sched.Focus d k → a.sched.Advance d t u → good i false d t s →
    a.PaintWin P s t k d → a.HighWin P s t k t (d + 4 * toll a.z) →
    ∃ r, good (i.val + 1) true (d + a.y.x) u r ∧ a.Leak r s u d ∧
      a.Win P r u k (d + a.y.x) (d + a.y.x)

/-- Sustained claims even during corrections. -/
structure Saved (P : Suite K) (o r : Shot) (d : ℝ) (t : Trim) : Prop where
  trail : Trail a.toScene a.z r o (50 * a.y.p a.j)
  expires {k u q} : a.sched.Expiry t k u q → a.HighWin P r t k u q
  frozen (k) : a.sched.target k ≤ d →
    a.Win P r t k (a.sched.frozen k) (a.sched.frozen k)

/-- Also claiming all active prices. -/
structure Sold (P : Suite K) (o r : Shot) (d : ℝ) (t : Trim) : Prop extends a.Saved P o r d t where
  active (k) : d < a.sched.target k → a.Win P r t k d d

/-! ## Sustaining the claims -/

variable {a : Sale} {P : Suite K} {o r s : Shot} {t u : Trim} {d : ℝ} {k : Rank}

theorem earns_mono (ha : a.Sight) {q v x}
    (he : t ≤ u) (h : a.earns P r t q q v x) :
    a.earns P r u q q v x :=
  Shot.Earn.mono h (fun _ => ha.bright_mono he) le_rfl le_rfl

theorem Leak.trail (h : a.Leak r s u d) (ha : a.Sight) (hd : a.sched.base ≤ d) :
    Trail a.toScene a.z r s (50 * a.y.p a.j) where
  fee v x := by
    apply (h.fee v x).mono
    change 52 * a.y.p a.j ≤ d at hd
    rarith [hd, p_pos a.y a.j]
  quiet hq := h.far (fun hx => ha.not_air hq (ha.shadow_air hx))
  still hq := h.still (fun hx => ha.not_air hq (ha.shadow_air hx))

theorem Saved.through (h : a.Saved P o s d t) (ha : a.Sight)
    (hd : a.sched.base ≤ d) (hv : a.sched.Advance d t u) (hl : a.Leak r s u d) :
    a.Saved P o r d u where
  trail := (hl.trail ha hd).trans h.trail
  expires {k w q} he v x hx ho := by
    have hx' := ha.zone_mono hv.lt.le le_rfl le_rfl hx
    have hc := h.expires (he.weaken hv.lt.le) hx' ho
    suffices hf : r.Fee s q v x from hf.earn (earns_mono ha hv.lt.le hc)
    obtain hlq | hs := he.split hv
    · exact (hl.outside (fun e => ho (Scene.Sight.plume_mono he.trim e))).mono hlq
    · exact (hl.far (fun e => ho (ha.shadow_plume hs e))).mono he.cap
  frozen k hk v x hx := by
    have hc := h.frozen k hk (ha.zone_mono hv.lt.le le_rfl le_rfl hx)
    have hle : a.sched.frozen k ≤ d - a.y.p a.j := by
      rarith [a.sched.frozen_eq k, a.sched.gap, toll_pos a.z, hk]
    exact ((hl.fee v x).mono hle).earn (earns_mono ha hv.lt.le hc)

/-- Finishing a step and re-classifying ranks as active or frozen. -/
theorem Saved.raise (h : a.Saved P o r d t) (ha : a.Sight)
    (hf : a.sched.Focus d k)
    (hw : a.Win P r t k (d + a.y.x) (d + a.y.x)) :
    a.Sold P o r (d + a.y.x) t where
  trail := h.trail
  expires := h.expires
  frozen l hl := by
    obtain hg | hg := le_or_gt (a.sched.target l) d
    · exact h.frozen l hg
    intro v x hx
    have hc := hw (ha.zone_mono le_rfl le_rfl (hf.first hg) hx)
    exact Shot.Earn.weaken hc (by rarith [hl, a.sched.frozen_eq l, toll_pos a.z])
  active l hl v x hx := by
    have hl' : d < a.sched.target l := by rarith [hl, a.y.pos]
    exact hw (ha.zone_mono le_rfl le_rfl (hf.first hl') hx)

/-! ## Start and finish -/

theorem sold_initial (ha : a.Sight) (h : Account a.toScene a.z a.j.succ o P)
    (ht : t ∈ a.sched.window) (hf : Trail a.toScene a.z r o a.z.cap) :
    a.Sold P o r a.sched.base t where
  trail := hf.mono (by rarith [a.sched.current_cap, p_pos a.y a.j])
  expires {k u q} he v x hx ho := by
    have hc := h.ahead k (ha.expiry_entry a.sched he ht hx ho)
    have hlo := Trim.θ_strict (a.sched.window_lower ht)
    exact ((hf.fee v x).mono he.cap).earn
      (Shot.Earn.mono hc (fun _ hb => ha.cone_in hlo.le hb.1) he.budget he.budget)
  frozen k hk := False.elim ((a.sched.base_lt k).not_ge hk)
  active k _ v x hx := by
    have hc := h.current a.j le_rfl (ha.zone_test le_rfl hx)
    have hb : a.sched.base ≤ 54 * a.y.p a.j := by
      unfold Schedule.base
      rarith [p_pos a.y a.j]
    exact ((hf.fee v x).mono (hb.trans a.sched.current_cap)).earn
      (Shot.Earn.mono hc (fun _ he => ha.cone_in t.θ_bounds.1.le he.1) hb hb)

/-- Sell up to a final price schedule with no ranks still active.
Combinator for use in each pass. -/
theorem sell (ha : a.Sight) (h : Account a.toScene a.z a.j.succ o P)
    {good : ℕ → Bool → ℝ → Trim → Shot → Prop}
    (start : ∀ t ∈ a.sched.window, ∃ r,
      good 0 true a.sched.base t r ∧ Trail a.toScene a.z r o a.z.cap)
    (corr : a.Corrections P good) :
    ∃ i d, ∃ t ∈ a.sched.window, ∃ r, good i true d t r ∧
      Trail a.toScene a.z r o (50 * a.y.p a.j) ∧
      ∀ k, a.Win P r t k (a.sched.frozen k) (a.sched.frozen k) := by
  obtain ⟨i, d, t, ht, ⟨r, hr, hs⟩, done⟩ :=
    a.sched.iterate (fun i d t => ∃ r, good i true d t r ∧ a.Sold P o r d t)
      (fun t ht =>
        let ⟨r, hr, hf⟩ := start t ht
        ⟨r, hr, sold_initial ha h ht hf⟩)
      (by
        rintro i d k t u hf hv ⟨r, hr, hs⟩
        obtain ⟨v, hv₁, hv₂⟩ := hv.divide
        obtain ⟨s, hs', l₁, w₁⟩ := corr.brush i hf hv₁ hr (hs.active k hf.active)
          (hs.expires (Schedule.expiry_now hf hv₁))
        have hs₁ := hs.toSaved.through ha hf.start hv₁ l₁
        obtain ⟨r', hr', l₂, w₂⟩ := corr.paint i hf hv₂ hs' w₁
          (hs₁.expires (Schedule.expiry_now hf hv₂))
        exact ⟨r', hr', (hs₁.through ha hf.start hv₂ l₂).raise ha hf w₂⟩)
  exact ⟨i, d, t, ht, r, hr, hs.trail, fun k => hs.frozen k (done k)⟩

end Sale
end

/-!
# Activation pass to pass

Descending through the ranks. To launch the induction it's enough
to puncture a pass at its seam *after peeling*: we can then treat
repair generically. Cf. ADS, propagation of good
prices in the passes.
-/

section
open ZoomCalc Year Plate Rates Set

variable [Request] [Design] [Forecast]

/-! ## Running a market -/

/-- Width available across passes. -/
def vintage (y : Year) (m : Cut) : ℝ :=
  Fin.cases (y.x * c 160) (fun j => y.aim j 0) m

theorem vintage_zero (y : Year) : vintage y 0 = y.x * c 160 :=
  rfl

theorem vintage_succ (y : Year) (j : Rank) : vintage y j.succ = y.aim j 0 :=
  Fin.cases_succ ..

theorem vintage_after (y : Year) (j : Rank) (n : ℕ) :
    y.guardRate j n ≤ vintage y j.castSucc := by
  generalize he : j.castSucc = m
  cases m using Fin.cases with
  | zero =>
    rw [vintage_zero]
    exact le_trans (y.width_bounds _ _).2.le (by eprice [y.pos])
  | succ i =>
    rw [vintage_succ]
    have g : i < j := show i.succ.val ≤ j.castSucc.val by rw [he]
    exact (y.page_lt (guard_lt_aim g) _ _).le

variable [Zoom]

/-- Resolution of a pass (or of many). -/
def Gain (a : Scene) (z : Year) (license : Cut → Shot → Prop)
    (r : Shot) (P : Suite K) (m : Cut) (d : ℝ) : Prop :=
  ∃ s Q, license m s ∧ ReadyPlate a (vintage a.y m) Q ∧
    Account a z m s Q ∧ Trail a z s r d ∧ Turn a Q P d

theorem market {a : Scene} {z : Year} {license : Cut → Shot → Prop}
    (advance : ∀ (j : Rank) {r P}, license j.succ r → ReadyPlate a (a.y.aim j 0) P →
      Account a z j.succ r P → Gain a z license r P j.castSucc (a.y.cheap j / 2))
    {r P} (hr : license 32 r) (hp : ReadyPlate a (vintage a.y 32) P)
    (hc : Account a z 32 r P) (m : Cut) :
    Gain a z license r P m (a.y.cheap 0 / 2) := by
  induction m using Fin.reverseInduction with
  | last => exact ⟨r, P, hr, hp, hc, .refl, .refl⟩
  | cast j h =>
    obtain ⟨s, Q, hs, hq, hi, h1, h2⟩ := h
    rw [vintage_succ] at hq
    obtain ⟨t, R, ht, hR, hc', h3, h4⟩ := advance j hs hq hi
    have le : a.y.cheap 0 / 2 ≤ a.y.cheap j / 2 := by rarith [cheap_min a.y j]
    exact ⟨t, R, ht, hR, hc', (h3.mono le).trans h1, (h4.mono le).trans h2⟩

/-! ## Unit spatial momentum -/

section Unit
omit [Request] [Design] [Forecast]
open Hall

private theorem length_unit {ξ : Fin 3 → K} (hu : ξ ⬝ᵥ ξ = 1) : length ξ = 1 := by
  unfold length
  rw [hu]
  exact K.sqrt_one

theorem unit_price {ξ : Fin 3 → K} (hu : ξ ⬝ᵥ ξ = 1) : ExactPrice 0 ξ := by
  have : ξ ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨q, hq⟩ := exists_exact this
  have h := length_exact hq
  rw [length_unit hu] at h
  exact h.uniq ExactPrice.one ▸ hq

private theorem unit_cut {z : Pt K} (hz : z ∈ band) :
    ∃ y : Pt K, ∃ l, y.2 ⬝ᵥ y.2 = 1 ∧ 0 < l ∧ Price 0 l ∧
      z = zoom l y ∧ length z.2 = l := by
  let l := length z.2
  have hh : ExactPrice 0 l := length_exact hz
  have hl : 0 < l := (K.sqrt_nonneg _).lt_of_ne hh.ne_zero.symm
  have hs : l ^ 2 = z.2 ⬝ᵥ z.2 := K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨zoom l⁻¹ z, l, ?_, hl, hh.price, ?_, rfl⟩
  · change (l⁻¹ • z.2) ⬝ᵥ (l⁻¹ • z.2) = 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs, sq,
      inv_mul_cancel_left₀ hl.ne', inv_mul_cancel₀ hl.ne']
  · rw [← zoom_mul, mul_inv_cancel₀ hl.ne', zoom_one]

private theorem cone_slice {y : Pt K} {l : K} {g : Geography} {θ : ℝ}
    (hu : y.2 ⬝ᵥ y.2 = 1) (hl : 0 < l) (he : length (zoom l y).2 = l)
    (hz : g.cone θ (zoom l y)) : g.cone θ y := by
  refine ⟨(unit_price hu).ne_zero, ?_⟩
  have hs : g.hall.signal y.1 (l • y.2) = g.hall.signal y.1 y.2 := by
    have hp : -pPhi y.1 (l • y.2) = l * -pPhi y.1 y.2 := by
      simp only [pPhi, Pi.smul_apply, smul_eq_mul]
      ring
    change length (l • y.2) = l at he
    unfold signal inclination radial
    simp only [hp, he, length_unit hu, mul_one, dotProduct_smul, smul_eq_mul,
      mul_comm (radius y.1) l, mul_div_mul_left _ _ hl.ne']
  rw [← hs]
  exact hz.2

end Unit

/-! ## Widths and price rates for the repair -/

section Width
omit [Zoom]

/-- A useful nominal comparison price. -/
abbrev trust (y : Year) : ℝ := y.x * c 178

theorem trust_gap (y : Year) : 10^20 * trust y ≤ y.cheap 0 := by
  eprice [y.pos]

theorem trust_high (y : Year) (p : Page) (n : ℕ) :
    10^20 * y.width p n ≤ trust y := by
  apply le_trans (mul_le_mul_of_nonneg_left (y.width_bounds p n).2.le (by rarith))
  eprice [y.pos]

theorem width_high (y : Year) (p : Page) (i j : ℕ)
    (h : i < j := by decide) (hi : i < 1048575 := by decide) :
    10^20 * y.width p i ≤ y.width p j := by
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by eprice []) (y.width_pos p i).le)
    (y.width_gap p i j h hi)

end Width

/-- We're on the nominal branch at the angles we'll use. -/
def Scene.Confidence (a : Scene) (P : Suite K) : Prop :=
  ∀ v (z : Pt K), z.2 ⬝ᵥ z.2 = 1 → z.1 ∈ a.scan 0.03 → a.cone 0.03 z →
    Price (trust a.y) ((P v).target z - a.energy v z)

namespace Sale
variable (a : Sale)

/-- Repair width. -/
abbrev breadth := a.y.guardRate a.j 10

/-- Price as of the peel (to be used for repair). -/
abbrev capital := (9/10) * a.y.cheap a.j

theorem breadth_pos : 0 < a.breadth := a.y.width_pos ..

theorem breadth_B : a.y.B0 ≤ a.breadth := (a.y.width_bounds _ _).1

theorem breadth_graph : 10 * a.y.guardRate a.j 9 ≤ a.breadth := by
  rarith [width_high a.y (guardPage a.j) 9 10, a.breadth_pos]

theorem breadth_soft : a.soft ≤ a.breadth := by
  unfold Scene.soft
  rarith [width_high a.y (guardPage a.j) 9 10,
    (a.y.width_bounds (guardPage a.j) 9).1, a.breadth_pos]

private theorem breadth_exit : 10^8 * a.breadth ≤ vintage a.y a.j.castSucc := by
  rarith [width_high a.y (guardPage a.j) 10 11, vintage_after a.y a.j 11, a.breadth_pos]

theorem breadth_trust : 10^9 * a.breadth ≤ trust a.y := by
  rarith [trust_high a.y (guardPage a.j) 10, a.breadth_pos]

theorem trust_capital : trust a.y ≤ a.capital := by
  unfold capital
  rarith [trust_gap a.y, cheap_min a.y a.j, cheap_pos a.y a.j]

private theorem capital_exit : a.y.cheap a.j / 2 ≤ a.capital - 10^8 * a.breadth := by
  have := a.breadth_trust.trans a.trust_capital
  unfold capital at *
  rarith [this, cheap_pos a.y a.j]

private theorem capital_half : a.y.cheap a.j / 2 ≤ a.capital := by
  unfold capital
  rarith [cheap_pos a.y a.j]

/-- What we must have secured by the peel. -/
structure DepositAfterPeel (r : Shot) (P : Suite K) (s : Shot) (Q : Suite K) : Prop where
  confident : a.Confidence P
  trail : Trail a.toScene a.z s r a.capital
  turn : Turn a.toScene Q P a.capital
  plate : ReadyPlate a.toScene a.breadth Q
  graph : Joint a.breadth s.graph
  period {v v' t θ} : a.group.Jump v v' t θ → Like t θ (s.graph v) (s.graph v')
  ahead (k) : a.Win Q s a.sched.hi k (bank a.z a.j.castSucc k) (bank a.z a.j.castSucc k)

end Sale

theorem earn_turn {a : Scene} {P Q : Suite K} {r : Shot} {A : Pt K → Prop} {v x p}
    (h : Turn a P Q p) (e : r.Earn Q A p p v x) :
    r.Earn P A p p v x :=
  ⟨e.1, fun ξ hu ha => Price.sub_trans (h.target v (x, ξ) (unit_price hu)) (e.2 ξ hu ha)⟩

section Period
omit [Request] [Design] [Forecast]

theorem spiral_rigid (t θ : K) (z : Pt K) : spiral t θ z = rigid t θ z := by
  rw [spiral, twist_eq]
  rfl

variable {g : Credit.Lattice} {v v' vs t θ : K}

private theorem jump_round (h : Round g.f g.slow vs t) (v : K) : g.Jump v (v + vs) t 0 :=
  ⟨by simpa only [add_sub_cancel_left], by rw [mul_zero, zero_div]; exact IntK.zero⟩

private theorem rigid_time (t : K) (z : Pt K) : rigid t 0 z = Plate.shift t z :=
  (spiral_rigid ..).symm.trans (spiral_full (by rw [zero_div]; exact IntK.zero) _)

private theorem stays_alike {P : Suite K} (hz : g.mz = 1) (h : g.Jump v v' t θ)
    (p : Stays P (v' - v) t) :
    Alike t θ (P v) (P v') := by
  have hi := h.axial
  rw [hz, one_mul] at hi
  constructor
  · intro z hs
    rw [← spiral_rigid, spiral_full hi]
    simpa only [add_sub_cancel] using p.mix v hs
  · intro z hs
    rw [← spiral_rigid, spiral_full hi]
    simpa only [add_sub_cancel] using p.graph v hs

end Period

theorem ReadyPlate.stays {a : Scene} {P : Suite K} {vs t w}
    (h : ReadyPlate a w P) (r : Round a.group.f a.group.slow vs t) :
    Stays P vs t :=
  ⟨fun v {_} hs => by rw [← rigid_time]; exact (h.period (jump_round r v)).mix _ hs,
   fun v {_} hs => by rw [← rigid_time]; exact (h.period (jump_round r v)).graph _ hs⟩

theorem ReadyPlate.like_target [Plate.Theory] {a : Scene} {P : Suite K} {w}
    (h : ReadyPlate a w P) {v v' t θ} (e : a.group.Jump v v' t θ) :
    Like t θ (P v).target (P v').target :=
  (h.works.valid v).read.equiv (h.works.valid v') (h.period e)

/-! ## Repair wrapper -/

namespace Sale.DepositAfterPeel
variable {a : Sale} {r s : Shot} {P Q : Suite K}

private theorem route_price [Plate.Theory] (h : a.DepositAfterPeel r P s Q)
    (ha : a.Sight) (nom : Joint a.breadth a.energy)
    (v z) (hz : z ∈ band) (hr : z ∈ (a.plan a.j).route v) :
    Price (10^8 * a.breadth) ((Q v).target z - a.energy v z) := by
  obtain ⟨hs, hc⟩ := (ha.wind a.j).route hz hr
  obtain ⟨y, l, hu, hl, hprice, rfl, he⟩ := unit_cut hz
  have h₁ := h.confident v y hu hs (cone_slice hu hl he hc)
  have h₂ : Price (trust a.y) ((Q v).target y - a.energy v y) :=
    Price.sub_trans ((h.turn.target v y (unit_price hu)).mono a.trust_capital) h₁
  have hn := (unit_price hu).ne_zero
  rw [h.plate.works.target.conic v hn hl, nom.conic v hn hl, ← mul_sub]
  exact (hprice.mul h₂).mono (by rarith [a.breadth_trust, a.breadth_pos])

open Silo Filter

/-- Use the incidence repair at this width. Our full period group
may include nontrivial axial rotations, but in that case the whole
operation can be skipped (zero haze). -/
private theorem repair [Plate.Theory] [Incidence.Theory]
    (h : a.DepositAfterPeel r P s Q)
    (ha : a.Sight) (nom : Joint a.breadth a.energy)
    {D : Family K} (joint : Joint a.breadth D)
    (paid : ∀ v, Paid a.capital (D v))
    (support : ∀ v z, z ∈ band → D v z ≠ 0 → 1/1000 ≤ (a.plan a.j).haze v z)
    (period : ∀ {vs t}, Round a.group.f a.group.slow vs t → Holds D vs t) :
    ∃ R, ReadyPlate a.toScene (vintage a.y a.j.castSucc) R ∧
      Turn a.toScene R P (a.y.cheap a.j / 2) ∧
      ∀ v z, z ∈ band → z ∉ (a.plan a.j).waste v →
        (R v).target z = (Q v).target z + D v z := by
  have wind := ha.wind a.j
  by_cases hg : a.group.mz ≠ 1
  · refine ⟨Q, h.plate.mono (vintage_after ..), h.turn.mono a.capital_half, ?_⟩
    intro v z hz _
    have hd : D v z = 0 := by
      by_contra hn
      have := support v z hz hn
      rw [wind.still hg v z hz] at this
      norm_num at this
    rw [hd, add_zero]
  have hm := not_not.mp hg
  obtain ⟨R, hw, hf, h1, h2, he, hq, hp⟩ := Incidence.Theory.repair
    wind.permit a.breadth_B (a.breadth_trust.trans a.trust_capital)
    nom h.plate.works (h.route_price ha nom) joint paid support
  refine ⟨R, ⟨hw.mono a.breadth_exit, ?_⟩, ?_, he⟩
  · intro v v' t θ hj
    have rr := hj.round
    exact stays_alike hm hj <|
      hp _ _ (h.plate.stays rr) (period rr) (wind.period rr).2
  · refine Turn.trans ?_ (h.turn.mono a.capital_half)
    refine Turn.mono ⟨hf, h1, h2, ?_⟩ a.capital_exit
    intro v y hy quiet hs
    apply ((eventually_eventually_nhdsZ hs).and (eventually_mem_set.mpr
      (disc_mem_nhdsZ a.buffer))).mono
    rintro z ⟨hz, hd⟩
    have hb := disc_subset_band hy a.buffer_pos.le hd
    exact hq v z hb (quiet.route a.j z hb hd.fst) hz

/-! ## Correction to request of the repair -/

private abbrev Fumes (a : Sale) := a.mist a.j 0.1 a.sched.hi.h

private abbrev Border (a : Sale) :=
  a.Mask (a.U a.sched.hi 0) (a.U a.sched.lo 0)

private theorem headroom (a : Sale) : 0.1 < a.sched.hi.h :=
  lt_trans (by norm_num) a.sched.hi.h_lower

/-- Discrepancy, clipped both spatially and according to haze. -/
private def correction (a : Sale) (s : Shot) (Q : Suite K) (W : StagePt → K) : Family K :=
  fun v z => ((1 - W (v, z.1)) * Fumes a v z) * (s.graph v z - (Q v).target z)

variable {W : StagePt → K}

private theorem support {v z} (h : correction a s Q W v z ≠ 0) :
    1/1000 ≤ (a.plan a.j).haze v z := by
  by_contra! low
  have : (a.plan a.j).haze v z ≤ K.real 0.1 :=
    low.le.trans (by rw [map_ofScientific]; norm_num)
  have he : Fumes a v z = 0 := a.mist_zero _ (headroom a) this
  exact h (by rw [correction, he, mul_zero, zero_mul])

private theorem fumes_price (a : Sale) (v z) : Price 0 (Fumes a v z) :=
  Price.one.of_le (a.mist_range ..).1 (a.mist_range ..).2

private theorem mask_price (m : Border a W) (v z) :
    Price 0 ((1 - W (v, z.1)) * Fumes a v z) := by
  simpa only [add_zero] using
    (Price.one.sub (Price.one.of_le (m.range _).1 (m.range (v, z.1)).2)).mul (fumes_price a v z)

private theorem joint [ArcTheory] [ElemTheory] [Plate.Theory]
    (h : a.DepositAfterPeel r P s Q) (ha : a.Sight) (m : Border a W) :
    Joint a.breadth (correction a s Q W) := by
  have hm : Joint0 a.breadth (Fumes a) :=
    (ha.wind a.j).mist_joint.mono a.breadth_B
  have hu := m.uniform
  have hq := h.plate.works.target
  refine ⟨a.breadth_pos.le, ?_, ?_, ?_, ?_⟩
  · intro v z hz l hl
    unfold correction
    rw [hm.conic v hz hl, h.graph.conic v hz hl, hq.conic v hz hl, ← mul_sub, mul_left_comm _ l]
    rfl
  · intro x hx
    have hw : Hol (fun y : K × Pt K => W (y.1, y.2.1)) (disc a.breadth x) := by
      apply (hu.hol (x.1, x.2.1)).comp (.pair (.fst .id) (.fst (.snd .id)))
      intro y hy
      apply disc_anti a.breadth_soft
      rw [disc_prod]
      exact ⟨hy.fst, hy.snd.fst⟩
    exact (((Hol.const 1).sub hw).mul (hm.hol x hx)).mul
      ((h.graph.hol x hx).sub (hq.hol x hx))
  · have hw := (hu.lifts.comp (.pair (.fst .id) (.fst (.snd .id)))
      (fun _ (_ : _ ∈ familyBand) => trivial))
    exact (((LiftsOn.const 1).sub hw).mul hm.lifts).mul (h.graph.lifts.sub hq.lifts)
  · intro v z hz
    simpa only [zero_add, correction] using
      (mask_price m v z).mul ((h.graph.paid v z hz).sub (hq.paid v z hz))

private theorem screw [Plate.Theory] (h : a.DepositAfterPeel r P s Q)
    (ha : a.Sight) (m : Border a W)
    {vs t} (r : Round a.group.f a.group.slow vs t) :
    Holds (correction a s Q W) vs t := by
  intro v z hz
  have j := jump_round r v
  have hw : W (v + vs, (Plate.shift t z).1) = W (v, z.1) :=
    (m.honors ⟨t, 0, j, by rw [← rigid_time, ← spiral_rigid]; rfl⟩).symm
  have hm : Holds (Fumes a) vs t := (ha.wind a.j).mist_period r
  unfold correction
  rw [hw, hm v hz, ← rigid_time, h.period j z hz, h.plate.like_target j z hz]

private theorem capital_current (a : Sale) : a.capital ≤ 54 * a.y.p a.j := by
  unfold Sale.capital
  rarith [(cheap_P a.y a.j).1, p_pos a.y a.j]

private theorem discrepancy (h : a.DepositAfterPeel r P s Q)
    (hc : Account a.toScene a.z a.j.succ r P) {v x}
    (hx : x ∈ a.test a.j v) :
    a.Reaches s Q 0.03 a.capital v x :=
  earn_turn h.turn <| (h.trail.fee v x).earn <|
    Shot.Earn.weaken (hc.current a.j le_rfl hx) (capital_current a)

private theorem price_unit (h : a.DepositAfterPeel r P s Q)
    (hc : Account a.toScene a.z a.j.succ r P)
    (ha : a.Sight) (m : Border a W)
    (v : K) (z : Pt K) (hu : z.2 ⬝ᵥ z.2 = 1) :
    Price a.capital (correction a s Q W v z) := by
  by_cases hn : correction a s Q W v z = 0
  · rw [hn]; exact .zero
  have hx : z.1 ∈ a.U a.sched.lo 0 v := by
    by_contra ho
    apply hn
    rw [correction, m.dense _ _ ho, sub_self, zero_mul, zero_mul]
  have hh : 0 < (a.plan a.j).haze v z :=
    lt_of_lt_of_le (by norm_num) (support hn)
  have hb : z ∈ band := unit_price hu
  have w := ha.wind a.j
  have cone := (w.route hb (w.mem_route hb hh)).2
  have fee := (h.discrepancy hc (ha.zone_test le_rfl hx)).2 z.2 hu cone
  simpa only [zero_add, correction] using (mask_price m v z).mul fee.sub_symm

/-- Full exit earnings: fill in the angles at which peeling could
have lost accuracy. -/
private theorem restored (h : a.DepositAfterPeel r P s Q)
    (ha : a.Sight) (m : Border a W)
    {R : Suite K}
    (hr : ∀ v z, z ∈ band → z ∉ (a.plan a.j).waste v →
      (R v).target z = (Q v).target z + correction a s Q W v z)
    {k v x} (hx : x ∈ a.U a.sched.hi k v) :
    a.Reaches s R a.sched.hi.θ (bank a.z a.j.castSucc k) v x := by
  have p := h.ahead k hx
  refine ⟨p.1, ?_⟩
  intro ξ hu cone
  have hb : (x, ξ) ∈ band := unit_price hu
  have hv := (ha.wind a.j).waste hb (ha.zone_test le_rfl hx)
    (ha.cone_in a.sched.hi.θ_bounds.1.le cone)
  have clear := m.clear _ _ (ha.zone_mono le_rfl le_rfl (Fin.zero_le _) hx)
  rw [hr v _ hb hv, correction, clear, sub_zero, one_mul]
  obtain hh | hh := le_total ((a.plan a.j).haze v (x, ξ)) (K.real a.sched.hi.h)
  · have fit := p.2 _ hu ⟨cone, hh⟩
    rw [add_sub_right_comm]
    exact fit.add (by simpa only [zero_add] using (fumes_price a v (x, ξ)).mul fit.sub_symm)
  · have he : Fumes a v (x, ξ) = 1 := a.mist_one _ (headroom a) hh
    rw [he, one_mul, add_sub_cancel, sub_self]
    exact .zero

/-! ## Complete the pass -/

/-- Combinator: discharge a pass after peeling, repairing the fit. -/
theorem settle [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [Plate.Theory] [Incidence.Theory]
    {license : Cut → Shot → Prop}
    (h : a.DepositAfterPeel r P s Q) (hs : license a.j.castSucc s)
    (hc : Account a.toScene a.z a.j.succ r P)
    (ha : a.Wax) (nom : Joint a.breadth a.energy) :
    Gain a.toScene a.z license r P a.j.castSucc (a.y.cheap a.j / 2) := by
  have e : a.sched.lo < a.sched.hi := by
    change a.sched.lo.val < a.sched.hi.val
    rarith [a.sched.hi_val]
  obtain ⟨W, m⟩ := ha.zoneMask e a.j.castSucc 0
  have hj := h.joint ha.toSight m
  have paid (v) : Paid a.capital (correction a s Q W v) := by
    intro z hz
    obtain ⟨y, l, hu, hl, hp, rfl, -⟩ := unit_cut hz
    rw [hj.conic v (unit_price hu).ne_zero hl]
    simpa only [zero_add] using hp.mul (h.price_unit hc ha.toSight m v y hu)
  obtain ⟨R, hw, ht, hr⟩ :=
    h.repair ha.toSight nom hj paid (fun _ _ _ => support) (h.screw ha.toSight m)
  have tr := h.trail.mono a.capital_half
  refine ⟨s, R, hs, hw, ⟨?_, fun _ _ _ => h.restored ha.toSight m hr⟩, tr, ht⟩
  intro i hi v x hx
  have eij : i < a.j := hi
  have e' : i.succ ≤ a.j.succ := Fin.succ_le_succ_iff.mpr eij.le
  have price : 54 * a.y.p i ≤ a.y.cheap a.j / 2 := by
    rarith [entry_gap a.y eij, (cheap_P a.y i).2, P_pos a.y i]
  exact earn_turn (ht.mono price) (((tr.fee v x).mono price).earn (hc.current i e' hx))

end Sale.DepositAfterPeel

/-! ## Cashing the earnings through a peel

Some support for instantiating the premises of `settle`.
-/

namespace Sale

variable {a : Sale} {P Q : Suite K} {o r s : Shot} {t : Trim} {k : Rank}

/-- Establish confidence from the opening frame, using the
fastest rank. -/
theorem confident (ha : a.Sight) (hc : Account a.toScene a.z a.j.succ o P)
    (openFee : Trail a.toScene a.z r o a.z.cap)
    (nominal : ∀ v z, z ∈ band →
      Price (trust a.y) (r.graph v z - a.energy v z)) :
    a.Confidence P := by
  intro v z hu hx hb
  have hz : z.1 ∈ a.test 0 v := by
    refine ⟨hx, ?_⟩
    have em : a.core (-1) 0.96 v = ∅ := ha.terrain.empty ⟨by norm_num, le_rfl⟩ v
    change z.1 ∉ a.core (-1) 0.96 v
    rw [em]
    exact notMem_empty _
  have fit := hc.current 0 (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)) hz
  have e : trust a.y ≤ 54 * a.y.p 0 := by
    rarith [trust_gap a.y, cheap_pos a.y 0, (cheap_P a.y 0).1]
  have e' : trust a.y ≤ a.z.cap := by
    rarith [e, p_min a.y a.j, a.sched.current_cap]
  have hr := ((openFee.fee _ _).mono e').earn (Shot.Earn.weaken fit e)
  exact (hr.2 z.2 hu hb).sub_trans (nominal _ _ (unit_price hu))

abbrev balance (a : Sale) (k) := bank a.z a.j.castSucc k

theorem balance_le (a : Sale) (k) : a.balance k ≤ a.sched.frozen k := by
  rarith [a.sched.target_exit k, a.sched.frozen_eq k, toll_pos a.z]

/-- Appeal to two peel pledges to cash the density and optical
earnings, respectively. The optical pledge can use an angular and
spatial buffer. -/
theorem cash [ArcTheory] (ha : a.Sight) (m : a.Margin)
    (hw : a.Win P r t k (a.sched.frozen k) (a.sched.frozen k))
    (ht : t ∈ a.sched.window)
    (density : ∀ v,
      (∀ x ∈ a.U t k v, Price (a.balance k) ((r.prize v).E x)) →
      ∀ x ∈ a.U t k v, Price (a.balance k) ((s.prize v).E x))
    (graph : ∀ v z, Query a.toGeography a.j v z →
      (∀ y ∈ disc a.buffer z, y.2 ⬝ᵥ y.2 = 1 →
        Price (a.balance k) ((P v).target y - r.graph v y)) →
      Price (a.balance k) ((Q v).target z - s.graph v z)) :
    a.Win Q s a.sched.hi k (a.balance k) (a.balance k) := by
  intro v x hx
  have hl := a.sched.window_upper ht
  have hx' := ha.zone_mono hl.le le_rfl le_rfl hx
  refine ⟨density v (fun _ h => (hw h).1.mono (a.balance_le _)) x hx', ?_⟩
  intro ξ hu hb
  apply graph v (x, ξ) (ha.query hu hx hb)
  intro y hy hv
  have hy' := ha.zone_stable hx' hy.fst
  suffices h : a.bright t a.j v y from ((hw hy').2 y.2 hv h).mono (a.balance_le _)
  have bandmem : (x, ξ) ∈ band := unit_price hu
  exact ⟨Scene.cone_move m (Trim.θ_strict hl) bandmem
      (Scene.radius_scan m (ha.zone_scan hx)) hy hb.1, by
    have hd : High 0 ((a.plan a.j).haze v y - (a.plan a.j).haze v (x, ξ)) := by
      apply (ha.wind a.j).haze_disc (p := (v, (x, ξ))) (q := (v, y)) bandmem
      apply disc_anti (show a.y.B0 ≤ 1000 * a.y.B0 by rarith [a.y.B0_pos])
      rw [disc_prod]
      exact ⟨mem_disc_self, hy⟩
    have hs := Trim.h_strict hl
    have he := (le_abs_self _).trans_lt (hd.abs_lt (gap hs))
    rw [abs_of_pos (sub_pos.mpr (K.real_strictMono hs))] at he
    exact (sub_le_sub_iff_right _).mp
      (he.le.trans (sub_le_sub_left hb.2 _))⟩

end Sale
end

/-!
# Setting up a correction

Layout for using coverage. At a correction we'll target a zone
in space and a zone in angle. We trim them and the demand plume;
there's latitude for the correction to use a somewhat bigger plume,
plus waste rules and leakage pledges for the result. We arrange all
this with masks of satisfactory width.
-/

open ZoomCalc Year Plate

variable [Zoom]

/-- Intermediate trims, and masks.
The correction can be asked to work where `W` and `T` are low,
and can use `W` high as an outlet (waste).

Where `T` is high, *and* we care about accuracy, we are away
from the plume at the start of the correction; we already have
expensive claims.
-/
structure Layout where
  inner : Trim
  outer : Trim
  W : StagePt → K
  T : StagePt → K
  barrier : StagePt → K
  G : Family K

variable [Request] [Design] [Forecast]

namespace Sale
variable (a : Sale)

/-- Where we'll target the optics. -/
def see (u : Trim) (k : Rank) (v : K) (z : Pt K) : Prop :=
  z.2 ⬝ᵥ z.2 = 1 ∧ z.1 ∈ a.U u k v ∧ a.bright u a.j v z

/-- Coverage plea. -/
def plea (L : Layout) :=
  a.door a.j L.outer.plume L.inner.plume L.outer.h L.inner.h L.inner.θ L.outer.θ

structure Designed (L : Layout) (t u : Trim) (k : Rank) : Prop where
  open_in : t < L.inner
  lt : L.inner < L.outer
  close_out : L.outer < u
  cover : (a.plea L).Coverage
  waste : a.Mask (a.U u k) (a.U L.outer k) L.W
  trim : a.Mask (a.plume t a.j) (a.plume L.inner a.j) L.T
  barrier : a.Mask (a.plume L.outer a.j) (a.plume u a.j) L.barrier
  shade : a.Shade a.j t u L.G

theorem design [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]
    {a : Sale} (ha : a.Wax) (m : a.Margin) (op : a.Open)
    {d : ℝ} {t u : Trim} (h : a.sched.Advance d t u) (k : Rank) :
    ∃ L, a.Designed L t u k := by
  obtain ⟨r, h1, hr⟩ := exists_between h.lt
  obtain ⟨s, h2, h3⟩ := exists_between hr
  have rw' := a.sched.window_mid h.before h.after h1.le hr.le
  have sw := a.sched.window_mid rw' h.after h2.le h3.le
  obtain ⟨W, hw⟩ := ha.zoneMask h3 a.j.castSucc k
  obtain ⟨T, ht⟩ := ha.plumeMask h1 a.j
  obtain ⟨b, hb⟩ := ha.plumeMask h3 a.j
  obtain ⟨G, hg⟩ := Scene.shade (ha.wind a.j) m h.lt
  refine ⟨⟨r, s, W, T, b, G⟩, h1, h2, h3, ?_, hw, ht, hb, hg⟩
  have lo : 0.07 < s.plume := lt_trans (by norm_num) (s.h_lower.trans s.h_plume)
  exact op a.j _ _ _ _ _ _ lo (Trim.plume_strict h2) r.plume_upper s.h_mem.1
    (Trim.h_strict h2) (a.sched.plume_cross rw' sw)
    r.θ_bounds.1 (Trim.θ_strict h2) s.θ_bounds.2

namespace Designed
variable {a : Sale} {L : Layout} {t u : Trim} {k : Rank} {v : K} {x : K4}
variable (h : a.Designed L t u k)
include h

private theorem outer (low : L.W (v, x) ≠ 1) : x ∈ a.U L.outer k v :=
  not_not.mp fun hn => low (h.waste.dense v x hn)

theorem zone (ha : a.Sight) (low : L.W (v, x) ≠ 1) : x ∈ a.U t k v :=
  ha.zone_mono (h.open_in.trans h.lt).le le_rfl le_rfl (h.outer low)

theorem waste_paid {z} (hz : z ∈ (a.plea L).waste) : L.W z = 1 := by
  by_contra low
  have e := h.outer low
  rcases hz with hc | hn
  · exact e.1.2 hc
  · exact hn (Scene.Sight.scan_of_sweep e.1.1)

theorem demand (ha : a.Sight) (low : L.W (v, x) ≠ 1) (low' : L.T (v, x) ≠ 1) :
    (v, x) ∈ (a.plea L).demand := by
  have e := ha.zone_mono h.lt.le le_rfl le_rfl (h.outer low)
  exact ⟨⟨Scene.Sight.scan_of_sweep e.1.1,
    not_not.mp fun hn => low' (h.trim.dense v x hn)⟩, e.1.2⟩

theorem away (ht : L.T (v, x) ≠ 0) : x ∉ a.plume t a.j v :=
  fun hx => ht (h.trim.clear v x hx)

/-- If the demand masks are low, we're in the incoming angular zone. -/
theorem seen (ha : a.Sight) {z : Pt K} (hu : z.2 ⬝ᵥ z.2 = 1)
    (low : L.W (v, z.1) ≠ 1) (low' : L.G v z ≠ 1) :
    a.see t k v z :=
  let hx := h.zone ha low
  ⟨hu, hx, not_not.mp fun hn => low' (h.shade.dense (unit_price hu) (ha.zone_scan hx) hn)⟩

theorem angle_clear (ha : a.Sight) {z} (hs : a.see u k v z) : L.G v z = 0 :=
  h.shade.clear (unit_price hs.1) (ha.zone_scan hs.2.1) hs.2.2

end Designed

/-! ## Optical angles -/

variable {a : Sale} {k : Rank} {v : K} {z : Pt K} {t u : Trim}

theorem see_query (ha : a.Sight) (hs : a.see t k v z) :
    Query a.toGeography a.j v z :=
  ha.query hs.1 hs.2.1 hs.2.2

theorem see_mono (ha : a.Sight) (he : t ≤ u) (hs : a.see u k v z) :
    a.see t k v z :=
  ⟨hs.1, ha.zone_mono he le_rfl le_rfl hs.2.1, ha.bright_mono he hs.2.2⟩

theorem see_confident (ha : a.Sight) {P} (h : a.Confidence P) (hs : a.see t k v z) :
    Price (trust a.y) ((P v).target z - a.energy v z) :=
  h v z hs.1 (ha.zone_scan hs.2.1) (ha.cone_in t.θ_bounds.1.le hs.2.2.1)

end Sale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
