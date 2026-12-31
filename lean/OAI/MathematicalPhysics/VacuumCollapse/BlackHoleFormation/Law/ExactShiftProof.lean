module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration.BridgeSegment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line.ExactShift
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.Trunk.BridgePassage

/-!
# Shifting a signal

Here we prove the shift inequalities used to get exact thresholds on
every segment. The key is `slide` which tolerates a small loss
proportional to the segment parameter change. Combining this with the
slope bounds on edge clearance we get the sharp shift inequalities:
a single successful signal implies exact eligibility at other parameters,
for any target. No lower cutoff on the parameter difference. We keep a
weakening to also handle limits of visibility (possibly losing all
visibility and just achieving a small negative gap).

All comparisons are uniform in the necessary sense, including in the
emission point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Physical Set

public structure Gauge (C L : ℝ) (d : Backdrop) : Prop where
  valid : d.Valid 40 0.00000001
  horizon : d.h.Good d.g d.m C
  delay : d.Delay L

open Calibration Transit SmoothBranching.Ultra Filter Kerr Real
open scoped Topology

section
variable {a : Hearth} {L : Beacon} {C M : ℝ}

/-! ## Reachable macro gaps -/

def clearance (c : Case a L) (n : V 3) := c.b.f n - c.d.h (0, n)

/-- Able to reach at least this much auxiliary gap. -/
def touch (c : Case a L) (p : V 4) (x : ℝ) :=
  ∃ n, rad n = 1 ∧ ∃ r ∈ Ico (1/100) wallX, x ≤ c.d.h (0, n) - r ∧
    Trunk.Reached c.s p (c.deck.c.symm (polar 0 r n))

structure View (C M : ℝ) (c : Case a L) : Prop where
  late : Late c.deck c.p c.d
  gauge : Gauge C M c.d
  room : MapsTo c.s.seat.panel World.iCoords c.scene.R
  clear : ∀ n, rad n = 1 → 0 ≤ clearance c n

lemma fee_pos (M : ℝ) : 0 < Late.fee M := (exp_pos _).trans_le (le_max_right _ _)

namespace View
open SmoothBranching.Ultra.Extensions
variable {c : Case a L} (h : View C M c) {n : V 3} {p : V 4}

include h

lemma range (n : V 3) : c.d.h (0, n) ∈ Ioo (1/3) wallX :=
  let ⟨l, u⟩ := h.gauge.horizon.range (u := (0, n)) (by norm_num)
  ⟨lt_trans (by norm_num) l, u.trans (by norm_num [wallX])⟩

lemma send (hp : p ∈ World.iCoords) (θ u) :
    c.sol.sky.sendsChron (c.place p) (u, θ) ↔
      c.scene.h.Chron c.scene.D (c.s.seat.panel p) (c.deck.e (u, θ)) :=
  h.late.signal.map_sendsChron (h.room hp) (h.late.dom u θ)

omit h in
lemma seam_coord (c : Case a L) (k : rad n = 1) {r} (l : r ∈ Ioo 0 wallX) :
    polar 0 r n ∈ c.deck.half ∧
      c.d.h.gap (polar 0 r n) = c.d.h (0, n) - r := by
  have t := l.2.trans wallX_lt_two
  rw [Deck.mem_half, Height.gap, x_polar _ t k, ang_polar _ t k]
  exact ⟨⟨le_refl 0, l.1.le, l.2⟩, rfl⟩

lemma compare [Lor.PathTheory] [Deck.API] (k : rad n = 1) {r} (lr : r ∈ Ico (1/100) wallX)
    {θ u} (hu : 0 ≤ c.depth θ u) :
    Compare (Late.fee M) (c.d.h (0, n) - r) (exp (-c.depth θ u))
      (c.scene.h.Chron c.scene.D (c.deck.c.symm (polar 0 r n)) (c.deck.e (u, θ))) := by
  obtain ⟨m, e⟩ := seam_coord c k ⟨lt_of_lt_of_le (by norm_num) lr.1, lr.2⟩
  rw [← e]
  exact (h.late.tariff h.gauge.horizon h.gauge.delay).2 _ m zero_le_one
    (by rw [x_polar _ (lr.2.trans wallX_lt_two) k]; exact lr.1) _ _ hu

lemma deck_radius (k : rad n = 1) {q} (small : q ≤ 1/4) : 1/100 ≤ c.b.f n - q := by
  have high := (h.range n).1.trans_le (sub_nonneg.mp (h.clear n k))
  exact (sub_le_sub high.le small).trans' (by norm_num)

lemma deck {q} (land : Landing c.s n q) (small : q ≤ 1/4) :
    c.b.f n - q ∈ Ico (1/100) wallX :=
  ⟨h.deck_radius land.unit small, land.depth ▸ land.deck.2⟩

variable [Lor.PathTheory]

lemma cost [Deck.API] {q} (land : Landing c.s n q) (small : q ≤ 1/4)
    {θ u} (hu : 0 ≤ c.depth θ u)
    (tr : c.scene.h.Chron c.scene.D (c.s.foot.ff (exitY c.b n q)) (c.deck.e (u, θ))) :
    (Late.fee M)⁻¹ * exp (-c.depth θ u) ≤ q - clearance c n := by
  rw [clearance, sub_sub_eq_add_sub, add_comm q, ← sub_sub_eq_add_sub,
    inv_mul_le_iff₀ (fee_pos M)]
  exact (h.compare land.unit (h.deck land small) hu).1 tr

lemma touch_land {q} (land : Landing c.s n q) (small : q ≤ 1/4)
    {x} (hi : x ≤ q - clearance c n)
    {w} (got : Trunk.Reached c.s p w)
    (tr : c.scene.h.Chron c.scene.D w (c.s.foot.ff (exitY c.b n q))) :
    touch c p x := by
  rw [clearance, sub_sub_eq_add_sub, add_comm q, ← sub_sub_eq_add_sub] at hi
  exact ⟨_, land.unit, _, h.deck land small, hi, Lor.Causal.trans got
    (tr.causal (h.late.ok.goodOn.mono h.late.ok.DA))⟩

variable [Lor.PushAPI]

lemma sends [Deck.API] (hp : p ∈ World.iCoords) {x} (hx : touch c p x)
    (θ u) (hu : 0 ≤ c.depth θ u) (lt : Late.fee M * exp (-c.depth θ u) < x) :
    c.sol.sky.sendsChron (c.place p) (u, θ) := by
  obtain ⟨n, k, r, lr, hi, got⟩ := hx
  exact (h.send hp θ u).mpr (h.late.signal.outflow.pushUp.right got
    (not_not.mp (mt (h.compare k lr hu).2 (lt.trans_le hi).not_ge)))

/-! ### Zero-gap limit strictly past contact -/

omit h in
lemma closed_seen {M N : Mfd 4} {g : Lor M} {R : Set M}
    {a : Bridge M N} (s : a.Good g R) :
    a.h.PastSet a.D (closure a.seen) := by
  intro x y hxy hy
  refine mem_closure_iff_frequently.mpr ((s.outflow.frequent hxy.left_mem).mono fun _ hz => ?_)
  obtain ⟨_, m, t⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (eventually_nhdsWithin_iff.mp
      (s.outflow.eventually_right (s.outflow.pushUp.left hz hxy)))).exists
  exact s.past_seen ((t (s.subset m.1)).causal s.continuous) m

omit h [Lor.PathTheory] [Lor.PushAPI] in
lemma polar_cont : Continuous (fun z : ℝ × V 3 => polar 0 z.1 z.2) :=
  (contDiff_polar (k := 1) contDiff_const contDiff_fst contDiff_snd).continuous

omit [Lor.PathTheory] [Lor.PushAPI] in
lemma zero_gap (k : rad n = 1) (clear : 0 < clearance c n)
    {r : ℝ} (rp : 0 < r) (gap : r ≤ c.d.h (0, n)) :
    polar 0 r n ∈ c.deck.half ∧
      c.deck.c.symm (polar 0 r n) ∈ c.scene.R ∩ closure c.sol.sky.seen := by
  have lt := gap.trans_lt (h.range n).2
  have t := lt.trans wallX_lt_two
  obtain ⟨m, ok⟩ := h.late.seam (y := polar 0 r n) rfl
    (by rw [x_polar _ t k]; exact ⟨rp, lt⟩)
    (by rw [ang_polar _ t k, x_polar _ t k]; exact sub_pos.mpr (gap.trans_lt (sub_pos.mp clear)))
  have cont : ContinuousAt (fun r => c.deck.c.symm (polar 0 r n)) r :=
    (c.deck.c.symm.continuousAt (h.late.ok.target_half m)).comp (f := fun r => polar 0 r n)
      (polar_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
  refine ⟨m, ok, isClosed_closure.mem_of_tendsto
    (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio r))) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT rp] with r' l
  obtain ⟨m, e⟩ := seam_coord c k ⟨l.1, l.2.trans lt⟩
  have pos : 0 < x (polar 0 r' n) := by rw [x_polar _ (l.2.trans t) k]; exact l.1
  apply subset_closure
  apply (h.late.seen _ ⟨h.late.ok.late m, (h.late.ok.W_symm m).mpr pos⟩).mpr
  rw [h.late.ok.right m, e]
  exact sub_pos.mpr (l.2.trans_le gap)

lemma closed (hp : p ∈ World.iCoords)
    (clear : ∀ n, rad n = 1 → 0 < clearance c n)
    (freq : ∃ᶠ x in 𝓝[<] (0 : ℝ), touch c p x) :
    c.place p ∈ closure c.sol.sky.visible := by
  have s := h.late.signal
  apply (s.map_closure_visible (h.room hp)).mpr
  by_contra no
  apply freq
  refine nhdsWithin_le_nhds (eventually_iff_near.mpr fun x nx => ?_)
  refine ev_not.mpr fun e => no ?_
  obtain ⟨n, u⟩ := ev_exists.mp e
  obtain ⟨r, m⟩ := ev_exists.mp u.right
  obtain ⟨n₀, k, nn⟩ := (isCompact_rad_eq 1).exists_near u.left
  obtain ⟨r₀, l, nr⟩ := isCompact_Icc.exists_near (m.left.mono fun h => Ico_subset_Icc_self h)
  have lim := ((Near.const 0).prodMk nn).map_nhds
    (h.gauge.horizon.cd (u := (0, n₀)) (by norm_num)).continuousAt
  obtain ⟨k', ok, seen⟩ := h.zero_gap k (clear n₀ k)
    (lt_of_lt_of_le (by norm_num) l.1)
    (sub_nonneg.mp (le_of_tendsto_of_tendsto nx (lim.sub nr) m.right.left))
  exact closed_seen s.bridge
    (s.gh.causal_of_tendsto (h.room hp).1 ok.1 tendsto_const_nhds
      (((nr.prodMk nn).map_nhds polar_cont.continuousAt).map_nhds
        (c.deck.c.symm.continuousAt (h.late.ok.target_half k')))
      m.right.right)
    seen

end View

/-! ## Sliding and clearance -/

structure Window (t : Team) (y : V 3) (C M k K : ℝ) : Prop where
  width : 0 < t.width y
  pos : 0 < k
  le : k ≤ K
  fee_lo : k ≤ (Late.fee M)⁻¹
  fee_hi : Late.fee M ≤ K
  view {s} : s ∈ Ico 0 (t.width y) → View C M (t.sample y s)
  change {s s'} : s ∈ Ico 0 (t.width y) → s' ∈ Ico 0 (t.width y) → s ≤ s' →
    ∀ n, rad n = 1 →
      clearance (t.sample y s') n - clearance (t.sample y s) n ∈
        Icc (2*k * (s'-s)) ((K-k) * (s'-s))

variable {t : Team} {y : V 3} {k K : ℝ}

lemma window (ok : t.OK) (hy : y ∈ t.disk) (on : t.On {d | Gauge C M d}) :
    ∃ k K, Window t y C M k K := by
  obtain ⟨l, lp, m, mp, v⟩ := (ok.scenario.segment y hy).slope
  let k := min (l/2) (Late.fee M)⁻¹
  have kl : 2*k ≤ l := (le_div_iff₀' zero_lt_two).mp (min_le_left ..)
  obtain ⟨K, hi, fee⟩ := exists_ge_ge (m+k) (Late.fee M)
  refine ⟨k, K, ok.width_pos hy, lt_min (half_pos lp) (inv_pos.mpr (fee_pos _)),
    (le_add_of_nonneg_left mp.le).trans hi, min_le_right .., fee, ?_, ?_⟩
  · intro s hs
    have u := ok.sample hy hs
    exact ⟨lateGap ok hy hs, on _ (ok.dom hy hs),
      (u.ready.record _ (le_max_left ..) (le_max_right ..)).rangeI,
      fun n k => sub_nonneg.mpr (u.phase.long (le_add_of_nonneg_right hs.1) n k)⟩
  · intro s s' hs hs' d n k
    have eq {s} (hs : s ∈ Ico 0 (t.width y)) :
        clearance (t.sample y s) n = t.run.edge (t.plan.C y + s, y) n -
          (t.plan.d (t.plan.C y + s, y)).h (0, n) := by
      rw [clearance, Team.sample, ok.route.edge _ (ok.dom hy hs),
        show (t.get (t.atGap y s)).d = _ from congrFun ok.backs _]
      rfl
    have e := v (t.plan.C y + s) (ok.dom hy hs).1 (t.plan.C y + s') (ok.dom hy hs').1
      (by gcongr) n k
    dsimp only at e
    rw [add_sub_add_left_eq_sub] at e
    rw [eq hs, eq hs']
    have l := sub_nonneg.mpr d
    exact ⟨(mul_le_mul_of_nonneg_right kl l).trans e.1,
      e.2.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hi) l)⟩

variable (w : Window t y C M k K)

structure Request (t : Team) (y : V 3) (k K s s' d x : ℝ) : Prop where
  left : s ∈ Ico 0 (t.width y)
  right : s' ∈ Ico 0 (t.width y)
  ne : s ≠ s'
  floor : -(k * s') < x
  earlier : s' < s → x ≤ k * (s - s')
  later : s < s' → x ≤ k * exp (-d) - K * (s' - s)

include w

lemma Window.height {s} (hs : s ∈ Ico 0 (t.width y)) {n} (u : rad n = 1) :
    k * s ≤ clearance (t.sample y s) n := by
  have z := left_mem_Ico.mpr w.width
  have h := (w.change z hs hs.1 n u).1
  rw [sub_zero] at h
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left w.pos.le one_le_two) hs.1).trans
    (h.trans (sub_le_self _ ((w.view z).clear _ u)))

/-- Loss k (per unit parameter change) of radial depth still leaves
enough gap for the request; in particular depth stays positive. -/
lemma Window.allowance {s s' d x} (r : Request t y k K s s' d x)
    {n} (u : rad n = 1)
    {q} (h : (Late.fee M)⁻¹ * exp (-d) ≤ q - clearance (t.sample y s) n) :
    let q' := q - |s'-s| * k
    0 < q' ∧ x ≤ q' - clearance (t.sample y s') n := by
  intro q'
  suffices x ≤ q' - clearance (t.sample y s') n by
    exact ⟨by linarith only [this, r.floor, w.height r.right u], this⟩
  have cost := (mul_le_mul_of_nonneg_right w.fee_lo (exp_pos _).le).trans h
  dsimp only [q']
  rcases r.ne.lt_or_gt with l | l
  · rw [abs_of_pos (sub_pos.mpr l)]
    refine (r.later l).trans ?_
    linear_combination cost + (w.change r.left r.right l.le n u).2
  · rw [abs_of_neg (sub_neg.mpr l)]
    refine (r.earlier l).trans ?_
    have gap := (mul_nonneg w.pos.le (exp_pos _).le).trans cost
    linear_combination gap + (w.change r.right r.left l.le n u).1

variable (ok : t.OK) (hy : y ∈ t.disk)

omit w in
include ok hy in
lemma trunk : ∃ I ∈ 𝓝 (t.plan.C y), Trunk I (fun r => (t.get (r, y)).s) := by
  have g := ok.scenario.segment y hy
  obtain ⟨I, cmp, m, sub⟩ := exists_compact_subset isOpen_Ioo
    (show t.plan.C y ∈ Ioo t.l 1 from ⟨g.left.trans g.between, g.right⟩)
  exact ⟨I, mem_interior_iff_mem_nhds.mp m, cmp, ⟨_, interior_subset m⟩,
    restrict_series (ok.route.series y hy) sub,
    fun k => ⟨_, _, (ok.each _ ⟨sub k, hy⟩).ready⟩⟩

attribute [local irreducible] Pulse.Old.Web.addr

variable [Lor.PathTheory] [Deck.API] [Pulse.Old.AddressAPI] [Chamber.API]
variable (base : (t.line y).Base)
include ok hy base

lemma Window.pay {s s' : Hy ℝ}
    (ns : Near (𝓝 0) s) (ns' : Near (𝓝 0) s')
    {p : Hy (V 4)} (hp : Ev (p ∈ World.iCoords)) (np : Near atTop (p 0))
    {θ : Hy (sph 2)} {u x : Hy ℝ}
    (req : Ev (Request t y k K s s' ((t.sample y s).depth θ u) x))
    (hu : Ev (0 ≤ (t.sample y s).depth θ u))
    (send : Ev ((t.sample y s).sol.sky.sendsChron ((t.sample y s).place p) (u, θ))) :
    Ev (touch (t.sample y s') p x) := by
  obtain ⟨I, i, h⟩ := trunk ok hy
  let c : Hy (Case t.a t.beacon) := t.sample y s
  let c' : Hy (Case t.a t.beacon) := t.sample y s'
  have nb : Near (𝓝 (t.plan.C y)) (t.plan.C y + s) := by
    simpa using (Near.const (t.plan.C y)).add ns
  have nb' : Near (𝓝 (t.plan.C y)) (t.plan.C y + s') := by
    simpa using (Near.const (t.plan.C y)).add ns'
  have v : Ev (View C M c) := req.mono fun r => w.view r.left
  let z : Ultra.Family c.scene.N := c.deck.e (u, θ)
  have target : Ev ({z} ⊆ c.scene.D \ c.scene.R) :=
    v.mono fun v => singleton_subset_iff.mpr (v.late.target u θ)
  have yes : Ev (Accepted c.scene {z} (c.s.seat.panel p)) := by
    filter_upwards [v, hp, send] with _ v hp send
    exact ⟨z, rfl, (v.send hp θ u).mp send⟩
  obtain ⟨r, n, q, ride, small, data⟩ :=
    h.passage base.market base.premium (nb.mem i) target hp np yes
  let q' : Hy ℝ := q - |s'-s| * k
  have ok : Ev (0 < q' ∧ x ≤ q' - clearance c' n) := by
    filter_upwards [data, v, req, hu, small.ev (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1/4))] with _ data v req hu small
    obtain ⟨_, _, land, _, rfl, get⟩ := data
    exact w.allowance req land.unit (v.cost land small hu get)
  have tiny : Near (𝓝 0) |s'-s| := by
    have t := (ns'.sub ns).abs
    rw [sub_self, abs_zero] at t
    exact t
  have pos : Ev (0 < |s'-s|) := req.mono fun r =>
    abs_pos.mpr (sub_ne_zero.mpr r.ne.symm)
  obtain ⟨d, step⟩ : ∃ d : ℝ, Ev ((t.plan.C y+s') - (t.plan.C y+s) = |s'-s| * d) := by
    rcases ev_or.mp (Ev.of_forall (le_total 0 (s'-s))) with l | l
    · exact ⟨1, l.mono fun l => by simp [abs_of_nonneg l]⟩
    · exact ⟨-1, l.mono fun l => by simp [abs_of_nonpos l]⟩
  have get := h.slide i nb nb' ride data.left (data.mono fun g => g.2.2.1.unit)
    small tiny pos step w.pos (Ev.of_forall rfl) ok.left
  have small' : Near (𝓝 0) q' := by simpa using small.sub (tiny.mul (.const k))
  filter_upwards [req, data, get, ok, nb'.mem i, small'.ev (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1/4))] with _ req data get ok m small
  exact (w.view req.right).touch_land get.1 small ok.2 (data.2.1 _ m) get.2

lemma Window.final [Lor.PushAPI] : (t.line y).Shiftable := by
  have uniform : ∀ᶠ T in atTop, ∀ p ∈ Line.late T,
      ∀ s ∈ Icc 0 T⁻¹, ∀ s' ∈ Icc 0 T⁻¹, ∀ θ u x,
        Request t y k K s s' ((t.sample y s).depth θ u) x →
        0 ≤ (t.sample y s).depth θ u →
        (t.sample y s).sol.sky.sendsChron ((t.sample y s).place p) (u, θ) →
        touch (t.sample y s') p x := by
    refine eventually_iff_near.mpr fun T nt => ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun s' => ev_imp.mpr fun hs' =>
      ev_forall.mpr fun θ => ev_forall.mpr fun u => ev_forall.mpr fun x => ?_
    have n {s : Hy ℝ} (g : Ev (s ∈ Icc 0 T⁻¹)) : Near (𝓝 0) s :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (nt.map tendsto_inv_atTop_zero) g.left g.right
    have np : Near atTop (p 0) := tendsto_atTop_mono' _ (hp.right.mono le_of_lt) nt
    exact ev_imp.mpr fun r => ev_imp.mpr fun hu => ev_imp.mpr
      (w.pay ok hy base (n hs) (n hs') (hp.left.mono fun m => interior_subset m) np r hu)
  obtain ⟨T, action, pos, width⟩ := (uniform.and ((eventually_gt_atTop 0).and
    (tendsto_inv_atTop_zero.eventually (gt_mem_nhds w.width)))).exists
  have sub : Icc 0 T⁻¹ ⊆ Ico 0 (t.width y) := fun _ m => ⟨m.1, m.2.trans_lt width⟩
  refine ⟨T⁻¹, inv_pos.mpr pos, T, k, w.pos, K, w.le, ?_⟩
  intro p hp
  have hp' := interior_subset hp.1
  refine ⟨(fun s => touch (t.sample y s) p), ?_, ?_, ?_⟩
  · intro s x hs hx θ u hu l
    exact (w.view (sub hs)).sends hp' hx θ u hu
      ((mul_le_mul_of_nonneg_right w.fee_hi (exp_pos _).le).trans_lt l)
  · intro s hs
    have m := sub ⟨hs.1.le, hs.2⟩
    exact (w.view m).closed hp'
      (fun _ k => (mul_pos w.pos hs.1).trans_le (w.height m k))
  · intro s s' x m m' ne θ u hu send floor earlier later
    exact action p hp s m s' m' θ u x ⟨sub m, sub m', ne, floor, earlier, later⟩ hu send

end

public theorem shiftable [Lor.PathTheory] [Lor.PushAPI] [Deck.API]
    [Pulse.Old.AddressAPI] [Chamber.API]
    {t : Team} (ok : t.OK) {y} (hy : y ∈ t.disk)
    {C L} (on : t.On {d | Gauge C L d})
    (b : (t.line y).Base) :
    (t.line y).Shiftable := by
  obtain ⟨_, _, w⟩ := window ok hy on
  exact w.final ok hy b

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
