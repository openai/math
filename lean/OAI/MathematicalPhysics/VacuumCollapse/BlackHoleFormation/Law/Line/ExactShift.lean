module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawExactLine
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.PositiveSteps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso

/-!
# From visibility band to exact threshold

`Shift` is one more comparison across a compact region, used here as
a hypothesis; it yields estimates down to *zero* gap (even the horizon
crossing assertion).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set Real
open scoped Topology

/-- Comparison for one point of the chamber. `touch h x` models
reachability of gap at least `x` at the macroscopic section. -/
public structure Shift (l : Line) (p : V 4) (H k K : ℝ)
    (touch : ℝ → ℝ → Prop) : Prop where
  sends {h x} : h ∈ Icc 0 H → touch h x → ∀ n u,
    0 ≤ l.depth h n u → K * exp (-l.depth h n u) < x →
      (l.s h).sky.sendsChron (l.place h p) (u, n)
  closed {h} : h ∈ Ioc 0 H →
    (∃ᶠ x in 𝓝[<] (0 : ℝ), touch h x) →
      l.place h p ∈ closure (l.s h).sky.visible
  shift {h h' x} : h ∈ Icc 0 H → h' ∈ Icc 0 H → h ≠ h' →
    ∀ {n u}, 0 ≤ l.depth h n u →
      (l.s h).sky.sendsChron (l.place h p) (u, n) →
      -(k * h') < x →
      (h' < h → x ≤ k * (h - h')) →
      (h < h' → x ≤ k * exp (-l.depth h n u) - K * (h' - h)) →
      touch h' x

namespace Shift

variable {l : Line} {p : V 4} {H k K : ℝ} {touch : ℝ → ℝ → Prop}

lemma mono (s : l.Shift p H k K touch) {H'} (hle : H' ≤ H) :
    l.Shift p H' k K touch where
  sends hh := s.sends ⟨hh.1, hh.2.trans hle⟩
  closed hh := s.closed ⟨hh.1, hh.2.trans hle⟩
  shift ha hb := s.shift ⟨ha.1, ha.2.trans hle⟩ ⟨hb.1, hb.2.trans hle⟩

abbrev seen (l : Line) (p : V 4) (H : ℝ) : Set ℝ :=
  {h ∈ Icc 0 H | l.place h p ∈ (l.s h).sky.visible}

structure Cut (l : Line) (H k K : ℝ) (p : V 4) (τ : ℝ) : Prop where
  kp : 0 < k
  le : k ≤ K
  small : K * H < k
  ready {h} : h ∈ Icc 0 H → l.Ready h
  bounds : τ ∈ Ioo 0 H
  sup : IsLUB (seen l p H) τ
  shift : ∃ touch, l.Shift p H k K touch

namespace Cut

variable {τ h : ℝ} (c : Cut l H k K p τ)
include c

lemma Kp : 0 < K := c.kp.trans_le c.le

lemma mem : τ ∈ Icc 0 H := Ioo_subset_Icc_self c.bounds

lemma often : ∃ᶠ h in 𝓝 τ, h ∈ seen l p H :=
  mem_closure_iff_frequently.mp (c.sup.mem_closure
    (let ⟨_, a, _⟩ := c.sup.exists_between c.bounds.1; ⟨_, a⟩))

lemma gap {h : ℝ} (hh : 0 ≤ h) : K * (τ - h) < k :=
  (mul_le_mul_of_nonneg_left ((sub_le_self _ hh).trans c.mem.2) c.Kp.le).trans_lt c.small

end Cut

lemma high (x : ℝ) (hx : 0 < x) (K : ℝ) :
    ∃ d ≥ 0, K * exp (-d) < x :=
  ((eventually_ge_atTop (0 : ℝ)).and
    ((tendsto_exp_neg_atTop_nhds_zero.const_mul K).eventually
      (gt_mem_nhds (by simpa using hx : K * 0 < x)))).exists

variable [Lor.PathTheory]

namespace Cut

variable {τ h : ℝ} (c : Cut l H k K p τ)
include c

lemma visible_of_touch (s : l.Shift p H k K touch)
    (hh : h ∈ Icc 0 H) {x} (hx : 0 < x) (e : touch h x) : h ∈ seen l p H := by
  obtain ⟨d, hd, hx⟩ := high _ hx K
  obtain ⟨n⟩ := (inferInstance : Nonempty (sph 2))
  obtain ⟨u, rfl⟩ := ((c.ready hh).depth n).2 d
  have σ := (c.ready hh).signal
  exact ⟨hh, σ.visible_iff.mpr ⟨_, σ.sends (s.sends hh e n u hd hx)⟩⟩

lemma outgoing (hv : h ∈ seen l p H) :
    ∃ n u, 0 ≤ l.depth h n u ∧
      (l.s h).sky.sendsChron (l.place h p) (u, n) := by
  have r := c.ready hv.1
  obtain ⟨⟨u, n⟩, hu⟩ := r.signal.visible_iff.mp hv.2
  obtain ⟨v, hv'⟩ := (r.depth n).2 0
  obtain ⟨w, hw⟩ := exists_gt (max u v)
  obtain ⟨a, b⟩ := max_lt_iff.mp hw
  exact ⟨n, w, hv' ▸ ((r.depth n).1 b).le, r.signal.later hu a (r.complete.symm.subset trivial)⟩

lemma touch_below (s : l.Shift p H k K touch)
    (hh : h ∈ Ico 0 τ) {x} (hx : x ∈ Ioo 0 (k * (τ - h))) :
    touch h x := by
  have j : ∀ᶠ a in 𝓝 τ, x < k * (a - h) :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).eventually (lt_mem_nhds hx.2)
  obtain ⟨a, va, j, ha⟩ := (c.often.and_eventually (j.and (lt_mem_nhds hh.2))).exists
  obtain ⟨_, _, hu, hv⟩ := c.outgoing va
  exact s.shift va.1 ⟨hh.1, hh.2.le.trans c.mem.2⟩ ha.ne' hu hv
    ((neg_nonpos.mpr (mul_nonneg c.kp.le hh.1)).trans_lt hx.1)
    (fun _ => j.le) (fun h => (ha.not_gt h).elim)

lemma upper (hh : h ∈ Icc 0 H) {n u}
    (hu : 0 ≤ l.depth h n u)
    (hv : (l.s h).sky.sendsChron (l.place h p) (u, n)) :
    k * exp (-l.depth h n u) ≤ K * (τ - h) := by
  have σ := (c.ready hh).signal
  have hτ := c.sup.1 ⟨hh, σ.visible_iff.mpr ⟨_, σ.sends hv⟩⟩
  by_contra! ht
  have j : ∀ᶠ a in 𝓝 τ, K * (a - h) < k * exp (-l.depth h n u) :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).eventually (gt_mem_nhds ht)
  obtain ⟨a, ha, j, b⟩ := ((frequently_gt_nhds τ).and_eventually
    (j.and (gt_mem_nhds c.bounds.2))).exists
  have h' := hτ.trans_lt ha
  have aH : a ∈ Icc 0 H := ⟨c.mem.1.trans ha.le, b.le⟩
  obtain ⟨_, s⟩ := c.shift
  exact ha.not_ge (c.sup.1 (c.visible_of_touch s aH (sub_pos.mpr j)
    (s.shift hh aH h'.ne hu hv
      ((neg_nonpos.mpr (mul_nonneg c.kp.le aH.1)).trans_lt (sub_pos.mpr j))
      (fun h => (h'.not_gt h).elim) (fun _ => le_rfl))))

lemma visible (hh : h ∈ Icc 0 H) :
    l.place h p ∈ (l.s h).sky.visible ↔ h < τ := by
  constructor
  · intro hv
    obtain ⟨_, _, hu, hv⟩ := c.outgoing ⟨hh, hv⟩
    exact sub_pos.mp (pos_of_mul_pos_right
      ((mul_pos c.kp (exp_pos _)).trans_le (c.upper hh hu hv)) c.Kp.le)
  · intro hτ
    obtain ⟨_, hx, hx'⟩ := exists_between (mul_pos c.kp (sub_pos.mpr hτ))
    obtain ⟨_, s⟩ := c.shift
    exact (c.visible_of_touch s hh hx (c.touch_below s ⟨hh.1, hτ⟩ ⟨hx, hx'⟩)).2

lemma closed :
    l.place τ p ∈ closure (l.s τ).sky.visible := by
  obtain ⟨_, s⟩ := c.shift
  apply s.closed ⟨c.bounds.1, c.mem.2⟩
  apply Eventually.frequently
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [lt_mem_nhds (neg_neg_of_pos (mul_pos c.kp c.bounds.1))] with x hx hx'
  have j : ∀ᶠ a in 𝓝 τ, K * (τ - a) < -x :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).eventually
      (gt_mem_nhds (by simpa using (show x < 0 from hx') : K * (τ - τ) < -x))
  obtain ⟨a, hv, j⟩ := (c.often.and_eventually j).exists
  have ha := (c.visible hv.1).mp hv.2
  obtain ⟨_, _, hu, hv'⟩ := c.outgoing hv
  exact s.shift hv.1 c.mem ha.ne hu hv' hx (fun h => (ha.not_gt h).elim)
    (fun _ => le_sub_iff_add_le.mpr
      ((lt_neg_iff_add_neg'.mp j).trans (mul_pos c.kp (exp_pos _))).le)

lemma lower (hh : h ∈ Ico 0 τ) {n u}
    (hu : 0 ≤ l.depth h n u)
    (hx : K * exp (-l.depth h n u) < k * (τ - h)) :
    (l.s h).sky.sendsChron (l.place h p) (u, n) := by
  obtain ⟨_, s⟩ := c.shift
  obtain ⟨_, a, b⟩ := exists_between hx
  exact s.sends ⟨hh.1, hh.2.le.trans c.mem.2⟩
    (c.touch_below s hh ⟨(mul_pos c.Kp (exp_pos _)).trans a, b⟩) n u hu a

lemma first [Lor.PushAPI] (hh : h ∈ Ico 0 τ) (n) :
    ∃ u, (l.s h).sky.first (l.place h p) n u ∧
      |l.depth h n u + log (τ - h)| ≤ log K - log k := by
  have g := sub_pos.mpr hh.2
  have hh' : h ∈ Icc 0 H := ⟨hh.1, hh.2.le.trans c.mem.2⟩
  have r := c.ready hh'
  obtain ⟨d, hd, hx⟩ := high _ (mul_pos c.kp g) K
  obtain ⟨_, rfl⟩ := (r.depth n).2 d
  obtain ⟨u, hu⟩ := r.signal.exists_first (r.signal.sends (c.lower hh hd hx))
  refine ⟨u, hu, ?_⟩
  have later {d : ℝ} (hd : 0 ≤ d) (lt : l.depth h n u < d) :
      k * exp (-d) ≤ K * (τ - h) :=
    let ⟨_, e⟩ := (r.depth n).2 d
    e ▸ c.upper hh' (e.symm ▸ hd) (r.signal.later hu.1
      ((r.depth n).1.lt_iff_lt.mp (e.symm ▸ lt))
      (r.complete.symm.subset trivial))
  have hd : 0 ≤ l.depth h n u := le_of_not_gt fun hn =>
    (c.gap hh.1).not_ge (by simpa using later le_rfl hn)
  have i : k * exp (-l.depth h n u) ≤ K * (τ - h) :=
    le_of_tendsto_of_frequently (tendsto_const_nhds.mul tendsto_id.neg.rexp)
      ((frequently_gt_nhds _).mono fun _ h => later (hd.trans h.le) h)
  have j := le_of_not_gt (mt (c.lower hh hd) (r.signal.first_iff.mp hu).2)
  apply abs_le.mpr
  constructor
  · have m := log_le_log (mul_pos c.kp (exp_pos _)) i
    rw [log_mul c.kp.ne' (exp_pos _).ne', log_exp, log_mul c.Kp.ne' g.ne'] at m
    linear_combination m
  · have m := log_le_log (mul_pos c.kp g) j
    rw [log_mul c.kp.ne' g.ne', log_mul c.Kp.ne' (exp_pos _).ne', log_exp] at m
    linear_combination m

lemma decreases [Lor.PushAPI] {q : V 4} {τ' : ℝ} (c' : Cut l H k K q τ')
    (he : l.g.Chron chamber p q) :
    τ' < τ := by
  have r := c.ready c'.mem
  have reg := r.signal.spacetime
  obtain ⟨_, hv, he⟩ := ((mem_closure_iff_frequently.mp c'.closed).and_eventually
    ((r.iso.map_chron he).eventually_right reg.toGoodOn reg.isOpen)).exists
  exact (c.visible c'.mem).mp (r.signal.past_visible (he.causal reg.toGoodOn) hv)

lemma upper_cont (hp : p ∈ chamber) {x} (hx : τ < x) :
    ∀ᶠ q in 𝓝 p, ∀ τ', Cut l H k K q τ' → τ' < x := by
  have r := c.ready c.mem
  obtain ⟨d, hd, e⟩ := high _ (mul_pos c.kp (sub_pos.mpr hx)) K
  obtain ⟨n⟩ := (inferInstance : Nonempty (sph 2))
  obtain ⟨u, rfl⟩ := (r.depth n).2 d
  have ns : ¬ (l.s τ).sky.sends (l.place τ p) (u, n) :=
    fun h => lt_irrefl τ ((c.visible c.mem).mp (r.signal.visible_iff.mpr ⟨_, h⟩))
  have ct := (r.iso.cdAt hp).continuousAt.tendsto.prodMk_nhds
      (tendsto_const_nhds (x := (u, n)))
  filter_upwards [ct.eventually (r.signal.eventually_not_sends (r.iso.mapsTo hp)
    (r.complete.symm.subset trivial) ns)] with _ ns τ' c'
  exact lt_of_not_ge fun ge => ns (r.signal.sends
    (c'.lower ⟨c.mem.1, hx.trans_le ge⟩ hd
      (e.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right ge _) c.kp.le))))

end Cut

omit [Lor.PathTheory] in
lemma open_late (T : ℝ) : IsOpen (late T) :=
  isOpen_interior.inter (isOpen_lt continuous_const (continuous_apply 0))

variable [Lor.PushAPI] {τ : V 4 → ℝ} {T : ℝ}
variable (cut : ∀ p ∈ late T, Cut l H k K p (τ p))
include cut

lemma continuous (hp : p ∈ late T) : ContinuousAt τ p := by
  have c := cut p hp
  have ev := (open_late T).eventually_mem hp
  apply tendsto_order.2
  constructor
  · intro x hx
    have hy := max_lt hx c.bounds.1
    have h : max x 0 ∈ Icc 0 H := ⟨le_max_right _ _, hy.le.trans c.mem.2⟩
    have r := c.ready h
    filter_upwards [ev, (r.iso.cdAt hp.1).continuousAt.eventually
      (r.signal.open_visible.eventually_mem ((c.visible h).mpr hy))] with _ hq hv
    exact (max_lt_iff.mp (((cut _ hq).visible h).mp hv)).1
  · intro x hx
    filter_upwards [ev, c.upper_cont hp.1 hx] with _ hq e
    exact e _ (cut _ hq)

lemma horizon (hp : p ∈ late T) {h} (hh : h ∈ Icc 0 H) :
    l.place h p ∈ (l.s h).sky.horizon (l.s h).R ↔ τ p = h := by
  have c := cut p hp
  have r := c.ready hh
  rw [Bridge.horizon, r.signal.open_visible.frontier_eq]
  constructor
  · rintro ⟨⟨hv, hn⟩, _⟩
    rw [mem_closure_iff_frequently, ← r.iso.map_nhds hp.1, frequently_map] at hv
    exact le_antisymm (le_of_not_gt (mt (c.visible hh).mpr hn))
      (ge_of_tendsto_of_frequently (continuous cut hp)
        ((hv.and_eventually ((open_late T).eventually_mem hp)).mono fun _ hq =>
          (((cut _ hq.2).visible hh).mp hq.1).le))
  · rintro rfl
    exact ⟨⟨c.closed, mt (c.visible hh).mp (lt_irrefl _)⟩, r.iso.mapsTo hp.1⟩

end Shift

/-- Uniform shift comparison in a neighborhood of contact. -/
@[expose] public def Shiftable (l : Line) : Prop :=
  ∃ H > 0, ∃ T, ∃ k > 0, ∃ K ≥ k,
    ∀ p ∈ late T, ∃ touch, l.Shift p H k K touch

variable {l : Line}

/-- In a fixed small range, the supremum visible parameter is positive,
strictly inside the range, and has log equal to minus the price plus
bounded error. -/
lemma from_band (b : l.Base) (band : l.Band) :
    ∃ H₀ > 0, ∃ C, ∀ H ∈ Ioc 0 H₀, ∃ T, ∀ p ∈ late T,
      let τ := sSup (Shift.seen l p H)
      τ ∈ Ioo 0 H ∧ IsLUB (Shift.seen l p H) τ ∧
        |log τ + l.B ⌊p 0 / l.c.T⌋₊| ≤ C := by
  obtain ⟨C, T, band⟩ := band
  obtain ⟨D, band⟩ := eventually_atTop.mp band
  refine ⟨exp (-D), exp_pos _, C, ?_⟩
  intro H hH
  let m (t : ℝ) := l.B ⌊t / l.c.T⌋₊
  have tend : Tendsto m atTop atTop :=
    b.steps.tendsto.comp <| tendsto_nat_floor_atTop.comp <|
      tendsto_id.atTop_div_const b.period
  have tend' : ∀ᶠ t in atTop,
      exp (-(m t + C)) < H ∧ exp (-(m t - C)) < H ∧ T < t := by
    have ev := tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hH.1)
    exact ((tendsto_atTop_add_const_right _ C tend).eventually ev).and
      (((tendsto_atTop_add_const_right _ (-C) tend).eventually ev).and (eventually_gt_atTop T))
  obtain ⟨T', hT⟩ := eventually_atTop.mp tend'
  refine ⟨T', ?_⟩
  intro p hp τ
  obtain ⟨lo, hi, tp⟩ := hT _ hp.2.le
  have hp : p ∈ late T := ⟨hp.1, tp⟩
  have mem : exp (-(m (p 0) + C)) ∈ Shift.seen l p H :=
    ⟨⟨(exp_pos _).le, lo.le⟩,
     (band _ (neg_le_neg_iff.mp (exp_le_exp.mp (lo.le.trans hH.2))) p hp).1 le_rfl⟩
  have bd : exp (-(m (p 0) - C)) ∈ upperBounds (Shift.seen l p H) := by
    rintro h ⟨hh, hv⟩
    by_contra! hn
    obtain ⟨d, rfl⟩ : ∃ d, exp (-d) = h :=
      ⟨-log h, by rw [neg_neg, exp_log ((exp_pos _).trans hn)]⟩
    exact (band _ (neg_le_neg_iff.mp (exp_le_exp.mp (hh.2.trans hH.2))) p hp).2
      (neg_le_neg_iff.mp (exp_le_exp.mp hn.le)) hv
  have sup : IsLUB (Shift.seen l p H) τ := isLUB_csSup ⟨_, mem⟩ ⟨_, bd⟩
  have pos := (exp_pos _).trans_le (sup.1 mem)
  refine ⟨⟨pos, (sup.2 bd).trans_lt hi⟩, sup, ?_⟩
  change |log τ + m (p 0)| ≤ C
  exact abs_le.mpr ⟨by linear_combination (le_log_iff_exp_le pos).mpr (sup.1 mem),
    by linear_combination (log_le_iff_le_exp pos).mpr (sup.2 bd)⟩

public theorem exists_exact [Lor.PathTheory] [Lor.PushAPI]
    (b : l.Base) (band : l.Band) (shift : l.Shiftable)
    {L : ℝ} (pos : 0 < L) (ready : ∀ h ∈ Icc 0 L, l.Ready h) :
    ∃ H ≤ L, ∃ T τ, l.Exact H T τ := by
  obtain ⟨H₁, p₁, T₁, k, kp, K, le, shift⟩ := shift
  obtain ⟨H₂, p₂, C, band⟩ := from_band b band
  have Kp := kp.trans_le le
  obtain ⟨H, hH, le'⟩ := exists_between (lt_min (lt_min p₁ p₂) (lt_min pos (div_pos kp Kp)))
  obtain ⟨le₁, le₂⟩ := lt_min_iff.mp (lt_min_iff.mp le').1
  obtain ⟨leL, small⟩ := lt_min_iff.mp (lt_min_iff.mp le').2
  obtain ⟨T₂, band⟩ := band H ⟨hH, le₂.le⟩
  let τ (p) := sSup (Shift.seen l p H)
  have ready' : ∀ h ∈ Icc 0 H, l.Ready h := fun h hh => ready h ⟨hh.1, hh.2.trans leL.le⟩
  have cut : ∀ p ∈ late (max T₁ T₂), Shift.Cut l H k K p (τ p) := by
    intro p hp
    obtain ⟨a, d⟩ := max_lt_iff.mp hp.2
    obtain ⟨_, s⟩ := shift p ⟨hp.1, a⟩
    obtain ⟨lo, sup, _⟩ := band p ⟨hp.1, d⟩
    exact ⟨kp, le, (lt_div_iff₀' Kp).mp small, ready' _, lo, sup, _, s.mono le₁.le⟩
  exact ⟨H, leL.le, max T₁ T₂, τ, {
    positive := hH
    ready := ready'
    bounds := fun p hp => (cut p hp).bounds
    scale := ⟨C, fun p hp => (band p ⟨hp.1, (max_lt_iff.mp hp.2).2⟩).2.2⟩
    visible := fun hp => (cut _ hp).visible
    first := ⟨_, fun p hp _ => (cut p hp).first⟩
    continuous := fun _ hp => (Shift.continuous cut hp).continuousWithinAt
    decreases := fun hp hq => (cut _ hp).decreases (cut _ hq)
    horizon := fun hp => Shift.horizon cut hp }⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Line
