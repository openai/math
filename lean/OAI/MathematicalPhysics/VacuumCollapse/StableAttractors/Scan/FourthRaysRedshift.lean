module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysItinerary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap

/-!
# Sharp redshifts and blueshifts for the coarse scanner
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

open StableAttractors.Extensions
open scoped Dominance EvRW Price VDom

open Ep Cyl Set
open Real (exp log)

/-- `t` has standard part `a` on the scale `log K`. -/
abbrev Weight (t : ℋ ℝ) (a : ℝ) := K.Mag a (exp t)

local notation "I" => (Region.interior.scene)
local notation "slow" => (-(κ + 0.03 * κ ^ 2))
local notation "L" => (log K.val)

namespace Weight

variable {s t u : ℋ ℝ} {a b : ℝ}

lemma zero (h : ordinary.Dom t 1) : Weight t 0 := K.mag_exp_zero h

lemma const (c : ℝ) : Weight c 0 :=
  zero (by vdom [])

lemma close (h : Weight s a) (e : ordinary.Dom (t - s) 1) : Weight t a := by
  simpa using (zero e).exp_add h

lemma between (hs : Weight s a) (hu : Weight u b) (e : Ev (t ∈ Icc s u)) :
    ∃ c ∈ Icc a b, Weight t c := by
  have s := Scale.exists_mag_exp.mp ⟨_, hs⟩
  have u := Scale.exists_mag_exp.mp ⟨_, hu⟩
  obtain ⟨c, w⟩ := Scale.exists_mag_exp.mpr (show ordinary.Dom t L from by vdom [s, u, e])
  exact ⟨c, ⟨hs.le_exp w (e.mono fun h => h.1), w.le_exp hu (e.mono fun h => h.2)⟩, w⟩

lemma squeeze (hs : Weight s a) (hu : Weight u a) (e : Ev (t ∈ Icc s u)) : Weight t a := by
  obtain ⟨c, ⟨l, r⟩, w⟩ := hs.between hu e
  rwa [l.antisymm r]

lemma logK : Weight L 1 := by
  refine Scale.mag_exp_iff.mpr fun ε h => ?_
  vdom [h, K.large_log 1]

end Weight

lemma cv_close {E : Type} [NormedAddCommGroup E] {x y : ℋ E} {a : E}
    (hx : Cv x a) (cl : ¬ K.Lo 0 (y - x)) : Cv y a := by
  obtain ⟨_, b, d⟩ := Scale.not_lo_iff.mp cl
  exact hx.perturb_bd d b

namespace Stage

variable [Epoch]

abbrev scene [Cur] (s : Side) (b : Set Bend) : Scene := ⟨station.wide s, tube 1, b⟩

variable [Stage] {s : Side} {b : ℋ (Set Bend)} {x y : ℋ Node}

omit [Epoch] [Stage] in
lemma raw {m : CoreModel} {k : ℕ} (hk : 2 ≤ (k : ℕ∞))
    (g : Good k m.G) (pos : 0 < m.L) (p : ∀ s, Periodic (m.G s) m.L)
    {t u : ℝ} {z : Ray.Phase 3}
    (h : Ray.Segment (m.wide s) t u z (tube 1)) :
    Ray.Segment (m.G s) t u z (tube 1) ∧ Ray.flow (m.wide s) 0 t u z = Ray.flow (m.G s) 0 t u z := by
  obtain ⟨a, b, _⟩ := h.congr (tube_uniqueDiffOn zero_lt_one)
    ((g.of_le hk).side s).good (CoreModel.wide_eq g pos p s)
  exact ⟨a, b⟩

/-! ## Frozen chunks

Shadow any positive ordinary duration chunk by a station-wide segment.
This may leave the cylinder a little! Center on a period, pass to the
limit and obtain a surviving segment of the flat station.
-/

def Frozen (s : Side) (x y : ℋ Node) : Prop :=
  ∃ t u z, Ray.Segment (flatStation.G s) t u z (tube 1) ∧
    Cv (y.t - x.t) (u - t) ∧ Cv (y.lf - x.lf) (log (Ray.factor (flatStation.G s) t u z))

lemma freeze_unit (h : PFree (scene s b) x y) (unit : Ev (x.freq = 1))
    {T : ℝ} (dur : Ev (y.t - x.t ∈ Icc 1 T)) : Frozen s x y := by
  obtain ⟨i, t, ct⟩ := exists_cv_mod x.t Δ_pos
  have bd : ordinary.Dom (y.t - i * Δ) 1 := by vdom [ct.dom, dur]
  obtain ⟨u, cu⟩ := bd.exists_cv
  have reg : Regular (scene s b) := StationBounds.wide_regular s
  have space (v : ℋ ℝ) (hv : Ev (v ∈ uIcc x.t y.t)) :
      ∃ p ∈ ball 1, Cv (Ray.flow (station.wide s) 0 x.t v x.z).1 p := by
    simp only [mem_uIcc] at hv
    have r : Ev (v ∈ Icc x.t y.t) := by vdom [hv, dur]
    obtain ⟨q, m, e⟩ := h.stays reg (by vdom [dur]) r (Weight.zero (by vdom [r, dur]))
    obtain ⟨p, mp, cp⟩ := exists_cv_mem (x := X.tail q) (ball_compact 1) m
    have c := cv_close cp (close_tail e)
    exact ⟨p, mp, c⟩
  obtain ⟨p, _, cp⟩ := space x.t (Ev.all left_mem_uIcc)
  simp only [Ray.flow_self] at cp
  obtain ⟨q, m, cq⟩ := exists_cv_mem (isCompact_shell 3) (x := x.z.2) unit
  have cz : Cv x.z (p, q) := cp.prodMk_nhds cq
  obtain ⟨seg, cv⟩ := (station_echo (σ := s) i).freeze_ray ct cu cz unit space
  refine ⟨_, _, _, seg, ?_, ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using cu.sub ct
  rw [Ray.factor, show Ray.freq (p, q) = 1 from m, div_one]
  have j := h.shadow reg (Weight.zero (by vdom [dur]))
  refine cv_close (x := (flow (scene s b).g y.t x).lf) ?_ ?_
  · exact (freq_cv cv.val).log seg.flows.freq_pos.ne'
  · have e : Ev (x.lf = 0) := by
      evt [unit] with u
      rw [Node.lf, u, Real.log_one]
    vdom [e, j.lf]

lemma freeze (h : PFree (scene s b) x y) {T : ℝ} (dur : Ev (y.t - x.t ∈ Icc 1 T)) :
    Frozen s x y := by
  obtain ⟨_, p, u⟩ := unit_scale h.left
  obtain ⟨t, a, z, seg, ct, cf⟩ := freeze_unit (h.dil (StationBounds.wide_regular s) p) u dur
  refine ⟨_, _, _, seg, ct, cf.congr_ev ?_⟩
  evt [h.left, h.right, p] with ox oy p
  rw [Node.lf_dil ox p, Node.lf_dil oy p, add_sub_add_left_eq_sub]

variable {lo hi : ℝ}

def Rate (lo hi : ℝ) (x y : Node) :=
  lo * (y.t - x.t) < y.lf - x.lf ∧ y.lf - x.lf < hi * (y.t - x.t)

omit [Epoch] [Stage] in
lemma iterate {S : Scene} {C T e : ℝ} (g : Ray.Regular S.g C) (tp : 1 ≤ T)
    (step : ∀ x y : Node, Free S e x y → y.t - x.t ∈ Icc T (2 * T) → Rate lo hi x y)
    (x y : Node) (h : Free S e x y) (long : T ≤ y.t - x.t) :
    Rate lo hi x y := by
  obtain ⟨n, lt⟩ := exists_nat_gt (y.t - x.t)
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero] at lt
    exfalso; price only [lt, long, tp]
  | succ n ih =>
    by_cases short : y.t - x.t ≤ 2 * T
    · exact step _ _ h ⟨long, short⟩
    rw [Nat.cast_succ] at lt
    obtain ⟨z, t, a, b⟩ := h.cut g (t := x.t + T)
      (mem_uIcc_of_le (by price only [tp]) (by price only [long]))
    have i := step _ _ a (by price only [t, tp])
    have j := ih z b (by price only [t, short]) (by price only [lt, t, tp])
    unfold Rate at i j ⊢
    constructor <;> linarith only [i, j]

lemma rate (h : PFree (scene s b) x y) (freq : Freq (flatStation.G s) (tube 1) lo hi)
    (long : ¬ ordinary.Dom (y.t - x.t) 1) : Ev (Rate lo hi x y) := by
  obtain ⟨l, pl, r, pr, B, q⟩ := freq
  obtain ⟨T, tp, tl, tr⟩ : ∃ T : ℝ, 1 ≤ T ∧ B / (l - lo) < T ∧ B / (hi - r) < T :=
    ⟨1 + max 1 (max (B / (l - lo)) (B / (hi - r))), by price only⟩
  have dur : Ev (T ≤ y.t - x.t) := by vdom [long, h.forward]
  obtain ⟨e, small, f⟩ := h
  have step : Ev (∀ x y : Node, Free (scene s b) e x y →
      y.t - x.t ∈ Icc T (2 * T) → Rate lo hi x y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro x y p d
    obtain ⟨a, u, z, seg, ct, cf⟩ := freeze ⟨e, small, p⟩
      (d.mono fun ⟨l, r⟩ => ⟨tp.trans l, r⟩)
    have D := (ct.mem_closed isClosed_Icc d).1
    have v := q _ _ _ (by price only [tp, D]) seg
    exact Ev.and ((ct.const_mul lo).eventually_lt cf (by price only [pl, v, tl, D]))
      (cf.eventually_lt (ct.const_mul hi) (by price only [pr, v, tr, D]))
  obtain ⟨_, reg⟩ := StationBounds.wide_regular s
  evt [reg, step, f, dur] with r q f d
  exact iterate r tp q _ _ f d

lemma slope (h : PFree (scene s b) x y) (freq : Freq (flatStation.G s) (tube 1) lo hi)
    {T : ℝ} (dt : Weight (y.t - x.t) T) :
    ∃ m, K.Mag m (y.freq / x.freq) ∧ lo * T ≤ m ∧ m ≤ hi * T := by
  simp_rw [mag_freq_iff h.left h.right]
  by_cases short : ordinary.Dom (y.t - x.t) 1
  · have e := dt.unique (Weight.zero short)
    subst T
    refine ⟨0, Weight.zero ?_, by simp⟩
    exact h.finite_freq (StationBounds.wide_regular s) short
  obtain ⟨m, ⟨l, r⟩, w⟩ := Weight.between (dt.exp_mul lo) (dt.exp_mul hi)
    ((rate h freq short).mono fun v => ⟨v.1.le, v.2.le⟩)
  exact ⟨m, w, l, r⟩

lemma flat_k : flatStation.mark.v.κ = κ := rateκ

lemma flat_freq (hh : -κ < hi) :
    Freq (flatStation.G .inner) (tube 1) slow hi := by
  have f := flat.geo.freq hM (hi := hi) (by rwa [flat_k])
  rw [flat_k] at f
  exact f.mono (by linarith only [sq_nonneg κ]) le_rfl

lemma redshift (h : PFree (scene .inner b) x y)
    {T : ℝ} (dt : Weight (y.t - x.t) T) :
    ∃ m, K.Mag m (y.freq / x.freq) ∧ slow * T ≤ m ∧ m ≤ -κ * T := by
  obtain ⟨m, w, l, r⟩ := slope h (flat_freq (hi := 0) (neg_neg_of_pos κ_pos)) dt
  refine ⟨m, w, l, ?_⟩
  rcases (h.duration dt).eq_or_lt with e | p
  · price only [e, r]
  by_contra n
  obtain ⟨u, lu, ur⟩ := exists_between (show -κ < m / T from by price only [n, p])
  obtain ⟨m', w', _, r'⟩ := slope h (flat_freq lu) dt
  price only [ur, p, r', w.unique w']

lemma free (h : PFree Region.interior.scene x y)
    {T : ℝ} (dt : Weight (y.t - x.t) T) :
    ∃ m, K.Mag m (y.freq / x.freq) ∧ slow * T ≤ m ∧ m ≤ -κ * T :=
  redshift (h.mono_zone (Ev.all fun hx => hx.1)) dt

lemma exterior :
    ∃ l > 0.001 * κ, ∃ u < 0.02 * κ, ∀ {x y : ℋ Node} {T : ℝ},
      PReach Region.exterior.scene x y → Weight (y.t - x.t) T →
      ∃ m, K.Mag m (y.freq / x.freq) ∧ l * T ≤ m ∧ m ≤ u * T := by
  have f := flat.geo.extFreq
  rw [flat_k] at f
  obtain ⟨l, lp, r, rp, b⟩ := f
  obtain ⟨l', p, q⟩ := exists_between lp
  obtain ⟨r', s, t⟩ := exists_between rp
  exact ⟨l', p, r', t, fun h => slope (h.free (Ev.all rfl)) ⟨l, q, r, s, b⟩⟩

/-! ## Departure from the print

A ray of the interior station metric cannot get from the horizon
to a knot. Shadowing is enough here: only sub-logarithmic journeys
are to be excluded.
-/

local notation "GAP" => (gap (station.H Side.inner))

lemma print_gap (t : ℋ ℝ) : Ev (GAP (station.mark.x t) = 0) :=
  good.mono fun g => g.geo.mark_gap _

lemma separate {k : ℋ Kit.Knot} {x : ℋ (X 4)}
    (outside : Ev (0 ≤ GAP x)) (ok : Ev k.Ok) : K.Lo 0 (x - k.pt) := by
  by_contra n
  obtain ⟨i, t, ct⟩ := exists_cv_mod (k.pt 0) Δ_pos
  obtain ⟨p, _, cp⟩ := exists_cv_mem (x := X.tail k.pt) (ball_compact 0.3)
    ((knot_clear (x := k.pt) ok (by vdom [])).mono fun h => h.2)
  have cx := cv_close cp (close_tail n)
  have lo : 0.24 ≤ len p :=
    ge_of_tendsto ((continuous_len.tendsto _).comp cx)
      ((good.and outside).mono fun ⟨g, h⟩ =>
        ((g.geo.horizon _).range _ trivial).1.le.trans (sub_nonneg.mp h))
  let v := gap (flatStation.H .inner) (X.cons t p)
  have lim {y : ℋ (X 4)} (a : Cv (y 0 - i * Δ) t) (b : Cv (X.tail y) p) : Cv (GAP y) v := by
    simpa only [X.cons_tail] using (station_echo (σ := .inner) i).gap_cv a b
      (len_pos.mp (by price only [lo])) |>.val
  have w : Ev (GAP k.pt ≤ -mapBound⁻¹) := (atlas.and ok).mono fun ⟨a, ok⟩ => (a.knot ok).inside
  have low := ge_of_tendsto (lim (cv_close ct (by vdom [n])) cx) outside
  exact not_lt_of_ge (low.trans (le_of_tendsto (lim ct cp) w)) (neg_neg_of_pos (inv_pos.mpr map_pos))

lemma no_exit {k : ℋ Kit.Knot} (out : Ev (0 ≤ GAP x.pt)) (h : PFree I x y)
    (hy : Meets y k) : ¬ Weight (y.t - x.t) 0 := by
  intro dt
  have reg : Regular I := regular _
  have d : K.Lo 0 (y.t - x.t) := by
    by_contra n
    exact close_trans (h.stationary reg n).pt hy.pt (separate out hy.ok)
  have le : Ev (x.t ≤ y.t) := by vdom [d, h.forward]
  have stays : Ev (∀ t ∈ uIcc x.t y.t, (flow (I).g t x).pt ∈ tube 1) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro t ht
    have m : Ev (t ∈ Icc x.t y.t) :=
      (ht.and le).mono fun ⟨m, l⟩ => (uIcc_of_le l) ▸ m
    have w : Weight (t - x.t) 0 := (Weight.const 0).squeeze dt (by vdom [m])
    exact (AtlasDay.shadow_zone h d m w).mono fun h =>
      tube_mem.mpr ((tube_mem.mp h).trans (by norm_num))
  apply close_trans (h.shadow reg dt).pt hy.pt
  refine separate ?_ hy.ok
  obtain ⟨_, r⟩ := reg
  evt [le, stays, r, h.left, StationBounds.good, good, out] with le stays r ox b g o
  have seg : Ray.Segment (station.wide .inner) x.t y.t x.z (tube 1) :=
    ⟨flows r ox y.t, stays⟩
  obtain ⟨seg, e⟩ := raw far2 b g.pos g.geo.periodic seg
  have weak := (b.of_le (le_trans (by decide : (1 : ℕ∞) ≤ 2) far2)).side .inner
  have hor := (g.geo.horizon .inner).of_le
    (show 1 ≤ (cfg.M : ℕ∞) from by exact_mod_cast (show 1 ≤ cfg.M from le_trans (by decide) hM))
  have a := hor.barrier_le weak (le_segment weak.regular le seg) (by
    change -1 * GAP x.pt ≤ 0
    price only [o])
  rw [← e] at a
  change -1 * GAP (flow (I).g y.t x).pt ≤ 0 at a
  price only [a]

lemma print_knot {k : ℋ Kit.Knot} {t : ℋ ℝ} (h : PFree I x y)
    (hx : ¬ K.Lo 0 (x.pt - station.mark.x t)) (hy : Meets y k) :
    ¬ Weight (y.t - x.t) 0 := by
  intro dt
  have j := pjump_pt h.left hx
  exact no_exit (by simp only [Node.pt_mk]; exact (print_gap t).mono fun h => h.ge)
    (j.symm.free.trans h) hy (dt.close (by vdom [j.time]))

end Stage

lemma point_deriv {g : X 4 → Mat 4} {x : Node} {t : ℝ}
    (h : Ray.Flows g 0 x.t t x.z) :
    HasDerivAt (fun u => (flow g u x).pt)
      (Ray.event 1 (Ray.rhs g 0 t (flow g t x).z)) t :=
  (hasDerivAt_id _).xcons h.hasDerivAt.fst_val

namespace Stage
variable [Epoch] [Stage]

lemma lip_inner (x y : ℋ (X 4)) : ordinary.Dom (stationI x - stationI y) ‖x - y‖ :=
  lip .interior x y

/-! ## Annulus speed

Use the radial clock on a shadow. Transfer the speed estimate
out to the power neighbourhood (the shadow can miss the tube).
-/

local notation "R" => (Ep.radial)

lemma radial_diff (x y : ℋ (X 4)) :
    K.g.Dom (fderiv ℝ R x - fderiv ℝ R y) ‖x - y‖ := by
  obtain ⟨_, r⟩ := rim.point
  refine Gauge.Dom.self_norm.one_segment fun z _ => ?_
  have s : K.g.Sym ⊤ R z (fun _ => 1) 1 :=
    .of_one_cost (.of_ev (r.mono fun r => r.reg _ trivial))
      (fun w _ _ => Scale.Bd.zero_iff.mp (rim.derivatives w z))
  exact (s.drift.fderiv_one le_top).drift

local notation "A" => (Region.annulus.scene)

lemma speed {C : ℝ} (r : Ev (RimAt C)) {x y v : ℋ (X 4)}
    (m : Ev (y ∈ (A).zone)) (cl : ¬ K.Lo 0 (x - y))
    (fut : Ev (v 0 = 1 ∧ Future (stationI x) dtCov v))
    (bd : K.g.Dom v 1) :
    Ev (R x ∈ Icc (rimDelta / 3) 1 ∧ R x / (2 * C) ≤ fderiv ℝ R x v) := by
  have cp : 1 ≤ C := r.exists.elim fun _ h => h.one_le
  have pos := zero_lt_one.trans_le cp
  have cmp : Ev (dist (stationI x) (stationI y) ≤ rimDelta / C) := by
    simp_rw [dist_eq_norm]
    dominance only [lip_inner x y, rim.deltaMag, rim.deltaPos, pos, cl]
  have small : Ev (|fderiv ℝ R x v - fderiv ℝ R y v| ≤ rimDelta / (10 * C)) := by
    have h := (radial_diff x y).clm_apply bd
    simp only [sub_apply] at h
    dominance +defeq only [pos, h, cl, rim.deltaMag, rim.deltaPos]
  have tiny : Ev (C * dist x y ≤ rimDelta / 10) := by
    simp_rw [dist_eq_norm]
    dominance only [pos, cl, rim.deltaMag, rim.deltaPos]
  evt [r, m, fut, wide_eq, (adm x).temporal, cmp, small, tiny,
    show Ev (rimDelta < 1) from rim.deltaCv.eventually (gt_mem_nhds zero_lt_one)]
    with r m f w t c s d p
  obtain ⟨my, l⟩ : y ∈ tube 1 ∧ 0.5 * rimDelta ≤ R y := m
  change dist (stationI x) (station.wide .inner y) ≤ _ at c
  rw [w _ my] at c
  have h := r.speed y my (by price only [l, r.delta]) _ c t _ f.1 f.2
  have u : R y ≤ 0.75 := by
    rw [tube_mem] at my
    by_cases m : rad y ≤ 0.5
    · price only [r.inner y m]
    · price only [my, r.overlap y (by price only [m, my])]
  have a := (r.lip x y).trans d
  rw [Real.dist_eq] at a
  constructor
  · price only [l, u, a, p, r.delta]
  · price only [l, a, h, s, cp, r.delta]

variable {x y : ℋ Node}

def vel [Cur] (x : Node) := Ray.event 1 (Ray.rhs stationI 0 x.t x.z)

lemma vel_bd (g : Ev (Ray.Good stationI 0 x.t x.z)) :
    ordinary.Dom (vel x) 1 := by
  have h : Ev (‖vel x‖ = max 1 ‖Ray.speed (stationI x.pt) 0 x.p‖) := by
    evt [g, (adm x.pt).temporal] with g t
    rw [vel, g.base]
    change ‖Ray.clock (stationI x.pt) 0 x.p • Ray.vel (stationI x.pt) 0 x.p‖ = _
    rw [clock_vel t (Ray.good_null.mp g).2, X.norm_cons, norm_one]
  vdom [h, (adm x.pt).speed x.p]

def Rising (C d : ℝ) (ρ : ℝ → ℝ) (t : ℝ) :=
  ρ t ∈ Icc d 1 ∧ ∃ u, HasDerivAt (fun v => log (ρ v)) u t ∧ 1 / (2 * C) ≤ u

lemma progress (h : PFree A x y) (d : K.Lo 0 (y.t - x.t)) {t : ℋ ℝ}
    (ht : Ev (t ∈ Icc x.t y.t)) (dt : Weight (t - x.t) 0)
    {C : ℝ} (r : Ev (RimAt C)) :
    let ρ : ℋ (ℝ → ℝ) := fun t => R (flow stationI t x).pt
    Ev (Rising C (rimDelta / 3) ρ t) := by
  intro ρ
  let z : ℋ Node := flow stationI t x
  obtain ⟨p, m, c⟩ := h.stays (regular _) d ht dt
  obtain ⟨_, reg⟩ := StationBounds.wide_regular .inner
  have f : Ev (Ray.Flows stationI 0 x.t t x.z) :=
    (reg.and h.left).mono fun ⟨r, o⟩ => flows r o _
  have vb := vel_bd (x := z) (f.mono fun h => h.good)
  have v := speed (x := z.pt) (v := vel z) r m c
    (f.mono fun h => ⟨rfl, h.good.future_base le_rfl⟩) (by vdom [vb])
  evt [f, v, r] with f v r
  have pos : 0 < R z.pt := (div_pos r.delta (by norm_num)).trans_le v.1.1
  have dv : HasDerivAt ρ (fderiv ℝ R z.pt (vel z)) t :=
    ((r.reg _ trivial).diff le_top).hasFDerivAt.comp_hasDerivAt _ (point_deriv f)
  refine ⟨v.1, _, dv.log pos.ne', ?_⟩
  change _ ≤ _ / R z.pt
  price only [pos, v.2]

omit [Epoch] [Stage] in
lemma progress_limit {ρ : ℝ → ℝ} {a b C d : ℝ}
    (ab : a < b) (cp : 0 < C) (p : 0 < d)
    (h : ∀ t ∈ Icc a b, Rising C d ρ t) :
    b - a ≤ (-2 * C) * log d := by
  have diff : DifferentiableOn ℝ (fun t => log (ρ t)) (Icc a b) := fun t ht => by
    obtain ⟨u, r, _⟩ := (h t ht).2
    exact r.differentiableAt.differentiableWithinAt
  obtain ⟨t, m, e⟩ := exists_deriv_eq_slope _ ab diff.continuousOn (diff.mono Ioo_subset_Icc_self)
  obtain ⟨u, r, l⟩ := (h t (Ioo_subset_Icc_self m)).2
  rw [r.deriv] at e
  have l' : 1 / (2 * C) ≤ (log (ρ b) - log (ρ a)) / (b - a) := l.trans e.le
  have v := (h _ (right_mem_Icc.mpr ab.le)).1
  price only [l', cp, ab, Real.log_nonpos (p.le.trans v.1) v.2,
    Real.log_le_log p (h _ (left_mem_Icc.mpr ab.le)).1.1]

lemma annulus (reach : PReach A x y) :
    Weight (y.t - x.t) 0 ∧ K.Mag 0 (y.freq / x.freq) := by
  have h := reach.free (Ev.all rfl)
  suffices dt : Weight (y.t - x.t) 0 by
    obtain ⟨m, w, l, r⟩ := redshift (h.mono_zone (Ev.all fun m => m.1)) dt
    have e : m = 0 := by price only [l, r]
    exact ⟨dt, e ▸ w⟩
  obtain ⟨C, r⟩ := rim.point
  let T : ℋ ℝ := (-2 * C) * log (rimDelta / 3)
  have wt : Weight (|T| + 1) 0 := by
    have w : Weight (log (rimDelta / 3)) 0 := by
      unfold Weight
      evrw [rim.deltaPos.mono fun p => Real.exp_log (div_pos p (by norm_num : (0 : ℝ) < 3))]
      dominance only [rim.deltaMag]
    simpa only [mul_zero, abs_zero, add_zero] using
      (w.exp_mul (-2 * C)).exp_abs.exp_add (Weight.const 1)
  by_cases long : Ev (x.t + (|T| + 1) ≤ y.t)
  swap
  · exact (Weight.const (-1)).squeeze wt (by vdom [long, h.forward])
  have d : K.Lo 0 (y.t - x.t) := by vdom [long]
  let ρ : ℋ (ℝ → ℝ) := fun t => R (flow stationI t x).pt
  have steps : Ev (∀ t ∈ Icc x.t (x.t + (|T| + 1)), Rising C (rimDelta / 3) ρ t) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro t m
    exact progress h d (by vdom [m, long]) ((Weight.const 0).squeeze wt (by vdom [m])) r
  obtain ⟨_, s, g⟩ := (steps.and r).exists
  have n := progress_limit (by price only)
    (zero_lt_one.trans_le g.one_le) (div_pos g.delta (by norm_num)) s
  change _ ≤ T at n
  exfalso; price only [n]

end Stage

/-! ## Putting itineraries and frequency estimates together -/

namespace AtlasDay
open Kit

variable [Epoch] [AtlasDay] {x y : ℋ Node} {T : ℝ} {t : ℋ ℝ} {b b' : ℋ Bend}

local notation "B" => (2.06 * Ep.b)

omit [AtlasDay] in
lemma wire_weight {d : ℋ ℝ} (hd : Ev (d ∈ Icc 0 (B * L))) :
    ∃ T ∈ Icc 0 B, Weight d T :=
  (Weight.const 0).between (by simpa using Weight.logK.exp_mul B) hd

lemma remaining (hb : Ev (b ∈ bends)) :
    ∃ T ∈ Icc 0 B, Weight b.remaining T := by
  obtain ⟨l, o, e⟩ := lensOf hb
  apply wire_weight
  evrw [← e]
  exact (remains o).mono fun h => ⟨h.1.le, h.2⟩

lemma prefix_free (h : PReach I x y) :
    ∃ z : ℋ Node, PFree I x z ∧
      (∃ D ∈ Icc 0 B, Weight (y.t - z.t) D) ∧
      ordinary.Dom (y.lf - z.lf) 1 ∧
      (@z = @y ∨ ∃ k : ℋ Knot, Meets z k) := by
  rcases split h with r | ⟨u, v, l, k, r, _, q, mu, mv, f, c⟩
  · refine ⟨y, r, ⟨0, ⟨le_rfl, ?_⟩, Weight.zero (by vdom [])⟩, by vdom [], .inl rfl⟩
    have : Ladder := Stage.ladder'
    price
  refine ⟨u, r, ?_, by vdom [c, flight_cost q mv], .inr ⟨_, mu⟩⟩
  have hd : Ev (k.t - l.t ∈ Icc 0 (B * L)) := by
    evt [f, remains mu.ok, remains mv.ok] with f a b
    price only [f.time, f.end_time, a, b]
  obtain ⟨D, m, w⟩ := wire_weight hd
  have tu : ¬ K.Lo 0 (u.t - l.t) := mu.time
  have tv : ¬ K.Lo 0 (v.t - k.t) := mv.time
  exact ⟨D, m, w.close (by vdom [tu, tv, exit q mv])⟩

/-- The free prefix, before the lens itinerary, accounts for all redshift. -/
lemma paid_head (h : PReach I x y) (dt : Weight (y.t - x.t) T) :
    ∃ (z : ℋ Node) (S : ℝ), PFree I x z ∧ Weight (z.t - x.t) S ∧
      S ∈ Icc (max 0 (T - B)) T ∧
      (@z = @y ∨ ∃ k : ℋ Knot, Meets z k) ∧
      ∃ m, K.Mag m (y.freq / x.freq) ∧ slow * S ≤ m ∧ m ≤ -κ * S := by
  obtain ⟨z, r, ⟨D, d, w⟩, lf, f⟩ := prefix_free h
  have g : Weight (z.t - x.t) (T - D) := Weight.close (dt.exp_sub w) (by vdom [])
  obtain ⟨m, p, l, u⟩ := Stage.free r g
  refine ⟨z, _, r, g, by price only [d, r.duration g], f, m, ?_, l, u⟩
  rw [mag_freq_iff h.left h.right]
  rw [mag_freq_iff r.left r.right] at p
  exact Weight.close p (by vdom [lf])

lemma interior (h : PReach I x y) (dt : Weight (y.t - x.t) T) :
    ∃ m, K.Mag m (y.freq / x.freq) ∧ slow * T ≤ m ∧ m ≤ -κ * max 0 (T - B) := by
  obtain ⟨_, _, _, _, d, _, m, p, l, u⟩ := paid_head h dt
  exact ⟨m, p, by price only [d, l, u, κ_pos]⟩

lemma departure (h : PReach I x y)
    (hx : ¬ K.Lo 0 (x.pt - station.mark.x t)) (p : 0 < T) (dt : Weight (y.t - x.t) T) :
    ¬ K.Lo 0 (y.freq / x.freq) := by
  obtain ⟨z, S, r, g, d, f, m, w, _, u⟩ := paid_head h dt
  have ps : 0 < S := by
    rcases f with rfl | ⟨_, k⟩
    · rwa [g.unique dt]
    · apply (r.duration g).lt_of_ne
      rintro rfl
      exact Stage.print_knot r hx k g
  have neg : m < 0 := by price only [ps, u, κ_pos]
  dominance only [neg, w]

lemma print_block {k : ℋ Knot} (h : PReach I x y)
    (hx : ¬ K.Lo 0 (x.pt - station.mark.x t)) (hy : Meets y k) :
    ¬ Weight (y.t - x.t) 0 := by
  intro dt
  obtain ⟨z, S, r, g, d, f, _⟩ := paid_head h dt
  obtain rfl : 0 = S := by price only [d]
  rcases f with rfl | ⟨_, m⟩
  · exact Stage.print_knot r hx hy g
  · exact Stage.print_knot r hx m g

omit [AtlasDay] in
lemma meets_bend (hb : Ev (b ∈ bends)) (hx : ¬ K.Lo 0 (x.pt - b.pt)) :
    ∃ l : ℋ Lens, Meets x (.bend l) ∧ Ev (l.bend = b) := by
  obtain ⟨l, o, e⟩ := lensOf hb
  evrw [← e] at hx
  exact ⟨l, ⟨o, hx⟩, e⟩

lemma exit_bend (h : PFree I x y) (hb : Ev (b ∈ bends))
    (hx : ¬ K.Lo 0 (x.pt - b.pt)) :
    ordinary.Dom (y.t - x.t) 1 := by
  obtain ⟨_, m, _⟩ := meets_bend hb hx
  exact exit h m

lemma between (h : PReach I x y)
    (hb : Ev (b ∈ bends)) (hb' : Ev (b' ∈ bends))
    (hx : ¬ K.Lo 0 (x.pt - b.pt)) (hy : ¬ K.Lo 0 (y.pt - b'.pt)) :
    K.Mag 0 (y.freq / x.freq) ∧ Ev (b.t ≤ b'.t ∧ b.t + b.remaining = b'.t + b'.remaining) := by
  obtain ⟨_, m, e⟩ := meets_bend hb hx
  obtain ⟨_, m', e'⟩ := meets_bend hb' hy
  refine ⟨travel_freq h m, ?_⟩
  evrw [← e, ← e']
  exact (follow h m m').mono fun f => ⟨f.time, f.end_time⟩

end AtlasDay

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
