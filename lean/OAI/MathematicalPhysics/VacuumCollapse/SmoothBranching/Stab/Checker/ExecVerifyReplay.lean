module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyChassis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamMotion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabRegRelay

/-!
# West-side stability via full-line response

See Vq and `Upgrade`. Ordinary parameters.

* `Chassis.broadcast`: priors on actual trials, to record and render
  them. In particular we need both joint regularity and strong
  spatial bounds for the remainder and its variation. Use response
  estimates with exponential weights, desk estimates for slices and
  fields on long slabs, and replay of the cusp variation. For the
  periodic base we have to additionally recover nearness to reference
  in strong norms, for the localized Fourier boxes.
* We then address score robustness and stability for I (west).
  `Lap.West`, `Lap.west_end`: test bounds in I for robustness;
  applying the full regularity upgrade towards stability. The
  `Lap.Flare` situation is for a would-be test with too high
  error: we can choose a step size comparable to error but dominating
  score and cost. With this horizontal step and vertical pulse step
  form the rectangular `Lap.cube`, tuned because we have effective
  chamber tests across all time and good priors. Thus we reach
  `Lap.Played` on secants, with high spatial bounds on the remainder
  variation. Also after shifts.
* `Extraction`, `extract`: on any such secant with known drive limit,
  take limits and identify via the upgrade results. The limits now have
  enough regularity to identify with full-line response (`Etched.response`).
* `vanish`: with tiny drive and limits also available on all
  shifts, this gives global smallness. `finish`: once horizontal
  slopes are known to vanish, apply this to get mixed slopes vanishing too.
* `Lap.stability`: reduction to `Lap.Fade`, the horizontal problem:
  prove slopes vanish when west limit and limiting controls have been
  extracted (`Trace`). That's where the expansion-side and calibration
  arguments will enter.

This is all in absolute asymptotics. Precision regimes come much later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.UPar

open Ultra Ground Set Filter Gauge
open scoped FastInstances Weyl.Fast
variable {θ : Turf}

namespace Replay

/-- The drive at full boost and slice boost at which we read out. -/
abbrev driveBoost (θ : Turf) := boost θ 15
abbrev hit (θ : Turf) := boost θ 14

abbrev edge (θ : Turf) (P : ℝ) := P + 2 * θ.S
abbrev window (θ : Turf) (P : ℝ) := Icc (-P) (edge θ P + P)

def fade (P a : ℝ) (n : ℤ) : ℝ := Real.exp (-(a * |n * P|))

/-- A drive paid on longer intervals pre-shift, with exponential decay. -/
def Rings (θ : Turf) (P R a : ℝ) (d : Drive) (C : ℝ) : Prop :=
  ∀ n, volume θ P (driveBoost θ) (window θ P) R θ.gain (Drive.shift P n d) (C * fade P a n)

variable {P R a r C : ℝ}

lemma fade_nn {n} : 0 ≤ fade P a n := (Real.exp_pos _).le

lemma fade_le_one (ha : 0 ≤ a) (n) : fade P a n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma fade_eq (n) : fade P a n = Green.weight (a * P) n ∨
    fade P a n = Green.weight (-a * P) n := by
  cases le_total 0 ((n:ℝ) * P)
  · right; unfold fade Green.weight; rw [abs_of_nonneg ‹_›]; congr 1; ring
  · left; unfold fade Green.weight; rw [abs_of_nonpos ‹_›]; congr 1; ring

lemma fade_le (hr : |r| ≤ a) (n) : fade P a n ≤ Green.weight (r * P) n := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right hr (abs_nonneg ((n:ℝ) * P))
  rw [← abs_mul] at h
  apply (neg_le_neg h).trans
  convert neg_abs_le (r * ((n : ℝ) * P)) using 1
  ring

lemma Rings.loud {d : Drive} (g : Rings θ P R a d C)
    (nn : 0 ≤ C) (hr : |r| ≤ a) :
    loudGauge θ P (driveBoost θ) R θ.gain r d C :=
  fun n => volume_valid.mono
    (volume_restrict (g n) (Icc_subset_Icc le_rfl (by
      unfold edge; linarith only [Nat.cast_nonneg (α := ℝ) θ.S])))
    (mul_le_mul_of_nonneg_left (fade_le hr n) nn)

lemma pulse_ring [RegAPI] (v : θ.Valid) (hp : 0 < P) (ha : 0 ≤ a)
    (hg : a ≤ θ.gain) (R H M : ℝ) (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ (l : Pulse) (u : Page), l.good θ H →
      Page.ink (θ.S ^ 4) R ((l.drive θ u).tape 0) M →
      Rings θ P R a (l.drive θ u) C := by
  obtain ⟨K, hK, drum⟩ := drum_of_iso (θ := θ) (j := driveBoost θ) (n := driveBoost θ)
    (by unfold driveBoost; upar at v.tower) (sub_le_self _ zero_le_one)
  let z := |H| + (edge θ P + P)
  let B := |H| * Real.exp (a * z)
  have hB : 0 ≤ B := by unfold B; positivity
  have nC := hM.trans (le_max_right (K * B) M)
  refine ⟨_, nC, fun l u hl h n => ?_⟩
  refine ⟨?_, (Cusp.tape_valid ..).mono (l.marked u n h) ?_, ?_⟩
  · rw [Drive.force_shift, l.drive_force]
    obtain ⟨per, b, supp⟩ := l.local_force hl
    apply drum_valid.mono _ (mul_le_mul_of_nonneg_right (le_max_left ..) fade_nn)
    rw [mul_assoc]; apply drum (fun _ _ => per _ trivial)
    by_cases near : |n * P| ≤ z
    · apply Iso_valid.mono (iso_advance
        (Iso_of_le b (by unfold driveBoost; upar at v.tower)) (mapsTo_univ ..))
      unfold B fade
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp_iff.mpr
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left near ha)))
    · refine Iso_congr (Iso_valid.zero_of_nonneg (mul_nonneg hB fade_nn))
        (fun t ht => (supp _ ?_).symm)
      apply lt_of_not_ge
      intro h
      apply near
      conv_lhs => rw [← add_sub_cancel_left t (n * P)]
      apply (abs_sub _ _).trans (add_le_add h (abs_le.mpr ⟨?_, ht.2⟩))
      unfold edge; linarith only [hp, Nat.cast_nonneg (α := ℝ) θ.S, ht.1]
  · exact mul_le_mul (le_max_right ..) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hg (abs_nonneg _))))
      (Real.exp_pos _).le nC
  · rw [Drive.rates_shift, l.drive_rates, norm_zero]
    exact mul_nonneg nC fade_nn

variable [Tracks] {τ : Take θ} {d : Drive}

/-- Response estimates, per long slab, extending far enough to recover full
joint cube gauges globally. -/
structure Echo (τ : Take θ) (a : ℝ) (d : Drive) (s : Song θ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  spool : τ.Spool s.tape
  drive : s.drive = d
  flow : τ.Flows s
  slabs (n : ℤ) :
    Body.volume θ (Icc 0 (edge θ τ.P)) (Body.shift τ.P n s.body) (B * fade τ.P a n) ∧
    ∀ t ∈ Icc 0 (edge θ τ.P),
      stGauge θ (hit θ) (τ.slice (t + n * τ.P) s) (B * fade τ.P a n)

lemma echo [StateAPI] {U V K : ℝ} (v : τ.Ready) (ha : 0 ≤ a) (hR : 0 < R)
    (pos : τ.Amp τ.response a R (driveBoost θ) U)
    (neg : τ.Amp τ.response (-a) R (driveBoost θ) V)
    (desk : τ.Desk true 0 (edge θ τ.P) (hit θ) R K)
    (nn : 0 ≤ C) (g : Rings θ τ.P R a d C) :
    Echo τ a d (τ.response d) (K * max C (max (U*C) (V*C))) := by
  have h := g.loud nn (abs_of_nonneg ha).le
  have f := pos.streams ⟨_, h⟩
  have p : τ.Spool (τ.response d).tape := by
    change τ.Spool (τ.response d).drive.tape
    rw [f.drive]
    exact (Take.Admit.of_ball hR h).spool
  refine ⟨mul_nonneg desk.nonneg (nn.trans (le_max_left ..)), p, f.drive, f.plays.1, fun n => ?_⟩
  rw [mul_assoc, ← Song.body_shift]
  simp only [← v.slice_shift f.plays.1 p]
  apply desk.bound (v.restrict (v.shift f.plays.1 n) (subset_univ _) .univ .zero)
  · rw [Song.drive_shift, f.drive]
    exact volume_valid.mono
      (volume_down (volume_restrict (g n)
        (Icc_subset_Icc (neg_nonpos.mpr v.pos.le) (le_add_of_nonneg_right v.pos.le)))
        (by unfold hit driveBoost; upar at v.valid.tower))
      (mul_le_mul_of_nonneg_right (le_max_left ..) fade_nn)
  · rw [v.slice_shift f.plays.1 p, zero_add, ← Take.slices_apply]
    apply st_down _ (show (hit θ : ℝ) ≤ driveBoost θ - 0.01 by
      unfold hit driveBoost; upar at v.valid.tower)
    rcases fade_eq (P := τ.P) (a := a) n with e | e
    · rw [e]
      exact st_valid.mono (Green.full_at (pos.slices.2 h) n)
        (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (Green.w_nn ..))
    · have i : |-a| ≤ a := by rw [abs_neg, abs_of_nonneg ha]
      rw [e]
      exact st_valid.mono (Green.full_at (neg.slices.2 (g.loud nn i)) n)
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (Green.w_nn ..))

variable {s : Song θ}

lemma Echo.body (e : Echo τ a d s C) (ha : 0 ≤ a) (hp : 0 < τ.P) :
    Body.volume θ univ s.body C :=
  Body.volume_univ_of_shift hp fun n =>
    Body.volume_valid.mono (e.slabs n).1 (mul_le_of_le_one_right e.nn (fade_le_one ha n))

omit [Tracks] in
lemma cycle (hp : 0 < P) (t : ℝ) :
    ∃ (n : ℤ) (z : ℝ), z ∈ Icc 0 (edge θ P) ∧ z ≤ P ∧ t = z + n * P := by
  obtain ⟨n, h⟩ := (existsUnique_sub_zsmul_mem_Ico hp t 0).exists
  rw [zsmul_eq_mul, zero_add] at h
  exact ⟨n, _, ⟨h.1, h.2.le.trans (le_add_of_nonneg_right (by positivity))⟩,
    h.2.le, (sub_add_cancel ..).symm⟩

variable [Cusp.Engine] [LawAPI]

lemma Echo.wave [StateAPI] (e : Echo τ a d s C) (ha : 0 ≤ a) (b : τ.Basic) :
    Wave (hit θ) univ (τ.drem s) C :=
  ((e.flow.tune b |>.slices_iff b e.spool .univ).mp (by
    intro t _
    obtain ⟨n, z, hz, _, rfl⟩ := cycle (θ := θ) b.pos t
    exact st_valid.mono ((e.slabs n).2 z hz)
      (mul_le_of_le_one_right e.nn (fade_le_one ha n)))).1

lemma tails [RegAPI] (v : θ.Valid) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {τ : Take θ} {a : ℝ} {d s C}, Echo τ a d s C → 0 ≤ a → τ.Basic →
        ∀ {y t}, y ≤ |t| → ∀ x,
          ‖tap t x (tangent τ s).strand‖ ≤
            K * C * Real.exp (a * (τ.P+1)) * Real.exp (-(a * (y+1))) := by
  obtain ⟨D, _, emb⟩ := WS_rg (E := EAlg.Ten ℝ) 0
  have k := le_max_left 1 D
  refine ⟨_, k, fun {τ a d s C} e ha b {y t} h x => ?_⟩
  obtain ⟨n, z, hz, l, rfl⟩ := cycle (θ := θ) b.pos t
  have ee := e.slabs n
  have tune := e.flow.tune b
  have ys := (tune.slice_iff b e.spool .univ (mem_univ _)).mp (ee.2 z hz)
  have nn := mul_nonneg e.nn (fade_nn (P := τ.P) (a := a) (n := n))
  have w : Wave (hit θ) {z + n * τ.P} (τ.drem s) (C * fade τ.P a n) :=
    ⟨nn, (LawAPI.drem_class b tune e.spool).mono (subset_univ _),
      fun _ ht => (mem_singleton_iff.mp ht).symm ▸ ys.1⟩
  rw [Prod.norm_def, Prod.norm_def, mul_assoc, ← Real.exp_add, mul_assoc]
  refine le_trans (b := max 1 D * (C * fade τ.P a n)) (max_le ?_ (max_le ?_ ?_)) ?_
  · exact (Iso_eval ee.1.1 hz x).trans (le_mul_of_one_le_left nn k)
  · exact ys.2.trans (le_mul_of_one_le_left nn k)
  · exact (RgOn_eval (emb (WS_of_le (Wave_iff.mp w).2.1
      (by unfold hit; upar at v.tower) le_rfl)) rfl (mem_univ x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) nn)
  · apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans k)
    apply mul_le_mul_of_nonneg_left _ e.nn
    apply Real.exp_le_exp.mpr
    have g := h.trans ((abs_add_le ..).trans
      (add_le_add_left ((abs_of_nonneg hz.1).le.trans l) _))
    linarith only [mul_le_mul_of_nonneg_left g ha]

end Replay

variable {p : Press θ} [Cusp.Engine] [Tracks] [Gear.Climate]

open Replay

namespace Chassis

lemma Staged.P {c : Chassis p} {w : Call} (s : c.Staged w) : (west p w).P = p.base.P :=
  s.cast.period

variable (c : Chassis p) {H : ℝ} {w : Hy Call} (hw : Near p.roll w)
  {l : Hy Pulse} (g : Ev (l.good θ H))
include hw

/-! ## Applying the uniform estimates -/

section
variable [StateAPI] [MotionAPI]

lemma amp {r : ℝ} (hr : -p.base.γ < r) :
    ∃ M : ℝ, Ev ((west p w).Amp (west p w).response r c.radius (driveBoost θ) M) := by
  have li := c.limit hw
  obtain ⟨M, _, i⟩ := li.uniform (r' := r)
    (li.ready.frost_gamma.trans hr) (c.stable.separated li.ready hr.le)
    (by rw [sub_self]; exact Little.zero)
    c.pos (j := driveBoost θ) (by unfold driveBoost; upar at c.valid.tower)
    (by unfold driveBoost Turf.roof; upar at c.valid.tower)
  refine ⟨M, ?_⟩
  filter_upwards [c.staged hw, i, li.gamma (show 0 < r + p.base.γ from neg_lt_iff_pos_add.mp hr)]
    with k s q t
  apply q.response s.ready s.stable
  rw [abs_one, mul_one] at t
  linarith only [(abs_le.mp t).1]

variable [RegAPI]
include g c

lemma listen :
    ∃ (a : ℝ) (B : Hy ℝ), 0 < a ∧ B ≲[Budget.base] 1 ∧
      Ev (Echo (west p w) a ((actual p w l).drive w l) (answer p w l) B) := by
  have gain : 0 < θ.gain := by
    unfold Turf.gain
    have i : (0:ℝ) < θ.B ∧ (0:ℝ) < θ.S := by upar at c.valid.tower
    exact div_pos (mul_pos (by norm_num) i.1) i.2
  have price := c.limit hw
  obtain ⟨a, ha, h⟩ := exists_between (lt_min gain price.ready.gamma)
  obtain ⟨hg, hr⟩ := lt_min_iff.mp h
  obtain ⟨U, u⟩ := c.amp hw (lt_trans (neg_lt_zero.mpr price.ready.gamma) ha)
  obtain ⟨V, v⟩ := c.amp hw (neg_lt_neg hr)
  obtain ⟨K, hK, desk⟩ := price.priced.desk (fb := true) (a := 0)
    (z := edge θ p.base.P) (by unfold edge; have := c.P; positivity)
    (.of_forall .zero) (j := hit θ)
    (by unfold Turf.Level Turf.bottom Turf.roof hit; upar at c.valid.tower) c.pos
  have q := c.spent_trial hw g (c.ctrl hw l)
  obtain ⟨M, hm, i⟩ := (Page.ink_valid ..).evValid.bound_one.mp q
  obtain ⟨C, hc, rings⟩ := pulse_ring c.valid c.P ha.le hg.le c.radius H M hm.le
  refine ⟨a, K * max C (max (U*C) (V*C)), ha, ?_, ?_⟩
  · rw [Budget.bound_base] at hK ⊢
    simpa only [one_mul] using hK.mul (.const _)
  filter_upwards [c.staged hw, u, v, desk, i, g] with k s u v desk i g
  rw [← s.P] at desk
  have e : answer p w l = (west p w).response ((actual p w l).drive w l) := by
    rw [Trial.drive, s.tape]; rfl
  rw [e]
  apply echo s.ready ha.le c.pos u v desk hc
  rw [s.P]
  exact rings l _ g i

end

/-! ## Replaying the base loop -/

open Bank

section
omit hw [Cusp.Engine] [Tracks] [Gear.Climate]

lemma lower_slots {x : Hy (ℝ → Cusp.Slots θ)} {r : Hy ℝ}
    {rel : Hy ℝ → Hy ℝ → Prop} {i j : ℕ}
    (h : GBound rel (ofNorm.cube i univ) x r) (l : j ≤ i) :
    GBound rel (ofNorm.cube j univ) x r :=
  h.map (.of_forall (fun _ f => cube_of_le f l))

lemma earn_extra [RegAPI] {s : ℝ} {x : Hy Field}
    {rel : Hy ℝ → Hy ℝ → Prop} [GRel rel .base]
    (h : GBound rel (Wave s univ) x 1) (l : boost θ 9 + 2 ≤ s) :
    GBound rel (extra θ) x 1 :=
  GBound.ws_rg (h.map (.of_forall fun _ g => WS_of_le (Wave_iff.mp g).2.1 l le_rfl))

lemma relay {x : Hy Field} {k j : ℕ}
    (lo : x ≺₀g[extra θ] 1) (hi : x ≲g[Iso k univ] 1) (l : j < k) :
    x ≺₀g[Iso j univ] 1 := by
  have z : x ≺₀g[Iso 0 univ] 1 :=
    GBound.rg_iso (lo.map (.of_forall fun _ e => RgOn_of_le e (Nat.zero_le _) le_rfl))
  exact GBound.relay_zero (f := x.uncurry) ofNorm_valid z hi l
    convex_univ convex_univ (fun _ _ => subset_univ _)

end

include c

abbrev lens (w : Call) := c.bank.tip (loopOrbit (west p w))

lemma nearimage :
    (west p w).u - p.base.u ≺₀g[Iso (θ.S-100) univ] 1 ∧
    (west p w).slots - p.base.slots ≺₀g[ofNorm.cube θ.pitch univ] 1 ∧
    (west p w).rem - p.base.rem ≺₀g[Wave θ.crown univ] 1 :=
  ⟨(c.flow hw).close.near.image.map (.of_forall fun _ h => h.1),
   (c.flow hw).close.near.image.map (.of_forall fun _ h => h.2.1),
   (c.flow hw).close.near.image.map (.of_forall fun _ h => h.2.2)⟩

lemma rate_near : (west p w).rates - p.base.rates ≺₀g[ofNorm] 1 :=
  gbound_ofNorm_iff.mpr (Budget.little_base.mpr (c.flow hw).close.near.rates)

lemma link : c.bank.Link univ (c.lens w) :=
  c.book.link ((c.nearimage hw).1.iso_of_le (by upar at c.valid.tower))
    (lower_slots (c.nearimage hw).2.1 (by
      unfold Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower)) (c.rate_near hw)

lemma rates_bound : (west p w).rates ≲g[ofNorm] 1 :=
  enlarge ofNorm_valid.evValid (c.rate_near hw) (fixed_bound ⟨_, le_rfl⟩)

lemma u_bound : (west p w).u ≲g[Iso (θ.S-100) univ] 1 :=
  enlarge Iso_evValid (c.nearimage hw).1 (fixed_bound c.air.high)

lemma slots_bound : (west p w).slots ≲g[ofNorm.cube θ.pitch univ] 1 :=
  enlarge (ofNorm_valid.cube ..).evValid (c.nearimage hw).2.1 (fixed_bound c.air.on.pitch)

lemma pages_bound : (fun _ => (west p w).tape) ≲g[c.bank.pages] 1 := by
  let j : Pulse := .force 0
  refine c.ink_pages ((c.gauge_g.mp (c.input_bound hw (c.ctrl hw j))).1.congr ?_)
  exact (c.staged hw).mono (·.tape j)

omit hw c [Tracks] [Gear.Climate] in
lemma period_rem [Cusp.EmitAPI] {τ : Take θ} (h : τ.Basic) :
    Function.Periodic τ.rem τ.P := by
  intro t
  have g : τ.rem (t + ((1:ℤ):ℝ) * τ.P) = τ.rem t :=
    congrArg (fun x => x.y t) (roll_loop h 1)
  simpa using g

omit hw c in
lemma Staged.play {c : Chassis p} {w : Call} (s : c.Staged w) :
    (c.lens w).play c.bank.τ.cut c.bank.τ.P (fun _ => (west p w).tape) =
      (west p w).cusp := by
  rw [lens, s.same.tip, s.same.cut, s.same.period]
  rfl

section
variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]

lemma play :
    (c.lens w).play c.bank.τ.cut c.bank.τ.P (fun _ => (west p w).tape)
      ≲g[Iso (bar θ 890) univ] 1 :=
  (c.link hw).play_iso c.book
    ((c.u_bound hw).iso_of_le (by upar at c.valid.tower))
    (lower_slots (c.slots_bound hw) (by
      unfold Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower))
    (c.pages_bound hw) (by upar at c.valid.tower)

lemma rem : (west p w).rem ≲g[Iso (bar θ 890) univ] 1 :=
  Iso_evValid.sub ((c.u_bound hw).iso_of_le (by upar at c.valid.tower))
    ((c.play hw).congr ((c.staged hw).mono (·.play)))

variable [Cusp.EmitAPI] [Ha.PanelAPI]

lemma thread : Ev (Thread Ha.shopI (west p w).rem) := by
  have t := (c.link hw).thread_play c.book ((c.play hw).iso_of_le
    (by upar at c.valid.tower)).mem
  filter_upwards [c.staged hw, t] with _ s t
  rw [s.play] at t
  exact Thread.sub ⟨s.air.on.per, fun _ => (s.air.on.fits _ trivial).1.1⟩ t

omit hw in
lemma center_clean : (center p).Clean :=
  let m := c.firm.mode
  let t := Thread.zero (c := Ha.shopI)
  let e := c.air.union
  { tiled := ⟨⟨m.u.per, m.y.per⟩, ⟨t.per, t.per⟩, e.per⟩
    looped := ⟨c.book.period, c.book.period_slots, period_rem c.book.toBasic, e.period⟩
    base := ⟨m.u, m.y⟩
    kick := ⟨t, t⟩
    v := e.canon }

variable [RegAPI]

omit hw in
lemma center_archived : center p ≲g[archive] 1 :=
  archive_g.mpr ⟨distance_g.mpr ⟨ofNorm_valid.evValid.zero,
    (fixed_bound c.air.union.iso).iso_of_le (by
      unfold Cell.depth Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower),
    (level_g.mp (down (fixed_bound c.firm.level)
      (by unfold Cell.depth; upar at c.valid.tower))).2, strings_valid.evValid.zero⟩,
    earn_extra (fixed_bound c.book.crown) (by unfold Turf.crown; upar at c.valid.tower),
    Rg_valid.evValid.zero⟩

lemma close_base (l : Hy Pulse) : (actual p w l).mute - center p ≺₀g[archive] 1 := by
  obtain ⟨u, q, y⟩ := c.nearimage hw
  have e := earn_extra (θ := θ) y (by unfold Turf.crown; upar at c.valid.tower)
  have pitch : Cell.depth θ ≤ θ.pitch := by
    unfold Cell.depth Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower
  have m : p.base.rem ≲g[Iso (bar θ 890) univ] 1 :=
    (strings_g.mp (level_g.mp (fixed_bound c.firm.level)).2).2.2
  exact archive_g.mpr ⟨distance_g.mpr ⟨
    (gbound_ofNorm_iff.mpr (c.ctrl hw l)).congr (.of_forall (sub_zero _).symm),
    (c.flow hw).close.v.iso_of_le pitch,
    strings_g.mpr ⟨u.iso_of_le (by unfold Cell.depth; upar at c.valid.tower),
      lower_slots q pitch, relay e (Iso_evValid.sub (c.rem hw) m)
        (by unfold Cell.depth; upar at c.valid.tower)⟩,
    strings_valid.evValid.zero.congr (.of_forall (sub_zero _).symm)⟩, e,
    Rg_valid.evValid.zero.congr (.of_forall (sub_zero _).symm)⟩

end

/-! ## Replaying the impulse -/

variable [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI]

lemma dcusp_bound {s : Hy (Song θ)}
    (hs : s.body ≲g[Body.volume θ univ] 1)
    (hd : s.drive ≲g[c.loud] 1) :
    (west p w).dcusp s ≲g[Iso (Cell.depth θ) univ] 1 := by
  let D : Hy Box := Cross.two 1 1
  let k := Cell.depth θ
  have u := (c.u_bound hw).iso_of_le
    (show k+2+1 ≤ _ by unfold k Cell.depth; upar at c.valid.tower)
  have q := lower_slots (c.slots_bound hw)
    (show k ≤ _ by
      unfold k Cell.depth Turf.pitch Turf.sound Turf.cash; upar at c.valid.tower)
  have su : s.u ≲g[Iso (k+2) univ] 1 :=
    hs.map (.of_forall fun _ h =>
      Iso_of_le h.1 (by unfold k Cell.depth; upar at c.valid.tower))
  have sq : s.slots ≲g[ofNorm.cube k univ] 1 :=
    hs.map (.of_forall fun _ h =>
      cube_of_le h.2 (by unfold k Cell.depth; upar at c.valid.tower))
  refine ((Cusp.PlaybackAPI.dplay c.valid (B := D) .univ c.book.pos c.pos (.zero _)
    (.of_forall le_rfl) (k := k) (l := 0) ?_ (i := c.lens w) (v := s.tip)
    (c.book.sleeve (i := c.lens w) .univ (fun _ _ => c.link hw)).visor ?_
    ⟨(c.rates_bound hw).const_box ofNorm_valid.evValid _,
      u.const_box Iso_evValid _, q.const_box (ofNorm_valid.cube ..).evValid _⟩
    ⟨(vol_g.mp hd).2.2.const_box ofNorm_valid.evValid _,
      su.const_box Iso_evValid _, sq.const_box (ofNorm_valid.cube ..).evValid _⟩
    ((c.pages_bound hw).const_box pages_valid.evValid _)
    ((vol_g.mp hd).2.1.const_box pages_valid.evValid _)).2.vertex
      (s := ∅) (.of_forall (by intro _; exact Finset.empty_subset _))).congr ?_
  · refine ⟨le_rfl, by norm_num, ?_⟩
    unfold k Cell.depth; upar at c.valid.tower
  · exact (c.staged hw).mono fun h _ _ =>
      h.air.on.smooth.of_le (by unfold Turf.xt; upar at c.valid.tower)
  · filter_upwards [c.staged hw] with _ h
    change (c.lens w).dplay _ _ _ _ _ = _
    rw [lens, h.same.tip, h.same.cut, h.same.period]
    rfl

variable [Cusp.EmitAPI] [Ha.PanelAPI] [LawAPI] [StateAPI] [MotionAPI] [RegAPI]
include g

lemma reception : Reception p w l := by
  obtain ⟨a, B, ha, hB, i⟩ := c.listen hw g
  have r := c.staged hw
  have song : (answer p w l).body ≲g[Body.volume θ univ] 1 :=
    ⟨B, (i.and r).mono (fun h => h.1.body ha.le h.2.air.on.pos), hB⟩
  have drive : (answer p w l).drive ≲g[c.loud] 1 :=
    (c.drive hw g (c.ctrl hw l)).congr (i.mono (·.drive.symm))
  have wave : (west p w).drem (answer p w l) ≲g[Wave (hit θ) univ] 1 :=
    ⟨B, (i.and r).mono (fun h => h.1.wave ha.le h.2.air.on.toBasic), hB⟩
  have near := c.close_base hw l
  refine ⟨?_, ?_, near, (c.gauge_g.mp (c.input_close hw (c.ctrl hw l))).2.2,
    (c.flow hw).variant.slip, ?_⟩
  · filter_upwards [i, r, wave.mem, c.thread hw] with _ i s wv y
    have b := s.air.on
    have f := i.flow.tune b.toBasic
    have u : Thread Ha.shopI (west p w).u := ⟨b.per, fun _ => (b.fits _ trivial).1.1⟩
    have z : Thread Ha.shopI ((west p w).drem (answer p w l)) :=
      ⟨WS_per (Wave_iff.mp wv.choose_spec).2.1, fun _ =>
        (LawAPI.drem_fits b.toBasic f i.spool .univ _ trivial).1.1⟩
    have e := s.air.union
    refine
      { tiled := ⟨⟨u.per, y.per⟩, ⟨f.per, z.per⟩, e.per⟩
        looped := ⟨?_, ?_, ?_, ?_⟩
        base := ⟨u, y⟩
        kick := ⟨⟨f.per, fun _ => (f.fits _ trivial).1.1⟩, z⟩
        v := ?_ }
    · rw [← s.P]; exact b.period
    · rw [← s.P]; exact b.period_slots
    · rw [← s.P]; exact period_rem b.toBasic
    · rw [← s.P]; exact e.period
    · rw [← s.cast.cap]; exact e.canon
  · obtain ⟨all, y, _⟩ := archive_g.mp (enlarge archive_valid.evValid near c.center_archived)
    obtain ⟨ctrl, v, b, _⟩ := distance_g.mp all
    have u : (answer p w l).u ≲g[Iso (Cell.depth θ) univ] 1 :=
      song.map (.of_forall fun _ h => Iso_of_le h.1 (by unfold Cell.depth; upar at c.valid.tower))
    exact archive_g.mpr ⟨distance_g.mpr ⟨ctrl, v, b,
      strings_g.mpr ⟨u, song.map (.of_forall fun _ h =>
        cube_of_le h.2 (by unfold Cell.depth; upar at c.valid.tower)),
        Iso_evValid.sub u (c.dcusp_bound hw song drive)⟩⟩, y,
      earn_extra wave (by unfold hit; upar at c.valid.tower)⟩
  · intro d late
    obtain ⟨K, _, t⟩ := tails c.valid
    let z := Real.exp (a * (p.base.P+1))
    refine ⟨K*B*z*Real.exp (-(a*((d.n:ℝ)+1))), ?_, ?_⟩
    · rw [Budget.bound_base] at hB
      simpa only [one_mul] using (((Bound.const K).mul hB).mul (.const z)).mul
        (late.exp (k := 40000) ha (.of_forall le_rfl))
    · filter_upwards [i, r] with _ i s
      unfold z; rw [← s.P]
      exact fun _ h => t i ha.le s.air.on.toBasic h

omit hw g in
theorem broadcast : Broadcast p :=
  ⟨c.valid, c.P.ne',
    ⟨le_trans (by norm_num) c.cap.1, le_trans c.cap.2 (by norm_num)⟩,
    c.center_clean, c.center_archived.mem.exists.choose_spec, fun hw h => c.reception hw h⟩

end Chassis

/-! ## Input and output for west-side analysis in a lap -/

namespace Lap
open Ultra.Extensions

open Bank _root_.Cross Ultra.Cross
variable (b : Lap p) {x : Hy (Trial p)} {h : Hy ℝ}

/-- Likely accurate trial; certify robustness here. -/
def Sunset (x : Hy (Trial p)) : Prop :=
  x - b.A ≲g[listenGauge] b.d.fee 400

/-- Situation for verifying accuracy at any reasonable score.
`h` bounds the error; used when much bigger than target error. -/
structure Flare (x : Hy (Trial p)) (h : Hy ℝ) : Prop where
  step : Step h
  dim : b.cost ≺ h
  score : b.score x ≺ h
  hears : b.hears x
  crop : Ev (x.kick.Cropped b.d)
  quiet : b.QuietWindow x
  low : x - b.A ≲g[readGauge] h

section
variable [UIdx] (x : Trial p) (h : ℝ)
/-- Horizontal secant. -/
abbrev hor := h⁻¹ • (b.O x - b.O b.A)
/-- Mixed secant. -/
abbrev mix := h⁻¹ • (b.X x - b.X b.A)

abbrev height := x.height b.w b.l b.d
end

/-- Secant information for compactness/taking limits. -/
structure Played (z : Hy (Orbit θ)) : Prop where
  slice : b.B.Slice b.a z
  level : z ≲g[b.level 670] 1
  wave : z.y ≲g[Wave (boost θ 3) univ] 1

def Low (x : Hy (Trial p)) (c : Check) : Prop :=
  ∀ z : Hy Point4, Ev (z.2 ∈ c.region p) →
    b.height x c z ≲ b.d.fee 200

/-- What we need from renewal and regularity upgrade for score
robustness and the stability analysis. -/
structure West : Prop where
  low {x : Hy (Trial p)} : b.hears x → b.Sunset x → b.Low x .both
  hor {x : Hy (Trial p)} {h : Hy ℝ} :
    b.Flare x h → h ≺₀ 1 → b.Played (b.hor x h)
  mix {x : Hy (Trial p)} {h : Hy ℝ} :
    b.Flare x h → b.hor x h ≺₀g[b.level 10] 1 →
    ∀ n : Hy ℤ, b.Played (Orbit.roll p.base.P n (b.mix x h))

lemma delta_nn : Ev (0 ≤ b.Δ) := b.test.surrogate.mono And.left
lemma cost_pos : Ev (0 < b.cost) :=
  b.delta_nn.mono (add_pos_of_pos_of_nonneg (b.d.pos _))

lemma floor_bound : b.d.floorCost ≲ b.cost :=
  .of_le (.of_forall (b.d.pos _).le) (b.delta_nn.mono le_add_of_nonneg_right)

lemma delta_bound : b.Δ ≲ b.cost :=
  .of_le b.delta_nn (.of_forall (le_add_of_nonneg_left (b.d.pos _).le))

lemma fee_cost {r : ℝ} (hr : 1 ≤ r) : b.d.fee r ≺ b.cost :=
  (b.test.toLate.lower ((tail_lt b.valid).trans_le
    (le_trans (by norm_num) hr))).trans_bound b.floor_bound

lemma cost_tiny : b.cost ≺ 1 :=
  b.test.toLate.floor_tiny.add b.test.small

lemma cost_step : Step b.cost :=
  (b.cost_pos.and b.cost_tiny.lt).mono fun h =>
    ⟨h.1, by simpa only [abs_one, abs_of_pos h.1] using h.2.le⟩

lemma Flare.scale {b : Lap p} (f : b.Flare x h) :
    ScalePair b.d h :=
  ⟨b.test.toLate, f.step, b.floor_bound.trans f.dim.bound⟩

lemma hear_low (hx : b.hears x) : x ≲g[readGauge] 1 :=
  hx.bound.distance_of_le (by upar at b.valid.tower) (by upar at b.valid.tower)

/-- The error-bound argument. It suffices to improve little-oh in
the situation `Flare`. -/
lemma accuracy (hx : b.hears x) (cr : Ev (x.kick.Cropped b.d))
    (lip : Ev (∃ C ≥ 0, x.Smooth b.w b.l b.d C))
    (improve : ∀ h : Hy ℝ, b.Flare x h → x - b.A ≺₀g[readGauge] h) :
    x - b.A ≲g[readGauge] b.cost + b.score x := by
  let g := readGauge (p := p)
  have v : g.Valid := distance_valid
  let r : Hy ℝ := g.norm (x - b.A)
  have ur : Ev (0 ≤ r) := .of_forall (v.norm_nonneg _)
  have us : Ev (0 ≤ b.score x) := .of_forall (x.score_nonneg ..)
  have lo := v.evValid.sub (b.hear_low hx) (b.hear_low b.heard)
  have l : r ≲ 1 := Budget.bound_base.mp (v.evValid.norm lo)
  refine v.evValid.iff.mpr ⟨lo.mem, Budget.bound_base.mpr ?_⟩
  by_contra bad
  have w : b.cost + b.score x ≺ r := bad
  have pos : Ev (0 < r) := by
    filter_upwards [ur, w.lt] with _ h f
    rw [abs_of_nonneg h] at f
    exact (abs_nonneg _).trans_lt f
  let h : Hy ℝ := min r 1
  have step : Step h := pos.mono fun i => ⟨lt_min i zero_lt_one, min_le_right ..⟩
  have sm : h ≲ r := .of_le (step.mono fun i => i.1.le) (.of_forall (min_le_left ..))
  have bg : r ≲ h := by
    by_cases e : Ev (r ≤ 1)
    · exact .of_le ur (e.mono fun h => le_min le_rfl h)
    · exact l.trans (.of_le (.of_forall zero_le_one)
        ((ev_not.mpr e).mono fun h => le_min (le_of_not_ge h) le_rfl))
  have a := b.cost_pos.mono le_of_lt
  have ss : b.score x ≺ r :=
    Bound.trans_strict (.of_le us (a.mono le_add_of_nonneg_left)) w
  have j := improve h
    ⟨step, (Bound.trans_strict (.of_le a (us.mono le_add_of_nonneg_right)) w).trans_bound bg,
      ss.trans_bound bg, hx, cr, b.quiet ((ss.trans_bound l).lt.mono fun i =>
        (le_abs_self _).trans (by simpa only [abs_one] using i.le)) lip,
      v.evValid.iff.mpr ⟨lo.mem, Budget.bound_base.mpr bg⟩⟩
  exact (Budget.little_base.mp (v.evValid.norm j)).strict step.ne sm

/-! ## West: robustness -/

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma max_bound {x y z : Hy ℝ} (hx : x ≲ z) (hy : y ≲ z) : max x y ≲ z := by
  by_cases e : Ev (x ≤ y)
  · exact hy.congr (e.mono fun h => (max_eq_right h).symm) (.of_forall rfl)
  · exact hx.congr ((ev_not.mpr e).mono fun h => (max_eq_left (le_of_not_ge h)).symm)
      (.of_forall rfl)

section
variable [Cusp.EmitAPI] [Cusp.LocatorAPI] [Ha.ClipAPI] [LawAPI] [StateAPI]
variable [MotionAPI] [RegAPI]

lemma actual_quiet : Ev (b.B.Quiet b.a (b.O b.A) (b.X b.A)) := by
  obtain ⟨_, _, _, _, i⟩ := b.c.listen b.test.near b.test.good
  filter_upwards [b.c.staged b.test.near, i] with k s i
  have x : b.X b.A = tangent (west p b.w) (answer p b.w b.l) :=
    Orbit.ext i.drive.symm rfl
  have o : b.O b.A = loopOrbit (west p b.w) := s.orb b.l
  have a : b.a = (west p b.w).k := s.cast.k.symm
  rw [x, o, a]
  exact b.c.book.quiet s.same s.air.on (i.flow.tune s.air.on.toBasic) s.check.ready

lemma actual_O (t : Hy ℝ) (y : Hy (V 3)) (hy : Ev (y ∈ Ha.ki)) :
    ‖tap t y (b.clipped (b.O b.A))‖ ≲ b.d.fee 200 :=
  Bound.zero.congr ((b.actual_quiet.and hy).mono fun h => by
    rw [(h.1 t y h.2).1, norm_zero]) (.of_forall rfl)

variable [Micro.MoserAPI] [Ha.Wiring.API] [He.DampAPI]
  [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Ha.PanelAPI]

lemma actual_Y (t : Hy ℝ) (y : Hy (V 3)) (hy : Ev (y ∈ Ha.ki)) :
    ‖tap t y (b.clipped (b.Y b.A))‖ ≲ b.d.fee 200 := by
  change ‖tap t y (b.B.signal b.a (b.O b.A + b.d.probe • b.X b.A))‖ ≲ b.d.fee 200
  exact (Quiet.test b.c.firm (b.O_halo b.heard) b.allowed.bound
    (down (b.X_bound b.heard) (by upar at b.valid.tower)) (b.X_mode b.heard)
    b.actual_quiet (probe_step b.d) b.probe t y hy).trans
    (by simp only [pow_two]; exact fee_mul _ (by norm_num))

lemma low_I (hx : b.hears x) (sun : b.Sunset x) : b.Low x .both := by
  intro z hz
  let val [UIdx] (o : Orbit θ) := tap z.1 z.2 (b.clipped o)
  have h {u v : Hy (Orbit θ)} (hu : b.B.Halo u) (hv : b.B.Halo v)
      (d : u - v ≲g[b.level 790] b.d.fee 400)
      (q : ‖val v‖ ≲ b.d.fee 200) :
      ‖val u‖ ≲ b.d.fee 200 := by
    have p := hu.lip hv b.c.firm b.allowed.bound (fee_step b.d (by norm_num : (0:ℝ) ≤ 400))
      (down d (by upar at b.valid.tower))
    have w : ‖val u - val v‖ ≲ b.d.fee 400 :=
      Budget.bound_base.mp (gbound_ofNorm_iff.mp
        (p.map (.of_forall fun _ e => strings_tap e trivial _)))
    exact Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_norm_sub_add ..)))
      ((w.trans (fee_mono _ (by norm_num))).add q)
  refine (max_bound (h (b.O_halo hx) (b.O_halo b.heard) (b.O_sub le_rfl sun)
    (b.actual_O _ _ hz)) (h (b.Y_halo hx) (b.Y_halo b.heard) (b.Y_sub le_rfl sun)
    (b.actual_Y _ _ hz))).congr ?_ (.of_forall rfl)
  exact ((b.height_both hx).and hz).mono fun e => (e.1 z e.2).symm

end

/-! ## West: applying the upgrade -/

abbrev cube [UIdx] (x : Trial p) : Cu (Orbit θ) :=
  quad (b.O b.A) (b.O x) (b.Y b.A) (b.Y x)

/- Pay for the whole mixed cube. `v` and `w` are the vertical slopes. -/

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma cube_price {E : Type*} [AddCommGroup E] [Module ℝ E] {d : Hy (Dial θ)}
    {g : Gauge E} {m : HC E} (hg : g.Valid) (step : Step h) {v w : Hy E}
    (l : Ev (c01 m = c00 m + d.probe • v))
    (r : Ev (c11 m = c10 m + d.probe • w))
    (corner : c00 m ≲g[g] 1) (side : c10 m - c00 m ≲g[g] h)
    (up : v ≲g[g] 1) (tilt : w - v ≲g[g] h) :
    m ≲g[g.box (d.rect h)] 1 := by
  have a := hg.evValid
  refine (a.two_iff step (probe_step d)).mpr ⟨corner,
    (a.unscale step.ne).mpr (by simpa only [mul_one]), up.congr ?_, (a.unscale step.ne).mpr ?_⟩
  · exact l.mono fun l => by rw [l, add_sub_cancel_left, inv_smul_smul₀ (d.pos _).ne']
  · simp only [mul_one]
    exact tilt.congr ((l.and r).mono fun ⟨l, r⟩ => by
      rw [twist, r, l, add_sub_cancel_left, add_sub_cancel_left,
        inv_smul_smul₀ (d.pos _).ne', inv_smul_smul₀ (d.pos _).ne'])

section

variable [Cusp.EmitAPI] [Cusp.LocatorAPI] [Ha.ClipAPI] [LawAPI] [StateAPI]
variable [MotionAPI] [RegAPI] [Micro.MoserAPI] [Ha.Wiring.API] [He.DampAPI]
  [Cusp.FieldBoxAPI] [Cusp.PlaybackAPI] [Ha.PanelAPI]

lemma tuned (f : b.Flare x h) : b.B.Tuned b.d h b.a (b.cube x) := by
  have ou := b.O_bound b.heard
  have ov := b.O_bound f.hears
  have xu := b.X_bound b.heard
  have xv := b.X_bound f.hears
  refine ⟨b.c.firm, f.scale.big, f.step, f.scale.size, b.allowed,
    .two (b.O_halo b.heard) (b.O_halo f.hears) (b.Y_halo b.heard) (b.Y_halo f.hears),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact cube_price level_valid Step.one
      (v := b.X b.A) (w := b.X x) (.of_forall rfl) (.of_forall rfl)
      ou (level_valid.evValid.sub ov ou) xu (level_valid.evValid.sub xv xu)
  · exact cube_price level_valid f.step
      (v := b.X b.A) (w := b.X x) (.of_forall rfl) (.of_forall rfl)
      (down ou (by upar at b.valid.tower)) (b.O_sub (x := x) (y := b.A) (by decide) f.low)
      (down xu (by upar at b.valid.tower)) (b.X_sub (by decide) f.low)
  · exact cube_price Iso_valid f.step
      (v := (b.X b.A).force) (w := (b.X x).force) (.of_forall rfl) (.of_forall rfl)
      Iso_evValid.zero (Iso_evValid.zero.congr (.of_forall (sub_zero _).symm))
      (vol_g.mp (b.c.drive (x := b.A) b.test.near b.test.good (b.ctrl b.heard))).1
      (vol_g.mp (b.c.drive_sub (x := x) (y := b.A) b.test.near b.test.good
        (gbound_ofNorm_iff.mp (distance_g.mp f.low).1))).1
  · exact cube_price WS_valid Step.one
      (v := b.A.kick.y) (w := x.kick.y) (.of_forall rfl) (.of_forall rfl)
      b.heard.base (WS_valid.evValid.sub f.hears.base b.heard.base)
      b.heard.kick (WS_valid.evValid.sub f.hears.kick b.heard.kick)
  · intro v hv t y hy
    have compare {j : Finset ℕ} (e : Ev (j = v))
        (m : ‖tap t y (b.clipped (vertex j (b.cube x)))‖ ≲ b.d.fee 170) :
        ‖tap t y (b.clipped (vertex v (b.cube x)))‖ ≲ b.d.fee 170 :=
      m.congr (e.mono fun h => by rw [h]) (.of_forall rfl)
    rcases four hv with e|e|e|e
    · exact compare e ((b.actual_O t y hy).trans (fee_mono _ (by norm_num)))
    · exact compare e (b.checks_O f.hears f.quiet t y hy)
    · exact compare e ((b.actual_Y t y hy).trans (fee_mono _ (by norm_num)))
    · exact compare e (b.checks_Y f.hears f.quiet f.crop t y hy)

variable [Take.Loom] [Ha.ThermostatAPI] [CabinetAPI] [Ha.BoxAPI] [Micro.ParaPhysAPI]
  [Ha.RunAPI] [Micro.ParaExtraAPI] [Ha.ResponseAPI] [ResidueAPI] [Cusp.SolveBoxAPI]

lemma play_hor (f : b.Flare x h) (ht : h ≺₀ 1) : b.Played (b.hor x h) := by
  have s := b.tuned f
  have j : b.B.Backed b.a (vertex ∅ (b.cube x)) :=
    b.c.backed b.test.near b.l (.of_forall rfl)
  exact ⟨s.slice_h s.exacting ht, (s.grade j).horizontal f.step,
    (s.renew j).horizontal f.step⟩

lemma play_mix (f : b.Flare x h) (lo : b.hor x h ≺₀g[b.level 10] 1)
    (n : Hy ℤ) : b.Played (Orbit.roll p.base.P n (b.mix x h)) := by
  let L : Hy (Module.End ℝ (Orbit θ)) := Orbit.roll p.base.P n
  let m : HC (Orbit θ) := L (b.cube x)
  have i : h⁻¹ • (c10 m - c00 m) ≺₀g[b.level 10] 1 :=
    (reroll lo p.base.P n).congr (.of_forall (by
      intro; rw [hor, map_smul, map_sub]; rfl))
  have s : b.B.Tuned b.d h b.a m := (b.tuned f).shift n
  have j : b.B.Backed b.a (vertex ∅ m) :=
    b.c.backed b.test.near b.l (b.O_roll b.heard n)
  have q : b.Played (h⁻¹ • twist b.d.probe m) :=
    ⟨s.slice_m s.exacting i, (s.grade j).mixed f.step (probe_step b.d),
      (s.renew j).mixed f.step (probe_step b.d)⟩
  suffices e : (fun [UIdx] => L (b.mix x h)) = (fun [UIdx] => h⁻¹ • twist b.d.probe m) from
    e.symm ▸ q
  funext
  have w (y : Trial p) :
      b.d.probe⁻¹ • (L (b.Y y) - L (b.O y)) = L (b.X y) := by
    rw [← map_sub, ← map_smul]
    change L (_ • ((b.O y + _ • _) - _)) = _
    rw [add_sub_cancel_left, inv_smul_smul₀ (b.d.pos _).ne']
  rw [mix, map_smul, map_sub, ← w, ← w b.A]
  rfl

theorem west_end : b.West :=
  ⟨b.low_I, b.play_hor, b.play_mix⟩

end

/-! ## Compactness and identification for west slopes -/

open scoped Topology
variable {z : Hy (Orbit θ)} {o : Orbit θ}

/-- Regular tangent to the station in chamber I, including a
matching high-order remainder. -/
structure Etched (o : Orbit θ) : Prop where
  level : (b.level 650).mem o
  wave : (Wave (boost θ 3) univ).mem o.y
  tune : p.base.TuneOn true univ o.song
  y : p.base.drem o.song = o.y

/-- Periodicity of the fields of a west orbit. -/
structure Repeats (P : ℝ) (o : Orbit θ) : Prop where
  u : Function.Periodic o.u P
  q : Function.Periodic o.q P
  y : Function.Periodic o.y P

section
omit [Cusp.Engine] [Tracks] [Gear.Climate]

lemma closes_wave [RegAPI] {s : ℝ} {f : Hy Field} {g : Field} (hs : 3 ≤ s)
    (wf : f ≲g[Wave s univ] 1)
    (n : Near (𝓝 g) f) (cl : g.Class 1 univ) :
    (Wave s univ).mem g := by
  obtain ⟨R, _, w⟩ := Wave_valid.evValid.bound_one.mp wf
  have l : 2 ≤ s - 1 := by linarith only [hs]
  have m := w.mono (fun a => Wave_iff.mp a)
  refine ⟨R, Wave_iff.mpr ⟨cl, ?_, ?_⟩⟩
  · exact (WS_closed (by linarith only [hs]) ..).mem_of_tendsto n (m.mono (·.2.1))
  · refine ((WS_dt_iff cl .univ).mp ((WS_closed l ..).mem_of_tendsto n ?_)).2
    exact m.mono fun e => (WS_dt_iff e.1 .univ).mpr
      ⟨WS_of_le e.2.1 (sub_le_self _ zero_le_one) le_rfl, e.2.2⟩

open Micro in
lemma closes_stencil [RegAPI] [Micro.ParaPhysAPI] {f : Hy Field} {g : Field} {k : ℕ}
    (n : Near (𝓝 g) f) (wf : f ≲g[Iso k univ] 1) (hk : 6 < k)
    (per : Ev (f.Per univ)) (st : Stencil 3) {O} (ho : IsOpen O)
    (cn : Ev (∀ t, st.extendPhys O (f t) = f t)) (t : ℝ) :
    st.extendPhys O (g t) = g t := by
  let E := st.extendPhys (E := EAlg.Ten ℝ) O
  let T := Icc t (t+1)
  have p : Ev (Per (f - g) T) := (per.mono fun e _ _ => per_sub e (relay_per n per) _ trivial)
  have n' : (fun t => E (f t)) - (fun t => E (g t)) ≺₀g[Iso 0 T] 1 :=
    ((wf.relay_slab n hk per t (t+1)).iso_extendPhys (k := 0)
      p st (.of_forall ho)).congr (.of_forall (funext fun _ => map_sub E _ _))
  funext x
  exact (n'.dial_near (left_mem_Icc.mpr (by linarith only)) x).eq_of_eq
    (near_pi.mp (near_pi.mp n t) x) (cn.mono fun e => congrFun (e t) x)

lemma slots_slab {f : Hy (ℝ → Slot θ)} {g : ℝ → Slot θ} {k j : ℕ}
    (wf : f ≲g[ofNorm.cube k univ] 1) (n : Near (𝓝 g) f)
    (hk : j < k) (r s : ℝ) :
    f - g ≺₀g[ofNorm.cube j (Icc r s)] 1 := by
  refine (wf.relay_diff (wf.relay_mem n)).relay_compact (relay_sub_near n)
    hk (convex_Icc (r-1) (s+1)) (convex_Icc ..) ?_ isCompact_Icc
      (.of_forall (fun _ ht => ⟨_, ht, rfl⟩))
  intro x hx
  rw [Real.closedBall_eq_Icc]
  exact Icc_subset_Icc (by linarith only [hx.1]) (by linarith only [hx.2])

end

/-- Input-direct convergence. -/
def HasTrack (z : Hy (Orbit θ)) (d : Drive) : Prop :=
  let V := b.B.vol (bar θ 650) univ
  V.mem d ∧ z.drive - d ≺₀g[V] 1

lemma freq : b.a⁻¹ - p.base.k⁻¹ ≺₀ 1 := by
  have e : Ev ((west p b.w).k = b.a) :=
    (b.c.staged b.test.near).mono (·.cast.k)
  intro ε g
  have q : (west p b.w).k⁻¹ - p.base.k⁻¹ ≺₀ 1 := (b.c.flow b.test.near).close.near.freq
  filter_upwards [q g, e] with _ h e
  rwa [← e]

structure Extraction : Prop where
  limit {z : Hy (Orbit θ)} {d : Drive} :
    b.Played z → b.HasTrack z d →
      ∃ o : Orbit θ, b.Etched o ∧ o.drive = d ∧ b.B.Focus z o ∧
        (Ev (Repeats p.base.P z) → Repeats p.base.P o ∧ z - o ≺₀g[b.level 650] 1)

section

variable [RegAPI] [Micro.ParaPhysAPI] [Ha.ClipAPI] [He.DampAPI] [Ha.PanelAPI]
  [Micro.MoserAPI] [Ha.Wiring.API] [Cusp.SecantAPI] [Cusp.PlaybackAPI]
  [Cusp.EmitAPI] [Cusp.FieldBoxAPI]

theorem extract : b.Extraction := by
  constructor
  intro z d g t
  obtain ⟨u0, q0, y0⟩ := strings_g.mp (level_g.mp g.level).2
  obtain ⟨u, nu, mu⟩ := u0.relay_field
  obtain ⟨q, nq, mq⟩ := q0.relay_limit
  obtain ⟨y, ny, my⟩ := y0.relay_field
  have l : bar θ 650 < bar θ 670 := by upar at b.valid.tower
  have pu := g.slice.mode.mono (·.u.per)
  have py := g.slice.mode.mono (·.y.per)
  let o : Orbit θ := .mk d (.mk u q y)
  have k : b.B.Focus z o :=
    have m : o ≲g[b.level 650] 1 :=
      level_g.mpr ⟨fixed_bound t.1, strings_g.mpr
        ⟨(fixed_bound mu).iso_of_le l.le, Chassis.lower_slots (fixed_bound mq) l.le,
          (fixed_bound my).iso_of_le l.le⟩⟩
    ⟨m.mem.exists.choose_spec,
      ⟨relay_per nu pu,
        closes_stencil nu u0 (by upar at b.valid.tower) pu _
          (Ha.tor_ball _).isOpen (g.slice.mode.mono (·.u.canon))⟩,
      fun a c _ => level_g.mpr
        ⟨t.2.map (.of_forall fun _ e => ⟨Iso_mono e.1 (subset_univ _), e.2⟩),
          strings_g.mpr ⟨u0.relay_slab nu l pu a c, slots_slab q0 nq l a c,
            y0.relay_slab ny l py a c⟩⟩⟩
  have w := closes_wave (by upar at b.valid.tower) g.wave ny
    (Iso_class (Iso_of_le my.choose_spec (by upar at b.valid.tower)) isOpen_univ)
  have n := g.slice.tune b.c.firm b.freq k
  refine ⟨o, ⟨k.level, w, n.1, n.2⟩, rfl, k, fun a => ?_⟩
  have ut := a.mono (·.u)
  have qt := a.mono (·.q)
  have yt := a.mono (·.y)
  exact ⟨⟨relay_period nu ut, relay_period nq qt, relay_period ny yt⟩,
    level_g.mpr ⟨t.2, strings_g.mpr ⟨u0.relay_spacetime nu l pu b.c.P ut,
      q0.relay_periodic nq l b.c.P qt, y0.relay_spacetime ny l py b.c.P yt⟩⟩⟩

end

namespace Etched
variable {b} (e : b.Etched o)
include e

lemma spool : p.base.Spool o.song.tape :=
  ⟨b.c.radius, b.c.pos, _, Cusp.tape_mono e.level.choose_spec.1.2.1 b.c.pos le_rfl θ.gain_nonneg⟩

lemma zero_of_song (h : o.song = 0) : o = 0 := by
  refine Orbit.ext (congrArg Song.drive h) (Strand.ext (congrArg (·.u) h)
    (congrArg (·.slots) h) ?_)
  change o.y = 0
  rw [← e.y, h, map_zero]

variable [LawAPI]

lemma slices : ∃ C, ∀ t, stGauge θ (boost θ 3) (p.base.slice t o.song) C := by
  obtain ⟨D, l⟩ := e.level
  obtain ⟨W, w⟩ := e.wave
  rw [← e.y] at w
  have m := (e.tune.slices_iff b.c.air.on.toBasic e.spool .univ).mpr
    ⟨Wave_valid.mono w (le_max_left W D),
      fun _ h => le_trans (cube_apply l.2.1.2 h) (le_max_right ..)⟩
  exact ⟨_, fun t => m t trivial⟩

lemma flow : p.base.Flows o.song :=
  e.tune.flow b.c.air.on.toBasic .univ

variable [StateAPI]

lemma plays : p.base.Plays o.song :=
  ⟨e.flow, _, st_down (e.slices.choose_spec _) (by unfold Turf.mid; upar at b.valid.tower)⟩

lemma keeps : p.base.Keeps 0 o.song := by
  obtain ⟨C, c⟩ := e.slices
  refine ⟨C, st_valid.nonneg (c 0), fun n _ => ?_⟩
  simp only [Green.weight, zero_mul, mul_zero, Real.exp_zero, mul_one]
  exact st_down (c _) (by unfold Turf.floor; upar at b.valid.tower)

lemma response : p.base.response o.drive = o.song :=
  b.c.ready.response_eq b.c.stable e.flow (e.keeps.remembers.mono b.c.ready
    (neg_nonpos.mpr b.c.ready.gamma.le))

lemma zero (hd : o.drive = 0) : o = 0 :=
  e.zero_of_song (by rw [← e.response, hd, map_zero])

end Etched

/-! ## Mixed coefficient: reduction to pure stability -/

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma via_points {E G : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : Hy (E → G)} {j k : ℕ}
    (hi : x ≲g[ofNorm.cube k univ] 1) (l : j < k)
    (lo : ∀ t : Hy E, x t ≺₀g[ofNorm] 1) :
    x ≺₀g[ofNorm.cube j univ] 1 :=
  GBound.relay_zero ofNorm_valid
    (GBound.cube_zero_of_apply ofNorm_valid.evValid (fun t _ => lo t))
    hi l convex_univ convex_univ (fun _ _ => subset_univ _)

section
variable [StateAPI] [LawAPI]

lemma vanish (ex : b.Extraction)
    (play : ∀ n : Hy ℤ, b.Played (Orbit.roll p.base.P n z))
    (null : z.drive ≺₀g[b.B.vol (bar θ 650) univ] 1) :
    z.strand ≺₀g[strings (bar θ 645) univ] 1 := by
  have point (t : Hy ℝ) (x : Hy (V 3)) :
      z.u t x ≺₀g[ofNorm] 1 ∧ z.q t ≺₀g[ofNorm] 1 ∧ z.y t x ≺₀g[ofNorm] 1 := by
    obtain ⟨u, n, e⟩ := b.reduce_time t
    let v : Hy (Orbit θ) := Orbit.roll p.base.P n z
    have d : b.HasTrack v 0 := by
      refine ⟨vol_valid.zero_mem, ?_⟩
      simp only [sub_zero]
      refine null.map (.of_forall fun _ h => ⟨iso_advance h.1 (mapsTo_univ ..), ?_, h.2.2⟩)
      simpa only [abs_zero, zero_mul, Real.exp_zero, mul_one] using! Cusp.tape_shift h.2.1 n
    obtain ⟨o, g, a, m, _⟩ := ex.limit (play n) d
    obtain rfl := g.zero a
    have i := m.slab _ _ b.c.P
    simp only [sub_zero] at i
    exact ⟨i.map (e.mono fun e _ h => by rw [← e.2]; exact Iso_eval h.2.1.1 e.1 _),
      i.map (e.mono fun e _ h => by rw [← e.2]; exact cube_apply h.2.1.2 e.1),
      i.map (e.mono fun e _ h => by rw [← e.2]; exact Iso_eval h.2.2 e.1 _)⟩

  have high : z.strand ≲g[strings (bar θ 670) univ] 1 := by
    refine (level_g.mp (play 0).level).2.congr (.of_forall ?_)
    intro _
    change Strand.roll _ 0 z.strand = _
    apply Strand.ext <;> funext t <;> simp [advance]
  obtain ⟨u, q, y⟩ := strings_g.mp high
  have l : bar θ 645 < bar θ 670 := by upar at b.valid.tower
  exact strings_g.mpr ⟨via_points (x := z.u.uncurry) u l (fun r => (point _ _).1),
    via_points q l (fun t => (point t 0).2.1),
    via_points (x := z.y.uncurry) y l (fun r => (point _ _).2.2)⟩

end

section
variable [UIdx]
abbrev dc (x : Trial p) (h : ℝ) := h⁻¹ • (x.ctrl - b.A.ctrl)
abbrev dv (x : Trial p) (h : ℝ) := h⁻¹ • (x.v - b.A.v)
end

structure Shrinks (x : Hy (Trial p)) (h : Hy ℝ) : Prop where
  ctrl : b.dc x h ≺₀g[ofNorm] 1
  v : b.dv x h ≺₀g[Iso (bar θ 100) univ] 1
  hor : b.hor x h ≺₀g[b.level 645] 1

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma normalize {E : Type*} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
    {y : Hy E} {rel : Hy ℝ → Hy ℝ → Prop} [GRel rel .base] (v : g.Valid)
    (step : Step h) :
    GBound rel g (h⁻¹ • y) 1 ↔ GBound rel g y h := by
  rw [v.evValid.unscale step.ne]
  simp only [mul_one]

lemma shrinks_macro (f : b.Flare x h) (big : 1 ≲ h) : b.Shrinks x h := by
  have i : x.mute - b.A.mute ≺₀g[listenGauge] h := by
    simpa only [sub_sub_sub_cancel_right] using
      (distance_valid.evValid.sub (b.close f.hears) (b.close b.heard)).trans_base big
  have hor : b.O x - b.O b.A ≺₀g[b.level 790] h := by
    simpa only [sub_sub_sub_cancel_right] using
      (level_valid.evValid.sub (b.O_close f.hears) (b.O_close b.heard)).trans_base big
  exact ⟨(normalize ofNorm_valid f.step).mpr (distance_g.mp i).1,
    (normalize Iso_valid f.step).mpr
      ((distance_g.mp i).2.1.iso_of_le (by upar at b.valid.tower)),
    (normalize level_valid f.step).mpr (down hor (by upar at b.valid.tower))⟩

lemma finish [StateAPI] [LawAPI] (w : b.West) (ex : b.Extraction) (f : b.Flare x h)
    (pure : h ≺₀ 1 → b.Shrinks x h) :
    x - b.A ≺₀g[readGauge] h := by
  have s : b.Shrinks x h :=
    (em (1 ≲ h)).elim (b.shrinks_macro f) (fun t => pure ((show h ≺ 1 from t).little))
  have dc := (normalize ofNorm_valid f.step).mp s.ctrl
  have v := (normalize Iso_valid f.step).mp s.v
  have o := (normalize level_valid f.step).mp s.hor
  have mix : (b.mix x h).drive ≺₀g[b.c.loud] 1 :=
    (normalize vol_valid f.step).mpr (b.c.drive_sub b.test.near b.test.good
      (x := x) (y := b.A) (gbound_ofNorm_iff.mp dc))
  have i := b.vanish ex (w.mix f (down s.hor (by upar at b.valid.tower)))
    (mix.map (.of_forall fun _ g => ⟨Iso_of_le g.1 (by upar at b.valid.tower), g.2⟩))
  exact distance_g.mpr ⟨dc, v, (level_g.mp o).2, (normalize strings_valid f.step).mp i⟩

/-! ## The pure step: horizontal limit and interface to east and meters -/

abbrev inputSlope [UIdx] (x : Trial p) (h : ℝ) := h⁻¹ • (x.input b.w - b.A.input b.w)
abbrev cable (p : Press θ) := wiring p p.desk.recipe

/-- A horizontal test and its limit in the west and control variables. -/
structure Trace (x : Hy (Trial p)) (h : Hy ℝ) (a : Ctrl p) (o : Orbit θ) : Prop
    extends b.Flare x h, b.Etched o where
  tiny : h ≺₀ 1
  looped : Repeats p.base.P o
  drive : o.drive = Drive.loop (cable p a).1
  ctrl : b.dc x h - a ≺₀g[ofNorm] 1
  wires : b.inputSlope x h - cable p a ≺₀g[b.c.gauge] 1
  mem : b.c.gauge.mem (cable p a)
  slope : b.hor x h - o ≺₀g[b.level 650] 1

lemma Trace.loop [StateAPI] [LawAPI] {b : Lap p} {a} (t : b.Trace x h a o) :
    p.base.Loop (cable p a).1 o.song := by
  have d : o.song.drive = _ := t.drive
  refine ⟨d, Song.ext ?_ (Body.ext ?_ ?_), t.toEtched.plays⟩
  · rw [Song.drive_shift, d, Drive.shift_loop]
  · exact funext (t.looped.u.int_mul 1)
  · exact funext (t.looped.q.int_mul 1)

lemma inputSlope_eq [UIdx] (x : Trial p) (h : ℝ) :
    b.inputSlope x h = wiring p (p.series b.w.1) (b.dc x h) := by
  rw [inputSlope, Trial.input_sub, dc, map_smul]

lemma loop_input {y : Hy Entry} {rel : Hy ℝ → Hy ℝ → Prop} [GRel rel .base]
    (k : ℕ) (hy : GBound rel b.c.gauge y 1) :
    GBound rel (b.B.vol k univ) (Drive.loop y.1) 1 :=
  vol_g.mpr ⟨Iso_valid.evValid.zero, b.c.ink_pages (b.c.gauge_g.mp hy).1,
    ofNorm_valid.evValid.zero⟩

lemma hor_drive [UIdx] (x : Trial p) (h : ℝ) :
    (b.hor x h).drive = Drive.loop (b.inputSlope x h).1 := by
  rw [hor, map_smul, map_sub]
  change _ = Drive.loop (h⁻¹ • _)
  rw [map_smul]
  exact congrArg (h⁻¹ • ·) (Drive.ext (sub_self (0 : Field)) rfl (sub_self (p.feed b.w.1 b.w.2).rates))

lemma hor_repeats (hx : b.hears x) (h : Hy ℝ) :
    Ev (Repeats p.base.P (b.hor x h)) := by
  filter_upwards [hx.charts, b.heard.charts] with _ c r
  exact ⟨fun _ => congrArg (h⁻¹ • ·) (c.looped.u.sub r.looped.u _),
    fun _ => congrArg (h⁻¹ • ·) (c.looped.q.sub r.looped.q _),
    fun _ => congrArg (h⁻¹ • ·) (c.looped.y.sub r.looped.y _)⟩

lemma trace (w : b.West) (ex : b.Extraction) (f : b.Flare x h) (tiny : h ≺₀ 1) :
    ∃ a o, b.Trace x h a o := by
  have dc : b.dc x h ≲g[ofNorm] 1 :=
    (normalize ofNorm_valid f.step).mpr (distance_g.mp f.low).1
  obtain ⟨R, _, mem⟩ := ofNorm_valid.evValid.bound_one.mp dc
  obtain ⟨a, _, n⟩ := (isCompact_closedBall (0 : Ctrl p) R).exists_near
    (x := b.dc x h) (mem.mono (fun i => Metric.mem_closedBall.mpr
      ((dist_zero_right _).trans_le i)))
  have na := near_little.mp n
  have ly : b.inputSlope x h - cable p a ≺₀g[b.c.gauge] 1 := by
    simp only [inputSlope_eq]
    exact b.c.wiring_tend b.test.near na
  have t : cable p a ≲g[b.c.gauge] 1 := by
    have m : b.inputSlope x h ≲g[b.c.gauge] 1 := by
      simp only [inputSlope_eq]
      exact b.c.wiring_bound b.test.near (gbound_ofNorm_iff.mp dc)
    simpa only [sub_sub_cancel] using b.c.gauge_valid.evValid.sub m ly.bound
  have load : b.HasTrack (b.hor x h) (Drive.loop (cable p a).1) :=
    ⟨(b.loop_input _ t).mem.exists.choose_spec,
     (b.loop_input _ ly).congr (.of_forall (by
       intro; rw [b.hor_drive, ← map_sub]; rfl))⟩
  obtain ⟨o, e, d, _, s⟩ := ex.limit (w.hor f tiny) load
  obtain ⟨period, slope⟩ := s (b.hor_repeats f.hears h)
  exact ⟨a, o, f, e, tiny, period, d,
    gbound_ofNorm_iff.mpr (Budget.little_base.mpr na), ly, t.mem.exists.choose_spec, slope⟩

/-- Precisely what we need now for stability. -/
def Fade : Prop :=
  ∀ ⦃x : Hy (Trial p)⦄ ⦃h : Hy ℝ⦄ ⦃a o⦄,
    b.Trace x h a o → a = 0 ∧ b.dv x h ≺₀g[Iso (bar θ 100) univ] 1

theorem stability [LawAPI] [StateAPI] (w : b.West) (ex : b.Extraction)
    (fade : b.Fade) (hx : b.hears x) (cr : Ev (x.kick.Cropped b.d))
    (lip : Ev (∃ C ≥ 0, x.Smooth b.w b.l b.d C)) :
    x - b.A ≲g[readGauge] b.cost + b.score x := by
  refine b.accuracy hx cr lip fun h f => b.finish w ex f fun tiny => ?_
  obtain ⟨a, o, t⟩ := b.trace w ex f tiny
  obtain ⟨rfl, v⟩ := fade t
  obtain rfl := t.toEtched.zero (by rw [t.drive, map_zero]; exact map_zero _)
  exact ⟨by simpa only [sub_zero] using t.ctrl, v, by
    simpa only [sub_zero] using down t.slope (show bar θ 645 ≤ _ by upar at b.valid.tower)⟩

end Lap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker
