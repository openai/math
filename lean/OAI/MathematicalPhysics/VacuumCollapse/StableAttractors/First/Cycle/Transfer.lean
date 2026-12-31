module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleLast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Cruise
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.PersistAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Slow-cycle transfer

V C8.4 (+ seam escape). Flow geometry, poles and averages in a period.
The scene need only resemble our analytic cycle optically: we assume
dual comparison on any centered twin. Use this at each center with the
twin at the frozen clock label (`frozen`).

* `Reel` packages these comparisons: in particular a `Cruise`, so
  we have horizons. Moreover, for any rate profile we have a
  compatible drift by `build_drift`. Thus transfer exterior growth
  and frequency by the `vary` lemmas.
* A `Reel` yields a `Pairing`: the actual north and south pole orbits.
  For the hyperbolicity comparisons we use only the frozen pole data;
  for persistent global north-south dynamics we also use the
  comparison at time zero (the seam).
* Transfer interior growth: first at poles via compatible drift,
  then globalize using north-south.
* Transfer lines and average rates by accumulating one-beat tests;
  hence a mark with the desired windows.
* Persist escape at the seam; obtain clearance for the cap; assemble.
-/

open Set Cyl Filter

local macro "room" : tactic => `(tactic| (have := Cut.hM; norm_cast <;> omega))

/-- For any rate profile build a time primitive with prescribed drift.
Squares with both time orientations since the clock is even. -/
theorem build_drift {n : ℋ ℕ} (hn : Large n) (s : Side) {S : ℝ → ℝ} {m : ℝ}
    (hf : HasMean S m) :
    ∃ F : ℋ (ℝ → ℝ), Ev (DriftMean m F) ∧
      ∀ t : ℋ ℝ, DriftFreeze F (dialTime s t) (S (frozen n t)) := by
  refine ⟨ramp S n, ?_, ?_⟩
  · evt [hn.eventually (eventually_gt_atTop 0)] with pos
    exact DriftMean.of_shift (hf.continuous_ramp n) (duration_pos pos) (hf.shift pos)
  · intro t u d hu
    have h : Cv (hand n (dialTime s t)) (frozen n t) := by
      cases s
      · exact hand_cv n t
      · simpa only [dialTime, hand_even] using hand_cv n t
    exact hf.freeze hn h hu

/-! ## From local stops to pole orbits and growth bounds -/
variable {f : Solve.Panel → Frame}

section Travel

variable [Cut] [First.Trial]

/-- Comparisons with a given Dock at every center. -/
structure Reel (D : Dock f) (u : X 4) (n : ℋ ℕ) (g : ℋ Pair)
    (c : ℋ (Side → Corr)) : Prop where
  large : Large n
  mem : u ∈ cube
  scene : Ev (Scene g c (duration n))
  cmp (t : ℋ ℝ) : DualCmp g c t (toPair (f (u, frozen n t)).g)

variable {D : Dock f} {u : X 4} {n : ℋ ℕ} {g : ℋ Pair} {c : ℋ (Side → Corr)}
variable {t : ℋ ℝ}

namespace Reel
variable (r : Reel D u n g c)
include r

theorem dial (t : ℋ ℝ) :
    let y := frozen n t
    Dialed (f (u, y)) (D.κ y) (D.μ y) (D.north (u, y)) (D.south (u, y)) (y = 0) count :=
  D.geo _ ⟨r.mem, frozen_mem ..⟩

theorem stop (t : ℋ ℝ) :
    Stop g c t (toPair (f (u, frozen n t)).g) (D.κ (frozen n t)) :=
  ⟨(r.dial t).crest, (r.cmp t).left, (r.cmp t).right⟩

theorem cruise : Cruise g c (duration n) where
  scene := r.scene
  pos := by
    evt [r.large.eventually (eventually_gt_atTop 0)] with pos
    exact duration_pos pos
  stop t := ⟨_, _, r.stop t⟩

theorem freeze (t : ℋ ℝ) (s : Side) :
    let g₀ := toPair (f (u, frozen n t)).g
    HorFreeze s (g s) (rims g s) (dialTime s t) (g₀ s) 1 (rims g₀ s) :=
  r.cruise.horFreeze (r.stop t) s

theorem extGrowth :
    Ev (HorGrowth .outer (g .outer) (rims g .outer) (0.0000001 * k / Cut.M)) := by
  obtain ⟨F, e, fr⟩ := build_drift r.large .outer
    ((D.meanκ.const_mul 0.0000001).div_const Cut.M)
  refine HorGrowth.vary F e (r.cruise.cycle .outer) ?_
  exact fun t => ⟨_, ⟨_, center_cv .outer t⟩, _, _, _, r.freeze (-t) .outer, _,
    fr (-t), (r.dial (-t)).crest.growth⟩

theorem extFreq : Ev (Freq (g .outer) (tube 1) (0.004 * k) (0.01 * k)) := by
  obtain ⟨F, e, fr⟩ := build_drift r.large .outer (D.meanκ.const_mul 0.004)
  obtain ⟨G, e', fr'⟩ := build_drift r.large .outer (D.meanκ.const_mul 0.01)
  refine Freq.vary F G e e' ?_
  exact fun t => ⟨_, ⟨_, center_cv .outer t⟩, _, _, _, (r.cmp (-t)).right.toRayCmp,
    fr (-t), fr' (-t), (r.dial (-t)).crest.freq⟩

end Reel

omit [Cut] [First.Trial] in
theorem pole_ref {P : Orbit} {a : X 3} (h : ∀ t, P.ang t = a) :
    RefPole (fun _ => a) t P := by
  intros u u₀ _
  rw [h]
  exact cv_const

/-- Actual pole orbits tracking the frozen axes. -/
structure Pairing (g : ℋ Pair) (L : ℋ ℝ) (N S : ℋ Orbit) : Prop where
  ns : Ev (NorthSouth (g .inner) L (rims g .inner) N S)
  refN {t : ℋ ℝ} {P : Orbit} : (∀ v, P.ang v = X.cons 1 0) → RefPole N.ang t P
  refS {t : ℋ ℝ} {P : Orbit} : (∀ v, P.ang v = X.cons (-1) 0) → RefPole S.ang t P

theorem Reel.pairing (r : Reel D u n g c) :
    ∃ N S, Pairing g (duration n) N S := by
  obtain ⟨N, S, h, e⟩ := persist_poles (r.cruise.cycle .inner)
    (fun _ => X.cons 1 0) (fun _ => X.cons (-1) 0)
    (by
      evt []
      intro _
      constructor <;>
        rw [mem_shell, ← sq_eq_sq₀ (len_nonneg _) zero_le_one, X.len_sq_cons] <;> norm_num)
    (by evt []; exact ⟨fun _ => rfl, fun _ => rfl⟩)
    (by
      intro t
      obtain ⟨_, _, p, _⟩ := (r.dial t).poles
      exact ⟨t, _, center_cv .inner t, _, _, _, r.freeze t .inner,
        _, _, p.hyper, pole_ref p.axisN, pole_ref p.axisS⟩)
    (by
      obtain ⟨_, _, p, a⟩ := (r.dial 0).poles
      exact ⟨_, _, _, r.freeze 0 .inner,
        _, _, (a (frozen_zero n)).1, pole_ref p.axisN, pole_ref p.axisS⟩)
  refine ⟨N, S, h, ?_, ?_⟩
  · intro _ _ a t u _
    rw [a]
    simpa using (e t).1.add_const (X.cons 1 0)
  · intro _ _ a t u _
    rw [a]
    simpa using (e t).2.add_const (X.cons (-1) 0)

variable {N S : ℋ Orbit}

namespace Pairing
section
variable {L : ℋ ℝ} (p : Pairing g L N S)
omit [Cut] [First.Trial]
include p

theorem onN : Ev (IsOrbit (g .inner) L N ∧ N.On .inner (rims g .inner)) := by
  evt [p.ns] with h
  exact ⟨h.north, h.liftN⟩

theorem onS : Ev (IsOrbit (g .inner) L S ∧ S.On .inner (rims g .inner)) := by
  evt [p.ns] with h
  exact ⟨h.south, h.liftS⟩

end

variable (p : Pairing g (duration n) N S) (r : Reel D u n g c)
include p r

theorem lines : ∃ W : ℋ Lines, Ev (HasLines (g .inner) (duration n) (rims g .inner) N W) := by
  refine persist_lines (r.cruise.cycle .inner) p.onN ?_
  intro t
  obtain ⟨_, _, s, _⟩ := (r.dial t).poles
  obtain ⟨_, a⟩ := s.lines
  exact ⟨t, _, center_cv .inner t, _, _, _, r.freeze t .inner,
    _, s.hyper.north, s.hyper.liftN, p.refN s.axisN, _, _, a⟩

theorem growth : Ev (HorGrowth .inner (g .inner) (rims g .inner) (2 * (alpha * k))) := by
  obtain ⟨F, e, fr⟩ := build_drift r.large .inner (D.meanμ.const_mul 2)
  have cy := r.cruise.cycle .inner
  have hN := PoleGrowth.vary F e cy p.onN (by
    intro t
    obtain ⟨_, _, s, _⟩ := (r.dial t).poles
    exact ⟨t, ⟨_, center_cv .inner t⟩, _, _, _, r.freeze t .inner,
      _, fr t, _, p.refN s.axisN, s.growthN⟩)
  have hS := PoleGrowth.vary F e cy p.onS (by
    intro t
    obtain ⟨_, _, s, _⟩ := (r.dial t).poles
    exact ⟨t, ⟨_, center_cv .inner t⟩, _, _, _, r.freeze t .inner,
      _, fr t, _, p.refS s.axisS, s.growthS⟩)
  evt [cy, p.ns, hN, hS] with c ns gn gs
  exact ns.growth c gn gs

/-!
## Pole data averages

Additive increments: red (log-frequency loss) at both poles,
log-stretch along both lines and spin at the north pole. One-beat
increments converge to the corresponding frozen rates times the
beat. Thus mean rates converge to the means in our Dock.
-/

omit p r [Cut] [First.Trial] in
theorem next_beat (t : ℋ ℝ) : Cv (t + beat - t) beat := by simp

theorem south_mean : Cv S.κ (target u 0 + 0.01 * target u 0 ^ 2) := by
  refine Cv.congr_ev ((D.meanS u).average r.large (red (g .inner) S) ?_ ?_) ?_
  · evt [p.ns] with h
    exact h.south.red_add
  · intro t
    obtain ⟨_, _, s, _⟩ := (r.dial t).poles
    have z := HorFreeze.red_cv (r.cruise.cycle .inner) p.onS (r.freeze t .inner)
      ⟨s.hyper.south, s.hyper.liftS⟩ (p.refS s.axisS) (center_cv .inner t) (next_beat t)
    rwa [s.redS, sub_zero] at z
  evt [p.ns, r.cruise.pos] with h pos
  simpa using (div_eq_iff pos.ne').mpr (h.south.red_period 0)

theorem mean {W : ℋ Lines}
    (l : Ev (HasLines (g .inner) (duration n) (rims g .inner) N W)) :
    Cv (meanRates (g .inner) (duration n) (rims g .inner) N W) (target u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine Cv.congr_ev ((D.meanN u i).average r.large
    (fun t v => Cyl.step (g .inner) (rims g .inner) N W t v i) ?_ ?_) ?_
  · evt [l, r.cruise.cycle .inner, p.onN] with hl cy h
    exact fun a b d => congrFun (hl.step_add cy h.1 h.2 a b d) i
  · intro t
    obtain ⟨_, _, s, _⟩ := (r.dial t).poles
    obtain ⟨_, ax⟩ := s.lines
    have z := HorFreeze.step_cv (r.cruise.cycle .inner) p.onN (r.freeze t .inner)
      ⟨s.hyper.north, s.hyper.liftN⟩ (p.refN s.axisN)
      ax ((r.cmp t).spin _ s.hyper.north ax.focused s.neg)
      l (center_cv .inner t) (next_beat t)
    rw [s.redN, s.spin, sub_zero] at z
    have zi := tendsto_pi_nhds.mp z i
    fin_cases i <;> exact zi
  evt []; rw [div_eq_inv_mul]; rfl

end Pairing

/-! ## Marking -/

-- Convergence to the desired means ensures the numerical windows.

theorem Dock.accept (D : Dock f) (hu : u ∈ cube) {v : ℋ Rates} {s : ℋ ℝ}
    (hv : Cv v (target u)) (hs : Cv s (target u 0 + 0.01 * target u 0 ^ 2)) :
    Ev (Accepted alpha k v ∧ s ∈ Ioo (v.κ + 0.002 * v.κ ^ 2) (v.κ + 0.02 * v.κ ^ 2)) := by
  have m : ‖u‖ < 2 := lt_of_le_of_lt hu one_lt_two
  refine Ev.and_iff.mpr ⟨?_, ?_⟩
  · have h := (hv.sub_const center).const_smul delta⁻¹
    rw [target, add_sub_cancel_left, inv_smul_smul₀ delta_pos.ne'] at h
    evt [h.norm.eventually (ge_mem_nhds m)] with hn
    have a := D.accepts _ hn
    rwa [target, smul_inv_smul₀ delta_pos.ne', add_sub_cancel] at a
  have hp : 0 < target u 0 ^ 2 := pow_pos (D.accepts u m.le).rates.pos 2
  have c := tendsto_pi_nhds.mp hv 0
  exact Ev.and_iff.mpr
    ⟨(c.add ((c.pow 2).const_mul 0.002)).eventually_lt hs
      (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) hp) _),
     hs.eventually_lt (c.add ((c.pow 2).const_mul 0.02))
      (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) hp) _)⟩

/-- The transferred lines give a mark once the mean rates are
ordered. At this point we have enough to pack a `StationOpt`. -/
theorem Pairing.mark {W : ℋ Lines}
    (p : Pairing g (duration n) N S) (r : Reel D u n g c)
    (l : Ev (HasLines (g .inner) (duration n) (rims g .inner) N W)) :
    Ev (∃ m, StationOpt Cut.M alpha (duration n) g (rims g) m ∧
      m.v = meanRates (g .inner) (duration n) (rims g .inner) N W ∧
      |m.v.s - (J + 1/2)| < 0.1 ∧
      ∀ t, Ray.dir (m.orbit.p t) = Ray.dir (N.p t)) := by
  have acc := D.accept r.mem (p.mean r l) (p.south_mean r)
  have z := r.cruise
  evt [l, acc, z.scene, sides z.cycle, sides z.horizons, z.flat, p.ns,
      p.growth r, r.extFreq, r.extGrowth, z.reach, sides z.cert]
    with lines both d cy hor fl ns gr fq grow reach cert
  obtain ⟨a, s⟩ := both
  obtain ⟨m, mk, eq, north, ref⟩ := lines.mark (cy .inner) ns a.ord
  rw [← eq] at a s
  refine ⟨m, ?_, eq, by simpa [k] using a.band, ref⟩
  refine ⟨(cy .inner).pos, d.good.of_le (by room), d.periodic,
    fun s => (hor s).1, fun s => (cy s).horPeriodic, fl, mk, a.rates, ⟨_, north, s⟩,
    ?_, ?_, ?_, reach, fun s => (hor s).2, cert⟩
  · apply gr.mono
    rw [mul_left_comm, mul_comm 5, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [a.range.1, k_pos]) D.αpos.le
  · exact fq.mono (by linarith only [a.range.2, k_pos]) (by linarith only [a.range.1, k_pos])
  · exact grow.mono (div_le_div_of_nonneg_right (by linarith only [a.range.1, k_pos])
      (by positivity))

/-- The north pole escape persists once we know both horizons are attractors. -/
theorem Pairing.escape (p : Pairing g (duration n) N S) (r : Reel D u n g c)
    (b : Ev (BiAttractor g (rims g))) :
    Ev (Passage.Escape count g (rims g) N.p) := by
  obtain ⟨_, _, s, hseam⟩ := (r.dial 0).poles
  have cv := HorFreeze.dir_cv (r.cruise.cycle .inner) p.onN (r.freeze 0 .inner)
    ⟨s.hyper.north, s.hyper.liftN⟩ (p.refN s.axisN) (center_cv .inner 0)
  refine Passage.Escape.transfer
    (hseam (frozen_zero n)).2 (r.dial 0).crest.toSteady.bi s.hyper.north.sol s.hyper.liftN
    b ?_ ?_ c (fun s => (r.cruise.freezes s).of_le (Nat.zero_le _)) ?_
    0 cv (r.cmp 0).left (r.cmp 0).right (Or.inl rfl)
  · evt [p.ns] with h; exact h.north.sol
  · evt [p.ns] with h; exact h.liftN
  · evt [r.scene, r.cruise.pos] with d pos
    exact fun s => ⟨_, pos, d.corr_periodic s⟩

/-! ## Cap clearance -/

theorem Reel.raised (r : Reel D u n g c) {a : ℝ}
    (ha : ∀ y ∈ Icc (0:ℝ) 1, a ≤ D.μ y) : Ev (Raised g a) := by
  unfold Raised
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨z, hz, cv⟩ := exists_cv_mem (isCompact_shell 3) (x := x.tail) hx
  have lim := ((r.cruise.trace (r.stop (-x 0)) .outer).pos
    (center_cv .outer (x 0)) cv (ne_zero_of_mem_shell hz)).val
  simp only [X.cons_tail] at lim
  refine lim.eventually (lt_mem_nhds ?_)
  exact lt_of_le_of_lt (add_le_add (le_refl _) (ha _ (frozen_mem ..)))
    ((r.dial (-x 0)).raised _ (by rw [rad_cons]; exact hz))

/-- The second horizon is raised above 0.25 + 2d, with d small and
positive depending only on the Dock. On the side facing the interior,
even crossing slightly to the other side (gap > -d), we're still
in the interior tube to radius `1.25 - d` and so can avoid a cap. -/
theorem Dock.clearance (D : Dock f) :
    ∃ e ∈ Ioo (0.96 : ℝ) Red.lip,
      ∀ {u : X 4} {n : ℋ ℕ} {g : ℋ Pair} {c : ℋ (Side → Corr)}, Reel D u n g c →
        Ev (∃ d > (0:ℝ), ∀ x ∈ tube 1,
          -d < gap (rims g .outer) x → pun .outer x ∉ Red.cone e) := by
  obtain ⟨y, _, my⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) D.meanμ.cont.continuousOn
  obtain ⟨d, hd, dm⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ)<0.2) (half_pos (D.pos y)))
  obtain ⟨small, md⟩ := lt_min_iff.mp dm
  have lo : ∀ z ∈ Icc (0:ℝ) 1, 2*d ≤ D.μ z :=
    fun _ hz => le_trans (by linarith only [md]) (my hz)
  have t : 1.25 - d ∈ Ico (1:ℝ) 1.5 := by constructor <;> linarith only [hd, small]
  have s : sill (1.25 - d) < Red.lip := by
    rw [show Red.lip = sill 1.25 by norm_num [Red.lip, sill]]
    exact sill_strict' t ⟨by norm_num, by norm_num⟩ (sub_lt_self _ hd)
  have nn : 0.96 < Red.lip := by
    rw [Red.lip, lt_inv_comm₀ (by norm_num) (by positivity),
        Real.sqrt_lt (by positivity) (by positivity)]
    norm_num
  obtain ⟨e, above, below⟩ := exists_between (max_lt nn s)
  obtain ⟨n, high⟩ := max_lt_iff.mp above
  refine ⟨e, ⟨n, below⟩, ?_⟩
  intro _ _ _ _ r
  evt [r.raised lo, r.cruise.horizons .outer] with a h
  refine ⟨d, hd, fun x hx gap => ?_⟩
  unfold Cyl.gap at gap
  have pos : 0 < rad x := by linarith only [gap, small, (h.1.range x (mem_univ _)).1]
  have m : pun .outer x ∈ pun .inner '' tube (1.25 - d) := by
    refine ⟨_, ?_, pun_cross .outer (tube_subset_chart hx) pos⟩
    rw [tube_mem, rad_cross ⟨pos, tube_subset_chart hx⟩]
    rw [h.1.radial x] at gap
    linarith only [gap, a (X.cons (x 0) (ang x.tail))
      (by rw [rad_cons, len_ang (len_pos.mp pos)])]
  rw [pun_tube' t] at m
  exact not_le.mpr (m.2.trans_lt (mul_lt_mul_of_pos_right high (len_pos.mpr m.1)))

end Travel

/-- Comparisons around long cycles yield the full output geometry. -/
public theorem Dock.transfer [cut : Cut] [Trial] (D : Dock f) :
    ∃ e ∈ Set.Ioo (0.96:ℝ) Red.lip,
    ∀ b p : ℋ ℕ, Large b → Large p →
    ∀ (w : ℋ Cell) (g : ℋ Pair) (c : ℋ (Side → Corr))
        (u : ℋ (X 4)) (u₀ : X 4),
      u₀ ∈ cube → Cv u u₀ →
      Melt f u₀ (p + 1) w →
      Ev (Scene g c (@period (last b p))) →
      (∀ t g₀, Twin w t g₀ → DualCmp g c t g₀) →
      Ev (∃ h' m, @Visit cut (last b p) g h' m u w e) := by
  obtain ⟨e, he, cap⟩ := D.clearance
  refine ⟨e, he, ?_⟩
  intro b p hb hp w g c u u₀ hm hu melt scene cmp
  have large : Large (p+1) := tendsto_atTop_mono (fun _ => Nat.le_succ _) hp
  have r : Reel D u₀ (p+1) g c :=
    ⟨large, hm, scene, fun t => cmp _ _ (melt t).twin⟩

  -- Brightness from the melting hypothesis.
  have cb : Cv ((@bank (last b p))⁻¹) 0 :=
    Tendsto.inv_tendsto_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hb))
  have bright := r.cruise.bright (Red.bright w) _ cb
    (fun t => ⟨_, _, r.stop t, (r.dial t).bright, (melt t).bright⟩)

  -- Pole means close to the current target.
  obtain ⟨_, _, pair⟩ := r.pairing
  obtain ⟨_, lines⟩ := pair.lines r
  have cu : Cv (target u) (target u₀) := cv_const.add (cv_const.smul hu)
  have dif := ((pair.mean r lines).sub cu).norm
  rw [sub_self, norm_zero] at dif
  have close := dif.eventually (gt_mem_nhds (div_pos delta_pos (by norm_num : (0:ℝ)<100)))

  -- Marking also gives both attractors, hence we can use the
  -- conditional results on cones and escape.
  evt [pair.mark r lines, Ev.imp_iff.mpr r.cruise.cones, Ev.imp_iff.mpr (pair.escape r),
      close, cap r, bright]
    with mark cones escape cl ca br
  obtain ⟨m, opt, eq, band, ref⟩ := mark
  rw [← eq] at cl
  have bi : BiAttractor g (rims g) :=
    ⟨opt.good.of_le (by room),
     ⟨_, opt.pos, fun s => ⟨opt.periodic s, opt.horPeriodic s⟩⟩,
     fun s => opt.attractor (by room) D.αpos D.αsmall s (by omega)⟩
  refine ⟨_, m, @Visit.mk cut (last b p) _ _ _ _ _ _ opt bi (cones bi) ?_ band cl ca br⟩
  -- Same escape for the marked ray: its direction is unchanged.
  obtain ⟨t, _, _, _, arc, travels⟩ := escape bi
  exact ⟨_, _, _, _, { arc with start := arc.start.trans (ref t).symm }, travels⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
