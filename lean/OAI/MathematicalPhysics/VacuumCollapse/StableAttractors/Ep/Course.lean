module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcTapeDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorContinue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorReference
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroSurvey
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysScanner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCourse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthOuterResult
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Seed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Tether
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Weather
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Local attraction: Course on a continued pad

Supply each geometric input of `Sixth.Course` for the same periodic
candidate (after solving the interior and continuing). Then Stow.
Extraction in Sixth.Result. Road map:

* `install`: pack the Epoch-usual results through Outer and exterior
  continuation (see `Base`; in particular, how we'll access the
  station, metric comparisons, and the ray scanner).
* `Base.nominal`: `Spot` — scaled comparison in a tube about a
  nominal marked ray, using here the ray of the installed station and
  clearance radius `H^(-0.02)`. We have high metric jet approximation
  and thus small defect directly, letting us construct the new marked ray.
* Clock, scale normalization and comparison (Course.1); even after
  continuation, scale is *exactly* that prescribed by the pad in
  the interior. We never actually change coordinates by the clock
  factor; it's carried in the estimates.
* `Base.dense`: metric jet comparison for curvature tests away from
  ruling lines, even with the high frequency beams.
* `Base.freq`: interior frequency window from scanning. In particular,
  account for the time lost to turns independently of the window
  constant, as in Course.2.
* `Base.echoes`: transfer outer horizon and geometry via corrected
  ray comparison.
* `Base.through`: enough of the exterior for Stow, by the horizon
  position estimate.
* `Base.seed`: all Course inputs to Stow.
* `stowed`: Stow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Course

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic
open Set Filter Topology

open Cyl Cyl.Stow
open Fourth (Margin Isolated)
open ER (tensor)
open scoped Accelerate FastAdditive

/-! ## Get the candidate -/

/-- Alongside Ladder, ask for the installed reference, continuation,
macro geometry and ray-scanner conclusions. -/
structure Base [Epoch] (pad : ℋ PadX) (c : ℋ Candidate) : Prop extends EX.Reference where
  ladder : Ladder
  refRate : flatStation.v.κ = κ
  sameRate : Ev (station.v = rates)
  sameHor : Ev (station.H .inner = flatStation.H .inner)
  sameSlots : Ev (station.slots = flatStation.slots)
  markers : MarkersX

  start : ReadyX pad
  extra : (workV 20).Band 0 1 (-0.5 * b) (pad.g - gStar)
  continuation : ContinuedX pad c
  scan : Scan.Scanner
  scanRates : Scan.Rates
  world : Wedges
  axis : AxisTube
  climate : Fill.Climate
  spacing : Kit.Spacing

  -- Spacetime clearance and exact host off the lines.
  isolate {δ : ℋ ℝ} : Margin δ → Isolated Region.interior δ K
  forecast {δ : ℋ ℝ} : Margin δ → ∀ x : ℋ (X 4), Ev (Region.interior.safeAt δ x) →
    Fill.LocalForecast Region.interior x

theorem install : Usually (∃ pad c, Base pad c) := by
  generic[32] e =>
    obtain ⟨pad, start, extra⟩ := demand% outer
    obtain ⟨c, h⟩ := (demand% continueX) pad start
    have weather := (demand% Fill.localForecast) Region.interior
    refine ⟨pad, c, demand% EX.reference, demand% ladder, demand% rates_κ, demand% station_rates,
      demand% station_horizon, demand% station_slots, demand% markersX,
      start, extra, h, demand% Scan.scanner, demand% Scan.rates,
      demand% wedges, demand% axisTube, demand% Fill.climate, demand% Kit.spacing, ?_, weather _⟩
    exact fun m => (demand% Fourth.isolated) Region.interior _ m (fun x hx => (weather _ m x hx).zone)

/-! ## Basic comparisons -/

/-- Compare also after a low-budget change of negative exponent. -/
theorem low_transfer {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℋ (E → F)}
    {S : Scale} {b : ℝ} {k : ℕ∞} {x : ℋ E} {v : E → F} {y : E}
    (h : S.g.Sym k (f-g) x (fun _ => 1) (S.val ^ b))
    (hg : CvJet k g x v y) (hb : b < 0) :
    CvJet k f x v y := by
  have t : CvJet k (f-g) x (fun _ => 0) y := by
    refine ⟨h.uc, contDiffAt_const, fun w hw => ?_⟩
    rw [pds_zero]
    exact (Scale.Bd.of_dom (h.bound_one w hw)).cv_of_neg hb
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using t.add hg

namespace Base
open scoped Price VDom
variable [Epoch]
variable {pad : ℋ PadX} {c : ℋ Candidate} (h : Base pad c)

include h

theorem size : Size preM J κ := by
  have := h.ladder
  refine ⟨by price, by price, ⟨κ_pos, by price⟩, ?_⟩
  change |Ep.s - _| < _
  price only [s_close, Ladder.root_bounds]

/-- Even though the installed station is moving, the marked phase curve is fixed. -/
theorem same_mark : Ev (station.mark.z = flatStation.mark.z) := by
  evt [h.moving, h.sameSlots] with m slots
  funext t
  rw [m.tracks.ray t, h.flat.tracks.ray t]
  simp only [Station.frame, slots]

theorem facts : Ev (ContinueFacts pad c) := h.continuation.facts

theorem keep : 1000 ≤ keepX := by
  have := h.ladder
  unfold keepX
  price

theorem good : Ev (Good (4*preM) c.metric) := by
  evt [h.facts] with hc
  exact hc.good.of_le (by gcongr; decide)

theorem periodic : Ev (∀ s, Periodic (c.metric s) c.L) := by
  evt [h.facts] with hc
  intro s x
  exact congrArg ER.unpack (hc.pass.periodic s x)

theorem tile : Ev (Tiled c.L Δ) := by
  evt [h.facts] with hc
  have := B_pos
  have hb : (B.toNat : ℝ) = B := by exact_mod_cast (Int.toNat_of_nonneg this.le)
  exact ⟨B.toNat, by omega, by rw [hb]; exact hc.L⟩

theorem enough : (11 : ℕ∞) ≤ 4*preM := by
  have := h.size.Mbig
  exact_mod_cast (show 11 ≤ 4*preM by omega)

theorem smooth (s : Side) (n : ℕ∞) (hn : n ≤ 11) {x : ℋ (X 4)}
    (hx : Ev (x ∈ tube 1)) : Ev (CAt n (c.metric s) x) := by
  evt [h.good, hx] with hg hx
  exact (hg.good s x hx).1.lower (hn.trans h.enough)

omit h in
theorem in_tube {x : ℋ (X 4)} (hx : Ev (x ∈ work 20)) :
    Ev (x ∈ tube 1) :=
  hx.mono fun hx => hx.1

/-- Interior value convergence on the whole cylinder, at finite offsets from any tile. -/
theorem compare (k : ℋ ℤ) : Values (c.metric .inner) (k * Δ) (flatStation.G .inner) := by
  intro x y looks mem
  apply Cv.perturb_bd (K := H) (b := -0.01) (MetCmp.jet (h.met_tile .inner k) looks mem).val
    _ (by norm_num)
  apply Scale.Bd.of_le
  evt [h.facts, mem] with hc mem
  rw [← dist_eq_norm]
  exact hc.compare _ x mem

theorem core {x : ℋ (X 4)} (hx : Ev (x ∈ work 20)) :
    H.g.Sym 11 (c.metric .inner - tensor gStar) x (fun _ => 1) (H.val ^ (-0.30 : ℝ)) := by
  have := h.keep
  have hl := h.continuation.core.mono
    (show 11 ≤ keepX by omega) (show -(keepX : ℝ) ≤ -0.30 by price)
  exact (View.low_of.mp hl x hx).clm ER.unpackCLM

/-! ## The marked tube

The larger tube in `AxisTube` already has star comparison at
`H^(-0.3)`; we add the continuation error. -/

abbrev radius : ℋ ℝ := H.val ^ (-0.02 : ℝ)

omit h in
theorem small : Cv radius 0 :=
  (H.pow_mag _).bd.cv_of_neg (by norm_num)

theorem z_tile (k : ℋ ℤ) {t : ℋ ℝ} {u} (ht : Cv (t - k*Δ) u) :
    Cv (station.mark.z t) (flatStation.mark.z u) := by
  apply (ht.post (h.fixed.mark.deriv_z u).continuousAt).congr_ev
  evt [h.same_mark] with hsame
  rw [hsame]
  exact (h.fixed.mark.periodic_z.int_mul k).sub_eq t

/-- Metric jet control in the marked tube. -/
theorem mark_tube {t : ℋ ℝ} {y : ℋ (X 3)}
    (hy : Ev (dist y (station.mark.z t).1 ≤ radius)) :
    Ev (X.cons t y ∈ tube 1) ∧
    H.g.Sym 11 (c.metric .inner - station.G .inner) (X.cons t y)
      (fun _ => 1) (H.val ^ (-0.30 : ℝ)) := by
  let := h.axis
  let := h.ready
  have ha := AxisTube.regular (X.cons t y) (by
    refine Scale.Bd.mono (a := -0.02) ?_ (by norm_num)
    apply Scale.Bd.of_le
    evt [hy, h.moving] with hy hg
    rw [X.cons_zero, ← hg.mark_ray]
    change ‖X.cons t y - X.cons _ _‖ ≤ _
    rw [← X.cons_sub, X.norm_cons, sub_self, norm_zero, max_eq_right (norm_nonneg _), ← dist_eq_norm]
    exact hy)
  have hw : Ev (X.cons t y ∈ work 20) := by
    have : Ev (work 1 ⊆ work 20) := h.world.work_mono (Ev.all (by norm_num))
    evt [ha.work, this] with hm incl
    exact incl hm
  refine ⟨in_tube hw, ?_⟩
  have hstar : H.g.Sym 11 (tensor gStar - station.G .inner) (X.cons t y)
      (fun _ => 1) (H.val ^ (-0.30 : ℝ)) := by
    have hm : 11 ≤ ((root/7 : ℕ) : ℕ∞) := by
      have := h.ladder
      have hr : 100 ≤ root := by price
      exact_mod_cast show 11 ≤ root/7 by omega
    have hlow := (ha.close_star.lower hm).clm ER.unpackCLM
    exact ⟨hlow.uc, fun w hw _ => H_dom.mpr (hlow.bound w hw)⟩
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! (h.core hw).add hstar

/-- So we also get metric jet convergence. -/
theorem mark_jet (k : ℋ ℤ) {t : ℋ ℝ} {u} (ht : Cv (t - k*Δ) u) {y : ℋ (X 3)}
    (hy : Ev (dist y (station.mark.z t).1 ≤ radius)) :
    CvJet 11 (c.metric .inner) (X.cons t y) (flatStation.G .inner) (flatStation.mark.x u) := by
  obtain ⟨mem, sym⟩ := h.mark_tube hy
  have cy := tight_cv small hy (h.z_tile k ht).fst_nhds
  have hj := h.met_tile .inner k ht cy (mem.mono (fun h => tube_mem_cons.mp h))
  exact low_transfer sym hj (by norm_num)

omit h in
theorem radius_pos : Ev (0 < radius) := Ev.all (Real.rpow_pos_of_pos H.pos _)

/-- The station orbit has defect little-oh of the tube radius.
Indeed the orbit ODE is a smooth function of order-one metric tape
and phase data near the reference value. So apply it to two inputs
going to that value: there's a tape-sized change in the output. -/
theorem defect (t : ℋ ℝ) :
    Tether.Tighter radius (deriv station.mark.z t)
      (drive (c.metric .inner) flatStation.v.κ t (station.mark.z t)) := by
  obtain ⟨k, u, ht⟩ := cv_echo t Δ_pos
  have hy : Ev (dist (station.mark.z t).1 (station.mark.z t).1 ≤ radius) :=
    radius_pos.mono fun h => by rw [dist_self]; exact h.le
  have jg := h.mark_jet k ht hy
  obtain ⟨mem, sym⟩ := h.mark_tube hy
  have hg₀ := h.fixed.good.good .inner _ (show flatStation.mark.x u ∈ tube 1 from
    (tube_mem.mp (h.fixed.mark.mem u)).trans (by norm_num))
  let x : ℋ (X 4) := station.mark.x t
  let J (g : ℋ GField) : ℋ (MetricTape 1 × X 3 × ℝ) :=
    (tape 1 g x, (station.mark.z t).2, flatStation.v.κ)
  have e : Tether.Tighter radius (J (station.G .inner)) (J (c.metric .inner)) := by
    intro ε ep
    have d := Scale.Bd.of_dom ((sym.lower (by decide)).tape_difference' (jg.uc 1 (by decide)))
    evt [d.ev_lt ((H.const_mag ep.ne').lo.mul (H.pow_mag (-0.02)).lo) (by norm_num), radius_pos]
      with lt p
    rw [Real.norm_of_nonneg (mul_pos ep p).le, ← dist_eq_norm] at lt
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact lt.le
  have tail := (h.z_tile k ht).snd_nhds.prodMk_nhds (cv_const (a := flatStation.v.κ))
  have cv : Cv (tape 1 (c.metric .inner) x)
      (tape 1 (flatStation.G .inner) (flatStation.mark.x u)) :=
    tendsto_pi_nhds.mpr fun i => jg.cv i.1
      (le_trans (Nat.cast_le.mpr i.2) (by decide))
  have d := e.map small (cv.prodMk_nhds tail) (driveTape_cAt
    (J := tape 1 (flatStation.G .inner) (flatStation.mark.x u))
    hg₀.temporal (h.fixed.mark.ne u) _)
  intro ε ep
  evt [d ε ep, h.mobile, h.good, mem, h.sameRate] with d st hg hm hr
  rw [(st.mark.deriv_z t).deriv, show station.mark.v = flatStation.v from hr]
  let zip (g : GField) (good : GoodSide (4*preM) .inner g) :=
    drive_eq_tape (.temporal (good.good x hm).temporal (st.mark.ne t))
      ((good.good x hm).1.lower ((by decide : (1 : ℕ∞) ≤ 11).trans h.enough))
  rw [zip _ (st.good.side _), zip _ (hg.side _)]
  exact d

theorem nominal :
    Spot (c.metric .inner) c.L (flatStation.G .inner) Δ flatStation.mark
      station.mark.z radius := by
  have := h.size.Mbig
  refine ⟨radius_pos, small, ?_, ?_, h.defect, h.z_tile,
    fun k _ _ _ ht hy => h.mark_jet k ht hy,
    h.fixed.markDomain (by omega), h.fixed.mark,
    h.good.mono (fun g => ((g.of_le h.enough).side _).of_le (by decide)),
    h.periodic.mono (fun p => p _)⟩
  · evt [h.facts, h.mobile] with hc hg
    rw [hc.L]
    exact hg.mark.periodic_z.int_mul B
  · evt [h.mobile] with hg
    exact fun t => (hg.mark.deriv_z t).differentiableAt

/-! ## Clock normalization

The pad's sharp clock has slope very close to `-1`. Use the mean
value theorem over a whole period for the average rate, and on bounded
intervals for comparison (our curvature tests are local; they are
also scale-invariant as long as we only ask, e.g., for a sign). -/

theorem slope (t : ℋ ℝ) (y : ℝ) :
    CvJet 10 (deriv pad.sharp) t (fun _ => -1) y := by
  have hl : 10 ≤ lowX := by have := h.ladder; unfold lowX; price
  apply low_transfer (S := H) (b := -(lowX : ℝ)) (g := fun _ => -1)
    _ (CvJet.const cv_const) (by price)
  refine ((View.low_all.mp (h.start.slow.lower hl)) t).congr ?_
  evt []
  exact Eventually.of_forall fun _ => sub_neg_eq_add _ _

theorem increment (t : ℋ ℝ) :
    Ev (∃ u, pad.sharp t - pad.sharp 0 = deriv pad.sharp u * t) := by
  evt [h.start.facts] with hp
  have d : Differentiable ℝ pad.sharp :=
    fun t => (hp.sharp_reg t (mem_univ t)).differentiableAt (by decide)
  obtain ⟨u, -, hu⟩ := mvt_uIcc (a := 0) (b := t) fun v _ => (d v).hasDerivAt
  exact ⟨u, by rwa [sub_zero] at hu⟩

theorem clock : Cv c.c 1 := by
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp (h.increment T)
  have hlim : Cv (-deriv pad.sharp u) (- -1) := (h.slope u 0).val.neg
  rw [neg_neg] at hlim
  apply hlim.congr_ev
  evt [hu, h.facts, h.start.facts] with hu hc hp
  rw [hc.rate]
  have he := hp.sharp_shift 0
  rw [zero_add] at he
  price only [he, hu, T_pos]

theorem sharp {t : ℋ ℝ} {u} (ht : Cv t u) :
    CvJet 11 (fun z => pad.sharp z - pad.sharp 0) t (fun z => -z) u := by
  refine CvJet.of_pd (k := 10) ?_ contDiffAt_id.neg ?_ ?_
  · intro n hn
    evt [h.start.facts] with hp
    exact ((hp.sharp_reg t (mem_univ t)).lower le_top).sub contDiffAt_const
  · obtain ⟨v, hv⟩ := Ev.exists_iff.mp (h.increment t)
    rw [← neg_one_mul u]
    apply Cv.congr_ev ((h.slope v u).val.mul ht)
    exact hv.mono Eq.symm
  · rintro ⟨⟩
    refine (h.slope t u).congr ?_ (Eventually.of_forall fun y => ?_)
    · evt []
      exact Eventually.of_forall fun y => deriv_sub_const _
    · rw [pd_real, deriv.fun_neg, deriv_id'']

theorem scale {x : ℋ (X 4)} {y} (hx : Cv x y) :
    CvJet 11 (fun z => c.scl .inner z - c.scl .inner 0) x (ell .inner) y := by
  have q : CvJet 11 (fun z => z 0) x (fun z => z 0) y :=
    CvJet.fixed (contDiff_apply _ _ _).contDiffAt hx
  refine (CvJet.comp (x := x) (x₀ := y) (f := fun z => z 0) (f₀ := fun z => z 0)
    (h.sharp q.val) q).congr ?_ EventuallyEq.rfl
  evt [h.facts] with hc
  refine Eventually.of_forall fun z => ?_
  simp only [hc.log, PadX.log, ell, neg_neg, Pi.zero_apply, Function.comp_apply]

/-! ## Broadcast test points

Move off the ruling tubes to get a point of curvature approximation
inside the limiting horizon. Ruling isolation holds at exponent
zero. Rather than volume estimates, try just two points: space them
at some negative exponent *larger* than the shutter aperture
exponent. See also Course.2. -/

/-- At least one of two points, simultaneous and close but
separated at the resolution of the ruling tube radius, is clear.
Otherwise the visits belong to the same line; they're almost
simultaneous, so the speed bound for the line rules this out. -/
theorem avoid {δ d : ℋ ℝ} (m : Margin δ) {p : ℝ} (hd : K.Bd p d)
    {x y : ℋ (X 4)} (hx : Ev (Region.interior.safeAt δ x)) (time : Ev (x 0 = y 0))
    {q : ℝ} (lt : p < q) (neg : q < 0) (sep : K.Mag q (y-x)) :
    Ev (Away Region.interior.rulings d x) ∨ Ev (Away Region.interior.rulings d y) := by
  have bad {z : ℋ (X 4)} (h : ¬ Ev (Away Region.interior.rulings d z)) :
      Ev (∃ r t, r ∈ Region.interior.rulings ∧ t ∈ r.times ∧ dist z (r.pt t) < d) := by
    evt [Ev.not_iff.mpr h] with h
    simpa only [Away, not_forall, exists_prop, not_le, ← exists_and_left] using h
  by_contra! fail
  obtain ⟨r, hr⟩ := Ev.exists_iff.mp (bad fail.1)
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp (bad fail.2)
  obtain ⟨t, hr⟩ := Ev.exists_iff.mp hr
  obtain ⟨u, hs⟩ := Ev.exists_iff.mp hs
  rw [Ev.and_iff, Ev.and_iff] at hr hs
  obtain ⟨hr, tr, br⟩ := hr
  obtain ⟨hs, ts, bs⟩ := hs
  have safe : Ev (Region.interior.safeAt (0.5 * δ) (r.pt t)) := by
    have w : Ev (0.5 * δ + dist (r.pt t) x ≤ δ) := by
      vdom [hd, lt, neg, m.mag, m.pos, br]
    evt [hx, w]
    exact hx.shift w
  have same : Ev (r = s) := by
    by_contra hn
    have apart := h.isolate (m.mul (by norm_num) (by norm_num)) hr hs tr ts
      (Ev.not_iff.mpr hn) safe
    vdom [sep, br, bs, hd, lt, neg, apart]
  have rt : Ev (r.pt t 0 = t) := Ev.all (X.cons_zero _ _)
  have su : Ev (s.pt u 0 = u) := Ev.all (X.cons_zero _ _)
  have tu : K.Bd p (dist t u) := by vdom [hd, br, bs, time, rt, su]
  obtain ⟨C, hC⟩ := h.spacing.atlas
  have lip : Ev (dist (r.pt t) (s.pt u) ≤ C * dist t u) := by
    evt [same, hr, hC]
    rw [← same]
    obtain ⟨l, hl, hr⟩ := Region.mem_rulings.mp hr
    rw [hr]
    exact ((hC.flight (c := .rule l) hl).lip t u).1
  vdom [br, bs, hd, lip, tu, lt, sep]

/-- Move an infinitesimal amount to a point with exact host germ. -/
theorem poke {δ : ℋ ℝ} {x : X 4} (m : Margin δ) (safe : Ev (Region.interior.safeAt δ x)) :
    ∃ z : ℋ (X 4), Cv z x ∧
      Ev (dist z x ≤ δ ∧ tensor gStar =ᶠ[𝓝 z] tensor Region.interior.host) := by
  let p := (-(a * dr)) * 0.8
  have hd : K.Bd p (shutter ^ (0.8 : ℝ)) := by
    dsimp only [p]
    vdom [Fourth.shutter_mag, Ev.all Fourth.shutter_pos]
  obtain ⟨q, pq, qn⟩ := exists_between (show p < 0 by dsimp only [p]; price only [Fourth.toll_pos])
  let y : ℋ (X 4) := x + Pi.single 1 (K.val ^ q)
  have same : Ev (x 0 = y 0) := by evt []; simp [y]
  have sep : K.Mag q (y-x) := by
    have : Ev (‖y-x‖ = K.val ^ q) := by
      evt []
      rw [show y-x = Pi.single 1 (K.val ^ q) by simp [y], Pi.norm_single,
        Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
    vdom [this]
  obtain ⟨z, bz, off⟩ : ∃ z : ℋ (X 4), K.Bd q (z-x) ∧
      Ev (Away Region.interior.rulings (shutter ^ (0.8 : ℝ)) z) := by
    rcases h.avoid m hd safe same pq qn sep with a | b
    · exact ⟨x, by vdom [], a⟩
    · exact ⟨y, sep.bd, b⟩
  have close : Ev (0.5*δ + dist z x ≤ δ) := by vdom [bz, qn, m.mag, m.pos]
  have eq := (h.forecast (m.mul (c := 0.5) (by norm_num) (by norm_num)) z (by
    evt [safe, close]; exact safe.shift close)).away
  refine ⟨z, Cv.perturb_bd cv_const bz qn, ?_⟩
  evt [close, off, eq, m.pos] with close off eq hp
  exact ⟨by price only [close, hp], (eq off).fun_comp ER.unpack⟩

theorem seen_aux {x : X 4} {z : ℋ (X 4)}
    (cz : Cv z x) (hw : Ev (z ∈ work 20))
    (he : Ev (tensor gStar =ᶠ[𝓝 z] tensor Region.interior.host)) :
    CvJet 11 (c.metric .inner) z (flatStation.G .inner) x := by
  have ht : 11 ≤ Fill.temperOrder := by
    have := h.ladder
    unfold Fill.temperOrder
    price
  have mem := in_tube hw
  apply low_transfer (h.core hw) _ (by norm_num)
  have cmp : CvJet 11 (tensor Region.interior.host) z (flatStation.G .inner) x := by
    apply low_transfer (S := H) (b := -0.03) _
      (MetCmp.jet (h.met11 .inner) (looks_zero.mpr cz) mem) (by norm_num)
    have hl := (h.climate.temper .interior).match_host.lower ht
    exact (View.low_of.mp hl z mem).clm ER.unpackCLM
  exact cmp.congr he EventuallyEq.rfl

/-- Denseness (in fact every point strictly inside can be seen
as a limit with jet comparison). Off the axis we have room in the
workspace and can poke; we are off the axis because we are away from
the limiting horizon. -/
theorem seen {x : X 4} (hx : gap (flatStation.H .inner) x < 0) :
    ∃ z : ℋ (X 4), Cv z x ∧ CvJet 11 (c.metric .inner) z (flatStation.G .inner) x := by
  let := h.ready
  have off : OffAxis x := by
    have ne : x ≠ flatStation.mark.x (x 0) :=
      fun e => (hx.trans_eq (h.fixed.mark_gap (x 0)).symm).ne (congrArg _ e)
    apply (K.const_mag (dist_ne_zero.mpr ne)).lo.congr
    evt [h.moving, h.same_mark] with m eq
    rw [← m.mark_ray]
    simp only [Mark.x, eq]
  have hi : Ev (gap (station.H .inner) x ≤ 0) := h.sameHor.mono fun e => e.symm ▸ hx.le
  have n : 20 ∈ levels := ⟨by norm_num, by norm_num⟩
  have n' : 58 ∈ levels := ⟨by norm_num, by norm_num⟩
  obtain ⟨δ, m, ball⟩ := h.world.inside n (by norm_num) hi off
  obtain ⟨C, hC⟩ := h.world.geom
  have safe : Ev (Region.interior.safeAt δ x) := by
    evt [ball, hC]
    exact ball.trans (hC.mono_punct n n' (by norm_num))
  obtain ⟨z, cz, germ⟩ := h.poke m safe
  refine ⟨z, cz, h.seen_aux cz ?_ (germ.mono And.right)⟩
  evt [germ, hC, ball]
  have hz := ball (Metric.mem_closedBall.mpr germ.1)
  exact (hC.level _ n).subset (((hC.level _ n).punct z).mp hz).1

theorem dense : DenseTwo (c.metric .inner) (flatStation.G .inner) (flatStation.H .inner) := by
  intro x hx
  obtain ⟨z, cz, hj⟩ := h.seen hx
  exact subset_closure ⟨z, cz, hj.lower (by decide)⟩

/-! ## The interior rays

For scanner conclusions we need the stricter K-precision (compared
to the H-precision in `core`). This holds by the `extra` budget on the
pad; in work we can use the pad metric itself.
-/

theorem near {x : ℋ (X 4)} (hx : Ev (x ∈ work 4)) :
    K.Bd (-1000*p) (tape 1 (c.metric .inner) x - tape 1 (tensor gStar) x) := by
  have hx' : Ev (x ∈ interior (work 20)) := by
    have : Ev (work 4 ⊆ interior (work 20)) :=
      h.world.work_interior ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    evt [this, hx]
    exact this hx
  have mem : Ev (x ∈ work 20) := hx'.mono fun hx => interior_subset hx
  have := h.ladder
  have low : (workV 20).Low 1 (-1000*p) (pad.g - gStar) :=
    (h.extra 1).grow (by price only)
  have hp := (View.low_of.mp low x mem).clm ER.unpackCLM
  refine Scale.Bd.of_dom ((hp.congr ?_).tape_difference'
    (h.smooth _ _ (by decide) (in_tube mem)))
  evt [h.facts, hx'] with hc hx'
  filter_upwards [mem_interior_iff_mem_nhds.mp hx'] with y hy
  exact congrArg (fun z => ER.unpack (z-gStar y)) (hc.work hy)

/-- Duration `D log K` in cylinder time. Scanner frequency bounds
are in terms of magnitude exponents. Use strict room in those
bounds to get the log-frequency interval in terms of the new clock
(with ratio `c.c` tending to one). -/
theorem window {D l u : ℝ} (pos : 0 < D) (hl : l < -(κ + 0.03 * κ^2))
    (hu : -κ * (D - 2.06*b) < u*D) :
    Ev (∀ t z, Ray.Segment (c.metric .inner) t (t + D * Real.log K.val) z (work 4) →
      Real.log (Ray.factor (c.metric .inner) t (t + D * Real.log K.val) z)
        ∈ Ioo (l * c.c * (D * Real.log K.val)) (u * c.c * (D * Real.log K.val))) := by
  let := h.scan
  let := h.scanRates
  refine Ev.forall_iff.mpr fun t => Ev.forall_imp.mpr fun z seg => ?_
  have lt : Ev (t ≤ t + D * Real.log K.val) := Ev.all
    (le_add_of_nonneg_right (mul_pos pos (Real.log_pos K.one_lt)).le)
  have dur : K.Bd 0 (t + D * Real.log K.val - t) := by
    vdom [K.log_mag]
  have sub := h.world.work_mono (Ev.all (show (4 : ℝ) ≤ 58 by norm_num))
  have reach := Scan.Scanner.segment sub (fun _ hx => h.near hx) seg lt dur
  have mg : K.Mag D (Real.exp (t + D * Real.log K.val - t)) := by
    apply (K.pow_mag D).congr
    evt []
    rw [Real.rpow_def_of_pos K.pos, add_sub_cancel_left, mul_comm]
  obtain ⟨m, hm, lo, hi⟩ := Scan.Rates.interior reach mg
  change K.Mag m (Ray.factor (c.metric .inner) t (t + D * Real.log K.val) z) at hm
  have lm := (mul_lt_mul_of_pos_right hl pos).trans_le lo
  have mu : m < u*D :=
    (hi.trans (mul_le_mul_of_nonpos_left (le_max_right ..)
      (neg_nonpos.mpr κ_pos.le))).trans_lt hu
  have sc (v : ℝ) : K.Mag (v * D) (K.val ^ (v * c.c * D)) := by
    apply Cv.mag_rpow
    simpa only [mul_one] using (h.clock.const_mul v).mul_const D
  evt [(sc l).bd.ev_lt hm.lo lm, hm.bd.ev_lt (sc u).lo mu] with lb ub
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)] at lb
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)] at ub
  have la := Real.log_lt_log (Real.rpow_pos_of_pos K.pos _) lb
  have ua := Real.log_lt_log ((Real.rpow_pos_of_pos K.pos _).trans lb) ub
  rw [Real.log_rpow K.pos, Real.norm_eq_abs, Real.log_abs, mul_assoc _ D] at la ua
  exact ⟨la, ua⟩

theorem period_pos : Ev (0 < c.L) := by
  evt [h.facts] with hc
  rw [hc.L]
  exact T_pos

theorem exit : Ev (ExitHat (c.metric .inner) c.L (work 4)) := by
  have sub : Ev (work 3 ⊆ work 4) := h.world.work_mono (Ev.all (by norm_num))
  evt [h.facts, sub] with hc sub
  obtain ⟨f, fp, fc, fx⟩ := hc.exit
  exact ⟨f, fp, fc, fun x hx => ⟨fun h => sub ((fx x hx).1 h), (fx x hx).2⟩⟩

/-- Choose D after the tolerance, as the penalty to turns is
independent of D. -/
theorem freq : Ev (Freq (c.metric .inner) (tube 1)
    (-(1.05 * κ) * c.c) (-(max (κ - tol) (0.95 * κ)) * c.c)) := by
  let u := -(max (κ - tol) (0.95 * κ))
  have hl : -(1.05 * κ) < -(κ + 0.03*κ^2) := by price only [h.size.kappa.1, h.size.kappa.2]
  have ku : -κ < u := by dsimp only [u]; price only [κ_pos, tol_pos]
  obtain ⟨D, hD⟩ := exists_gt (max 0 (κ * (2.06*b) / (u - -κ)))
  obtain ⟨pos, enough⟩ := max_lt_iff.mp hD
  have win := h.window (u := u) pos hl (by price only [ku, enough])
  evt [win, h.exit, h.periodic, h.period_pos, h.nominal.good] with win hat per lp good
  exact hat.freq (per _) lp good (mul_pos pos (Real.log_pos K.one_lt)) win

/-! ## Exterior horizon -/

/-- Transfer by the scanner's corrected ray comparison.
Use just H-precision in the outer comparison. -/
theorem echoes :
    Echoes preM .outer (c.metric .outer) c.L (theHorizon .outer (c.metric .outer))
      (flatStation.G .outer) Δ (flatStation.H .outer) := by
  have := h.ladder
  let := h.scan
  obtain ⟨w, wp, wr, wk⟩ := Scan.Scanner.correction
  refine h.fixed.echoes_path h.size.Mbig (by price) (by price) .outer h.tile
    (h.good.mono fun g => g.side _) (h.periodic.mono fun p => p _) ?_ (wk _ ?_)
  · evt [h.facts, wp, wr (2*preM)] with hc wp wr
    rw [hc.L]
    exact ⟨wr, wp.int_mul B⟩
  · have := h.keep
    have hl := h.continuation.outer.mono (show 2 ≤ keepX by omega)
      (show -(keepX : ℝ) ≤ -1000 by price)
    intro x hx
    have sym := (View.low_of.mp hl x hx).clm ER.unpackCLM
    exact Scale.Bd.of_dom (sym.tape_difference' (h.smooth _ _ (by decide) hx))

/-! Position handoff. First the qualitative angular proximity,
then the certificate position estimate, then entry to endX. -/

section
open scoped Dominance
variable {g : ℋ Horizon}
  (e : Echoes preM .outer (c.metric .outer) c.L g
    (flatStation.G .outer) Δ (flatStation.H .outer))

include e

theorem qualitative
    (δ : ℝ) (pos : 0 < δ) :
    Ev (∀ x, |g x - station.H .outer x| ≤ δ) := by
  refine Ev.forall_iff.mpr fun x => ?_
  by_cases ax : Ev (X.tail x = 0)
  · evt [ax, e.basin, h.mobile] with ax hg st
    rw [← X.cons_tail x, ax, hg.hor.axis, (st.horizon .outer).axis, sub_self, abs_zero]
    exact pos.le
  obtain ⟨k, t, ct⟩ := cv_echo (x 0) Δ_pos
  have : Ev (ang (X.tail x) ∈ shell 3) := (Ev.not_iff.mpr ax).mono fun h => ang_mem h
  obtain ⟨θ, mem, cθ⟩ := exists_cv_mem (isCompact_shell 3) this
  have ne := ne_zero_of_mem_shell mem
  have cv := (((e.window k).hor ct cθ ne).val.sub (h.hor_tile .outer k ct cθ ne).val).abs
  rw [sub_self, abs_zero] at cv
  have lb : Ev (|g (X.cons (x 0) (ang (X.tail x))) -
      station.H .outer (X.cons (x 0) (ang (X.tail x)))| < δ) :=
    cv.eventually (gt_mem_nhds pos)
  evt [lb, e.basin, h.mobile] with lb hg st
  rw [hg.hor.radial x, (st.horizon .outer).radial x]
  exact lb.le

theorem quantitative :
    ∃ C : ℝ, Ev (∀ x, |g x - station.H .outer x| ≤ C * H.val ^ (-0.01 : ℝ)) := by
  have hh : 1 ≤ 4 * (preM : ℕ∞) := (by decide : (1 : ℕ∞) ≤ 11).trans h.enough
  obtain ⟨data, freeze⟩ := h.position .outer
  obtain ⟨δ, pos, C, -, est⟩ := position_estimate data freeze
  obtain ⟨_, -, cert⟩ := h.spec .outer
  have qual := h.qualitative e δ pos
  have sm : Ev (H.val ^ (-0.01 : ℝ) < δ) :=
    ((H.pow_mag _).bd.cv_of_neg (by norm_num)).eventually (gt_mem_nhds pos)
  refine ⟨C, ?_⟩
  evt [e.basin, est, qual, sm, h.facts, h.good, cert]
    with b est qual sm hc good cert
  have hg := b.cy.h2.of_le (by decide : (1 : ℕ∞) ≤ 2)
  apply est _ _ _ c.L ((good.of_le hh).good .outer) hg b.cy.pos _ b.cy.horPeriodic qual sm.le
  · intro x hx
    rw [← dist_eq_norm]
    exact hc.compare _ _ ((hg.rad_mem (mem_univ _) hx).2.le.trans (by norm_num))
  · rw [hc.L]
    exact cert.2.int_mul B

/-- The continued candidate comes with an end-set (after which
we no longer have the reduced equation of interest). Exterior markers
for the set locate it relative to the installed horizon. Thus our
position estimate implies the domain includes the whole pre side of the
new horizon and even through a positive layer. -/
theorem through :
    Ev (∃ a > 0, ∀ x ∈ tube 1, -a ≤ gap g x → x ∈ endX) := by
  obtain ⟨C, hC⟩ := h.quantitative e
  obtain ⟨D, ge, m⟩ := h.markers.point
  have := h.ladder
  have hw : H.Mag (-υX) widthX := H.pow_mag _
  have pos : Ev (0 < widthX) := Ev.all (Real.rpow_pos_of_pos H.pos _)
  have sm : Ev (C * H.val ^ (-0.01 : ℝ) ≤ widthX ^ 8) := by
    dominance only [hw, pos]
  have lp : Ev ((1+2*D) * widthX ^ 8 ≤ widthX ^ 5) := by
    dominance only [hw, pos]
  evt [hC, m, pos, sm, lp]
  refine ⟨widthX ^ 8, pow_pos pos _, fun x mem hx => ?_⟩
  have ub : -gap (station.H .outer) x ≤ 2 * widthX ^ 8 := by
    unfold gap at hx ⊢
    price only [hC x, hx, sm]
  exact (m.pre_gap x mem).trans (by price only [ge, pos, lp, ub])

end

/-! ## All together -/

theorem seed {q : ℋ Orbit} (tr : Traces (c.metric .inner) c.L station.mark.z radius q) :
    Ev (∃ g, Seed c g q preM J κ tol (work 20) endX) := by
  have e := h.echoes
  have geo := h.fixed.course h.refRate tol_pos h.clock
    ⟨h.good.mono fun g => g.of_le h.enough, h.fixed.good.of_le h.enough, h.scale⟩
    h.dense h.compare h.freq h.nominal tr e
  evt [h.facts, geo, e.basin, h.through e] with hc geo b ht
  exact ⟨_, hc.pass, hc.good.of_le zero_le, geo, b.cy.horPeriodic, ht, hc.passage⟩

end Base

/-! ## Stow

`P` is the desired final model/orbit specification, for example
`LocalModel ∧ Stable`. Here a client can ask for extra information:
it suffices (Epoch-usually) to know `P` on the particular models we
stow — in particular, we obtain their interior metrics from
the same continuation that we used in `seed`. -/

variable (P : ℕ → ℕ → ℝ → ℝ → Model → Orbit → Prop)

/-- Obtain `P` using any further Epoch-specific input. -/
def Finishes [Epoch] : Prop :=
  ∀ {pad c} (_ : Base pad c) {q : ℋ Orbit},
    Traces (c.metric .inner) c.L station.mark.z Base.radius q →
    Ev (∀ m, LocalModel m q preM J κ tol → Stable m preM J →
      EqOn (m.g .inner) (c.metric .inner) (tube 1) → P preM J κ tol m q)

theorem stowed (finish : Usually (Finishes P)) :
    Usually (Size preM J κ ∧ ∃ m q, P preM J κ tol m q) := by
  generic e =>
    obtain ⟨_, _, h⟩ := demand% install
    refine ⟨h.size, Ev.const_iff.mp ?_⟩
    obtain ⟨q, tr⟩ := h.nominal.trace h.period_pos
    evt [h.seed tr, (demand% finish) h tr] with seed doneP
    obtain ⟨_, seed⟩ := seed
    obtain ⟨m, -, -, -, eq, lm, stable⟩ := seed.stable_inner h.size
    exact ⟨m, q, doneP m lm stable eq⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Course
