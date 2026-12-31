module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePre
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial.Serial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Evap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeJets
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount.SeatLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Estimates on trial metrics near the gate site

We need these even before selecting tuning parameters. The uncut
host estimates hold to high order *near* the gates, since the
alignment is inside the wedge there and we stay far enough from
the marked ray. Then we use them to prove stability for repainting
(including the backward shots and aiming at printing gates). For
internal use by ActualAPI, GateBase and Simultaneous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial

set_option autoImplicit false

@[expose] public section
noncomputable section
open StableAttractors.Extensions
open scoped Dominance EvRW Price VDom

attribute [local ev_congr] StableAttractors.cv_congr_ev

section
open scoped Tactic.Generic

open scoped Accelerate
open Ep Sill

/-! ### Comparison under smooth maps -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {p : E} {x y : ℋ E} {r : ℋ ℝ}

/-- Compare two data converging to the same limit, to precision r. -/
structure Joint (x y : ℋ E) (p : E) (r : ℋ ℝ) : Prop where
  left : Cv x p
  right : Cv y p
  diff : ordinary.Dom (x - y) r

lemma Joint.map (h : Joint x y p r) (hf : CAt 1 f p) : Joint (f x) (f y) (f p) r :=
  ⟨h.left.post hf.continuousAt, h.right.post hf.continuousAt,
    h.diff.post_cv hf h.left h.right⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Joint.pair (h : Joint x y p r) {u v : ℋ F} {q : F} (h' : Joint u v q r) :
    Joint (x, u) (y, v) (p, q) r :=
  ⟨h.left.prodMk_nhds h'.left, h.right.prodMk_nhds h'.right, h.diff.prodMk h'.diff⟩

omit [NormedSpace ℝ E] in
lemma Joint.self (h : Cv x p) : Joint x x p r := ⟨h, h, by simp only [sub_self]; exact .zero⟩

end

/-! ### Sources of estimates -/

open Tune.Paint Lens

/-- Temporary package of inputs available before knob selection. -/
class Fixture [Epoch] : Prop extends Stage, PreliminarySills where
  station_good : Ev station.Good
  roomy : Ev (station.Roomy design)
  rims : Rims
  book {k : ℋ Knob} : Ev (‖k‖ ≤ 1) → UncutBook k
  air : ClearAir stationI
  ink : ∃ C : ℝ, 0 < C ∧ Ev (InkGood C)

theorem fixture : Usually Fixture := by
  generic[9] ep =>
    have st := demand% stage
    have ps := demand% preliminarySills
    refine ⟨demand% station_good, demand% station_roomy, demand% rims,
      (demand% uncutBook) _, ?_, demand% ink_good⟩
    have h := demand% station_bounds
    have c := demand% Ep.ready
    have n : 3 ≤ Station.farLevel cfg := by
      cases c; unfold Station.farLevel; omega
    exact ⟨StationBounds.wide_regular .inner, fun x =>
      (StationBounds.wide .inner x).lower (by exact_mod_cast n)⟩

variable [Epoch]

lemma k_low [Ladder] : (3 : ℕ∞) ≤ kHost := by
  have h : 100 ≤ root := by price only
  unfold kHost
  exact_mod_cast show 3 ≤ 30 * root / 100 by omega

variable [Fixture]

lemma radius : 0 < design.gateRadius :=
  Ev.const_iff.mp (Fixture.roomy.mono fun hr => hr.tube.radius)

variable {x y z : ℋ (X 4)}

/-- The wide metric can be identified with the actual station in this region. -/
lemma wide_germ (hx : Cv x site) :
    Ev (stationI =ᶠ[nhds x] station.G .inner) := by
  rw [site_eq] at hx
  evt [Fixture.roomy, Fixture.station_good, hx.ev (Metric.ball_mem_nhds _ radius)]
    with hr hs hx
  have h := hs.bg.geometry.geo
  have e := station.wide_eq (k := 4 * cfg.M)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.good) h.pos h.periodic .inner
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  have hy' := hr.tube.region y (subset_closure (hr.tube.site y (Metric.mem_ball.mp hy).le))
  exact e (hy'.1.le.trans (by norm_num))

/-! ### Gates lie in the macro regime -/

lemma wedge (h : Cv (station.orbit.phi z) site) :
    Ev (z ∈ (drum 95).wedge) := by
  obtain ⟨_, hr⟩ := Fixture.rims.point
  rw [site_eq] at h
  evt [Fixture.roomy, hr, h.ev (Metric.ball_mem_nhds _ radius)] with hs hr h
  have hg := (hs.tube.region _ (subset_closure (hs.tube.site _ (Metric.mem_ball.mp h).le))).2.1
  have he : station.orbit.psi (station.orbit.phi z) = z :=
    Source.unchart_chart ((hr.fits hr.station_near).valid _)
  rw [← he]
  exact hr.drum_inside 95 ⟨by norm_num, by norm_num⟩ _ hg.le

lemma wedge_near (h : Cv (station.orbit.phi y) site) (hz : Near z y) :
    Ev (z ∈ (drum 95).wedge) := by
  obtain ⟨C, hr⟩ := Fixture.rims.point
  have d : ordinary.Dom (station.orbit.phi z - station.orbit.phi y) ‖z - y‖ := by
    refine ⟨C, ?_⟩
    evt [hr] with hr
    simpa [← dist_eq_norm_sub] using! (hr.fits hr.station_near).lip z y
  apply wedge
  simpa using (d.cv_zero (by simpa using hz.norm)).add h

/-- The gate site stays off-axis: if aligned transverse position
were infinitesimal, a small forward move would contradict the barrier. -/
lemma off_axis (h : Cv (station.orbit.phi y) site) :
    K.Lo 0 ‖(drum 95).rel y‖ := by
  by_contra hn
  have hc : Cv ((drum 95).rel y) 0 := cv_zero_iff.mpr (by dominance only [hn])
  have hz : Near ((drum 95).pt (y 0) (rimPatch / 2) 0) y := by
    have hu : Cv (X.cons (rimPatch / 2) (0 : X 2)) 0 := by
      simpa using (Fixture.rims.patchCv.div_const 2).xcons (cv_const (a := (0 : X 2)))
    have hv : Cv (X.cons 0 (X.cons (rimPatch / 2) 0 - (drum 95).rel y)) 0 := by
      simpa using (cv_const (a := 0)).xcons (hu.sub hc)
    refine hv.congr_ev (.all ?_)
    intro
    unfold Wedge.Drum.rel Wedge.Drum.pt
    dsimp only
    conv => rhs; rhs; rw [← X.cons_tail y]
    rw [← X.cons_sub, sub_self]
    congr 1
    abel
  apply Ev.const_iff.mp
  evt [wedge_near h hz, Fixture.rims.patchPos] with w p
  have b := w.2 (by
    rw [Wedge.Drum.rel_pt, X.norm_cons]
    change _ < rimPatch
    rw [norm_zero]
    price only [p])
  simp at b
  linarith only [b, p]

abbrev Legal (k : ℋ Knob) : Prop := Ev (‖k‖ ≤ 1)

variable {k l : ℋ Knob} (hk : Legal k)
include hk

/-- Near-site regime: access to high-order estimates in `UncutBook`. -/
lemma to_macro (hx : Cv x site) : EuMacro k x := by
  have m := (Fixture.book hk).raw.maps
  have r : Ev (chartOn k (chartInvOn k x) = x) := m.right.mono fun h => h x
  have d := (m.close_chart (chartInvOn k x)).val
  have v : Near (station.orbit.phi (chartInvOn k x)) x :=
    cv_zero_iff.mpr (by simp only [Pi.sub_apply] at d; vdom [r, d])
  have h : Cv (station.orbit.phi (chartInvOn k x)) site := by simpa using v.add hx
  exact ⟨wedge h, off_axis h⟩

end

section

open scoped Accelerate
open Ep Sill Tune.Paint Lens ER

/-! ### Trial metric at the gate -/

section Tapes

variable [Epoch]

/-- Local precision for host perturbations. -/
@[price_unfold]
def error : ℋ ℝ := H.val ^ (-0.53 : ℝ)

abbrev depth : ℕ := gateD + 6

lemma small : Cv error 0 := cv_zero_iff.mpr (by dominance only)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y : ℋ (X 4)} {g g' : ℋ (X 4 → F)} {r d : ℋ ℝ}

/-- Near-site metrics will be estimated at *ordinary* frequency, through the depth
needed for gate jets. Absorb their symbolic derivative costs into small power slack. -/
lemma deep [Ladder] {a b : ℝ} (h : a + 0.01 ≤ b)
    (hg : K.g.Sym ⊤ g x (fun _ => RI) (H.val ^ a)) :
    ordinary.Sym depth g x 1 (H.val ^ b) := by
  refine ⟨hg.uc.lower le_top, fun w hw _ => ?_⟩
  have v := hg.bound w le_top
  simp only [Pi.one_def, List.map_const', List.prod_replicate] at v ⊢
  have n : (w.length : ℝ) ≤ 20 * Epoch.num a_stage + 6 := by
    exact_mod_cast (show w.length ≤ depth by exact_mod_cast hw)
  unfold RI σI at v
  have m : (w.length : ℝ) * Epoch.tiny 100_000_000 < 0.01 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right n (Epoch.tiny_pos _).le)
    price only
  dominance only [h, m, v]

lemma grad (hg : ordinary.Sym depth g x 1 r) :
    ordinary.Sym 1 (tape gateD g) x 1 r :=
  hg.tape_unit_cost (by exact_mod_cast show 1 + gateD ≤ depth by unfold depth; omega)

lemma tape_lip
    (hg : ∀ {z : ℋ (X 4)}, Cv z site → ordinary.Sym depth g z 1 r)
    (hx : Cv x site) (hy : Cv y site) (hd : ordinary.Dom (x - y) d) :
    ordinary.Dom (tape gateD g x - tape gateD g y) (r * d) :=
  hd.unit_segment fun _ hz => (grad (hg (cv_segment hy hx hz))).drift

lemma tape_minus
    {r' : ℋ ℝ} (hg : ordinary.Sym depth g x 1 r)
    (hg' : ordinary.Sym depth g' x 1 r') :
    Ev (tape gateD (g - g') x = tape gateD g x - tape gateD g' x) := by
  have n : (gateD : ℕ∞) ≤ depth := by exact_mod_cast Nat.le_add_right gateD 6
  evt [(hg.uc.lower n).ev_nat, (hg'.uc.lower n).ev_nat] with h h'
  exact tape_sub h h'

end Tapes

variable [Epoch] [Fixture]
  {x : ℋ (X 4)} {k l : ℋ Knob}

lemma smooth_station (hx : Cv x site) : ordinary.Sym depth stationI x 1 1 :=
  (Stage.gate_cv hx).sym.lower le_top

variable (hk : Legal k)
include hk

lemma host_air : ClearAir (host k) := by
  have h := (Fixture.book hk).nice.host
  exact ⟨h.regular, fun x => ((h.low x).lower k_low).clm unpackCLM⟩

lemma host_global (x : ℋ (X 4)) :
    K.g.Sym 1 (host k - stationI) x 1 (H.val ^ (-0.55 : ℝ)) :=
  ((Fixture.book hk).nice.host.close_tensor x).lower ((show (1 : ℕ∞) ≤ 3 by decide).trans k_low)

lemma host_near (hx : Cv x site) :
    ordinary.Sym depth (host k - stationI) x 1 error := by
  have h := (Fixture.book hk).nice.host.high_close (to_macro hk hx)
  apply ((deep (b := -0.53) (by norm_num) h).clm unpackCLM).congr
  evt [wide_germ hx] with e
  filter_upwards [e] with y hy
  rw [Pi.sub_apply, hy]
  rfl

omit hk

/-! ### Comparing two trial geometries -/

/-- Reference station as a trial. -/
def proto : ℋ Film := ⟨stationI, station.orbit.phi⟩

/-- A global comparison with a little power margin, and a local
comparison at full gate depth. -/
structure Match (f f' : ℋ Film) (d : ℋ ℝ) : Prop where
  small : Cv d 0
  near {x : ℋ (X 4)} : Cv x site → ordinary.Sym depth (f.g - f'.g) x 1 d
  fast : ∃ r : ℋ ℝ, (¬ K.Lo 0 r) ∧ (¬ K.g.Dom d r) ∧ InSync f.g f'.g r ∧
    ∀ x : ℋ (X 4), K.g.Dom (f.phi x - f'.phi x) r

/-- Admissible trial: matches station at the stated coarse precision. -/
def Lit (f : ℋ Film) : Prop := Match f proto error

/-- Two admissible trials, with an additional (possibly finer) match at precision d. -/
structure Twin (f f' : ℋ Film) (d : ℋ ℝ) : Prop extends Match f f' d where
  left : Lit f
  right : Lit f'

include hk in
lemma trial_lit : Lit (trial k) := by
  refine ⟨small, fun hx => host_near hk hx,
    H.val ^ (-0.55 : ℝ), by dominance only, by dominance only,
    ⟨host_air hk, Fixture.air, host_global hk⟩, ?_⟩
  exact fun x => ((Fixture.book hk).raw.maps.close_chart x).val

lemma proto_lit : Lit proto := by
  refine ⟨small, ?_, H.val ^ (-0.55 : ℝ), by dominance only, by dominance only,
    ⟨Fixture.air, Fixture.air, ?_⟩, ?_⟩
  · intro _ _; simp only [sub_self]; exact .zero
  · intro; simp only [sub_self]; exact .zero
  · intro; simp only [sub_self]; exact .zero

include hk in
lemma trial_twin (hl : Legal l) (hn : K.Negl (k - l)) {b : ℝ} (hb : b < 0) :
    Twin (trial k) (trial l) (K.val ^ b) := by
  refine ⟨?_, trial_lit hk, trial_lit hl⟩
  have m := (Fixture.book hk).stable hl hn
  have w := (Fixture.book hk).stable_nice hl hn
  refine ⟨cv_zero_iff.mpr (by dominance only [hb]), ?_,
    K.val ^ (b - 1), by dominance only [hb], by dominance only,
    ⟨host_air hk, host_air hl, ?_⟩, ?_⟩
  · intro x hx
    have p : ¬ K.Negl (K.val ^ b) := by dominance only
    exact (((w.host_high (to_macro hk hx)).ord p).lower le_top).clm unpackCLM
  · intro x
    exact (((w.host x).power _).lower
      ((show (1 : ℕ∞) ≤ 3 by decide).trans k_low)).clm unpackCLM
  · intro x
    exact ((m.chart x).power _).val

variable {f f' : ℋ Film} {d : ℋ ℝ}

lemma Lit.twin (h : Lit f) : Twin f proto error :=
  ⟨h, h, proto_lit⟩

omit [Fixture] in
lemma Lit.air (h : Lit f) : ClearAir f.g :=
  (Match.fast h).choose_spec.2.2.1.left

lemma Lit.cv (h : Lit f) (hx : Cv x site) :
    CvJet depth f.g x flatI site :=
  ((Stage.gate_cv hx).lower le_top).perturb_sym (Match.near h hx) small

lemma Lit.tape (h : Lit f) (hx : Cv x site) :
    Cv (StableAttractors.tape gateD f.g x) (StableAttractors.tape gateD flatI site) :=
  (h.cv hx).tape_lim_of_le (by exact_mod_cast Nat.le_add_right gateD 6)

lemma Twin.tape {y : ℋ (X 4)} (h : Twin f f' d)
    (hx : Joint x y site d) :
    Joint (StableAttractors.tape gateD f.g x) (StableAttractors.tape gateD f'.g y) (StableAttractors.tape gateD flatI site) d := by
  refine ⟨h.left.tape hx.left, h.right.tape hx.right, ?_⟩
  have u := tape_lip (fun hz => (h.right.cv hz).sym) hx.left hx.right hx.diff
  have v := (grad (h.near hx.left)).val.congr
    (tape_minus (h.left.cv hx.left).sym (h.right.cv hx.left).sym)
  vdom [u, v]

lemma Twin.value {y : ℋ (X 4)} (h : Twin f f' d)
    (hx : Joint x y site d) :
    Joint (f.g x) (f'.g y) (flatI site) d := by
  refine ⟨(h.left.cv hx.left).val, (h.right.cv hx.right).val, ?_⟩
  exact (h.tape hx).diff.clm (ContinuousLinearMap.proj
    (φ := fun _ : TapeIdx (Fin 4) gateD => Mat 4) ⟨[], by simp⟩)

end

open scoped Accelerate
open Ep Sill Tune.Paint Lens Kit

/-! ### Aiming a printing shot -/

open Label (bearing)

section

variable {l : Label} (hl : l.Ok)
include hl

variable {A g : Mat 4} (ha : Coframe g A)
include ha

omit hl in
lemma back (q : X 4) : A.inv.tp.mv (A.tp.mv q) = q := by
  rw [← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv ha.det_ne, Mat.tp_one, Mat.one_mv]

lemma aim_self : aim A l (A.tp.mv l.cov) = A := by
  simp only [aim, back ha, hl.bearing_cov, Mat.bisector_self, Mat.prepend_one, Mat.tp_one,
    Mat.one_mm]

lemma aimed {P : X 4} (hp : g.inv.bil P P = 0)
    (hq : A.inv.tp.mv P 0 < 0)
    (h : l.dir + bearing (A.inv.tp.mv P) ≠ 0) :
    Coframe g (aim A l P) ∧ ∃ r : ℝ, 0 < r ∧ (aim A l P).tp.mv l.cov = r • P := by
  let q := A.inv.tp.mv P
  have e : A.tp.mv q = P := by
    rw [show q = _ from rfl, ← Mat.mm_mv, ← Mat.tp_mm,
      Mat.inv_mm_self ha.det_ne, Mat.tp_one, Mat.one_mv]
  have n : (mink 3).bil q q = 0 := by rw [← ha.dual, Mat.pull_bil, e, hp]
  change q 0 < 0 at hq
  have pos := neg_pos.mpr hq
  let R := Mat.bisector l.dir (bearing q)
  have orth : R.IsRot := ⟨Mat.bisector_orth _ _, Mat.bisector_det hl.dir_ne_zero h⟩
  refine ⟨ha.rotate (Coframe.spatial orth), l.freq * (-q 0)⁻¹, mul_pos hl.1 (inv_pos.mpr pos), ?_⟩
  have s : R.mv l.dir = bearing q :=
    Mat.bisector_mv (hl.len_dir.trans (Label.len_bearing n hq).symm)
  have f : (Mat.prepend 1 0 R).mv l.cov = (l.freq * (-q 0)⁻¹) • q := by
    rw [Mat.prepend_mv, one_mul, smul_zero, add_zero]
    change X.cons (-l.freq) (R.mv (X.tail (X.cons _ _))) = _
    rw [X.tail_cons, Mat.mv_smul, s, Label.bearing, smul_smul]
    funext i; cases i using Fin.cases
    · simp [hq.ne]
    · rfl
  change ((Mat.prepend 1 0 R).tp.mm A).tp.mv _ = _
  rw [Mat.tp_mm, Mat.mm_mv, Mat.tp_tp, f, Mat.mv_smul, e]

end

section

variable {d : ℋ ℝ} {A A' B B' : ℋ (Mat 4)} {A₀ B₀ : Mat 4}

lemma Joint.mm (ha : Joint A A' A₀ d) (hb : Joint B B' B₀ d) :
    Joint (A.mm B) (A'.mm B') (A₀.mm B₀) d :=
  (ha.pair hb).map (Mat.smooth_mm.of_le (by decide)).contDiffAt

/-- Aim is locally stable at a solution. -/
lemma aim_joint {g₀ : Mat 4} {L : ℋ Label} {l : Label}
    (ha : Joint A A' A₀ d) (ha₀ : Coframe g₀ A₀)
    (ho : l.Ok) (hl : Cv L l) {P P' : ℋ (X 4)} (hp : Joint P P' (A₀.tp.mv l.cov) d) :
    Joint (aim A L P) (aim A' L P') A₀ d ∧
    Ev (A.inv.tp.mv P 0 < 0 ∧ L.dir + bearing (A.inv.tp.mv P) ≠ 0) := by
  have i := ha.map ((Mat.smoothAt_inv ha₀.det_ne).lower le_top)
  have t := i.map (Mat.smooth_tp.of_le (by decide)).contDiffAt
  have q := (t.pair hp).map (Mat.smooth_mv.of_le (by decide)).contDiffAt
  change Joint _ _ (A₀.inv.tp.mv _) _ at q
  rw [back ha₀] at q
  have neg : l.cov 0 < 0 := neg_neg_of_pos ho.1
  have u := q.map (ho.smooth_bearing.lower le_top)
  rw [ho.bearing_cov] at u
  have dir := hl.post Label.continuous_dir.continuousAt
  have sm := Mat.bisector_smooth ho.dir_ne_zero ho.dir_double
  have r := ((Joint.self dir).pair u).map
    ((Mat.prepend_reg (.const 1) (.const 0) sm).tp.lower le_top)
  have v := r.mm ha
  dsimp only at v
  rw [Mat.bisector_self, Mat.prepend_one, Mat.tp_one, Mat.one_mm] at v
  exact ⟨v, Ev.and ((cv_at q.left 0).eventually (gt_mem_nhds neg))
    ((dir.add u.left).eventually_ne ho.dir_double)⟩

end

/-! ### Repainting a gate -/

variable [Epoch] [Fixture]
  {a : ℋ Addr} {p : ℋ Port} {b : ℋ Bool}
  {f f' : ℋ Film} {d : ℋ ℝ}

omit [Fixture] in
lemma Lit.temp (h : Lit f) : Ev (∀ y, TemporalAt 1 f.g y) := by
  obtain ⟨_, hr⟩ := h.air.regular
  exact hr.mono fun h y => (h y).1.of_le (by decide)

lemma seat_time (ha : Ev (a ∈ board.gates)) : Ev ((seat a).x 0 = gateTime) :=
  (Seated.specs.choose_spec.2.and ha).mono fun h => h.1.time h.2

omit [Fixture] in
lemma frame_proto (a : Addr) [Cur] (ht : Temporal (stationI (seat a).x)) :
    proto.frame a (seat a).x = (seat a).A := by
  simp only [Film.frame, proto, Mat.mm_assoc, Mat.inv_mm_self ht.det_coframe_pos.ne', Mat.mm_one]

lemma frame_joint (h : Twin f f' d)
    (ha : Ev (a ∈ board.gates)) {A : Mat 4} (hc : Cv (seat a).A A)
    {x x' : ℋ (X 4)} (hx : Joint x x' site d) :
    Joint (f.frame a x) (f'.frame a x') A d ∧ Ev (Coframe (f.g x) (f.frame a x)) := by
  constructor
  · have reg := site_temp.coframe_reg.lower (show 1 ≤ _ from le_top)
    have m := (h.value hx).map reg
    have c := (Stage.gate_cv (Seated.center_cv ha)).val.post reg.continuousAt
    have n := site_temp.det_coframe_pos.ne'
    have v := ((Joint.self hc).mm (.self (c.mat_inv n))).mm m
    rw [Mat.mm_assoc, Mat.inv_mm_self n, Mat.mm_one] at v
    exact v
  · evt [h.left.temp, (good ha).coframe] with ht hc
    exact (Coframe.canonical (ht x).temporal).rotate
      (hc.relative (.canonical hc.temporal))

section Print

local notation "L" => optic.label p
local notation "leave" => Seat.center (seat p.gate) L

variable (hp : Ev (board.Prints p b))
include hp

omit [Fixture] in
lemma has_port : Ev (board.HasPort p) := hp.mono fun h => .inr h.1

lemma leave_sound : SoundPose leave := by
  have h := has_port hp
  have g := gate h
  have hr := PreliminarySills.ready_base h
  have e : Ev ((sillPre p.gate).center L = leave) := by
    evt [PreliminarySills.seat_eq g] with hg
    rw [Sill.center, cov, hg.1, hg.2]
    rfl
  have x := (Seated.center_cv g).post X.continuous_tail.continuousAt
  have r := hr.center_cov
  have v := hr.center_lower
  evrw [e] at r; evrw [e] at v
  exact ⟨x.dom.prodMk r, v⟩

omit hp in
def qstar [Cur] (f : Film) (p : Port) (b : Bool) : Query :=
  (printTime b, gateTime, X.tail (f.vertex b), request p b)

/-- In the reference trial, the port hits the desired print vertex by design. So the
backward shot to construct a printing gate just gives back the center launch pose. -/
lemma launch : Short (qstar proto p b) ∧
    Ev (proto.shoot p b = leave) := by
  obtain ⟨C, hc, hi⟩ := Fixture.ink
  have span : ordinary.Dom (printTime b - gateTime) 1 := by
    have v := hi.mono fun h => h.short b
    vdom [v]
  have sh : Short (gateTime, printTime b, leave) := ⟨span, leave_sound hp⟩
  have e : Ev (Ray.flow stationI 0 gateTime (printTime b) leave =
      (X.tail (proto.vertex b), request p b)) := by
    obtain ⟨_, _, hs⟩ := Seated.specs
    evt [hs, hp, hi] with hs hp hi
    obtain ⟨q, hq, he⟩ := hs.print_ray hp
    refine Prod.ext ?_ rfl
    rw [he, (hi.flight b hq).hit]
    rfl
  constructor
  · refine ⟨by change ordinary.Dom (gateTime - printTime b) 1; vdom [span], ?_⟩
    change SoundPose (X.tail (proto.vertex b), request p b)
    evrw [← e]
    exact Fixture.air.sound sh
  · evt [Fixture.air.flows gateTime (printTime b) (leave_sound hp), e] with h e
    have z := h.flow_symm; rw [e] at z; exact z

omit hp [Fixture] in
lemma backward (h : Twin f f' d) (hq : Short (qstar f' p b)) :
    Short (qstar f p b) ∧ ordinary.Dom (f.shoot p b - f'.shoot p b) d := by
  obtain ⟨r, hn, hd, sync, ph⟩ := h.fast
  have v : K.g.Dom (f.vertex b - f'.vertex b) r := ph _
  have u : K.g.Dom (qstar f p b - qstar f' p b) r := by
    have w : K.g.Dom (X.tail (f.vertex b) - X.tail (f'.vertex b)) r :=
      v.clm (X.tailL 3)
    unfold qstar
    vdom +splitProd [w]
  refine ⟨hq.close (by dominance only [hn, u]), ?_⟩
  have m := (sync.left.vary hq hn u).diff
  have n := (sync.compare hq).diff
  have j : K.g.Dom (shoot f.g (qstar f p b) - shoot f'.g (qstar f' p b)) r :=
    by vdom [m, n]
  have e : K.g.Dom (f.shoot p b - f'.shoot p b) r := j.fst
  dominance only [hd, e]

lemma print_proto : Ev (proto.printing p b = seat p.gate) := by
  have hasp := has_port hp
  have g := gate hasp
  evt [(launch hp).2, seat_time g, (good g).coframe,
    (PreliminarySills.ready_base hasp).ok] with e t h hl
  have z : Ray.event gateTime leave = (seat p.gate).x := by rw [← t]; exact X.cons_tail _
  have c : Ray.cov (proto.g (seat p.gate).x) 0 (leave).2 =
      (seat p.gate).A.tp.mv (optic.label p).cov :=
    ((seat p.gate).cov_eq h hl).symm
  simp only [Film.printing, e, z, c, frame_proto _ h.temporal, aim_self hl h]

lemma shoot_cv {A : Mat 4} (hc : Cv (seat p.gate).A A) {l : Label} (hl : Cv L l)
    (h : Lit f) : Cv (f.shoot p b) ((Seat.mk site A).center l) := by
  let S : ℋ Seat := seat p.gate
  have hs : Cv leave ((Seat.mk site A).center l) :=
    ((Seated.center_cv (gate (has_port hp))).post X.continuous_tail.continuousAt).prodMk_nhds
      (Mount.center_limit (c := Seat.mk site A) (c' := @S) hc hl)
  have d := (backward h.twin (launch hp).1).2.cv_zero small
  evrw [(launch hp).2] at d
  simpa using d.add hs

/-- Repainting for print: stability, coframe property, hit accuracy. -/
lemma print_joint (h : Twin f f' d) :
    Joint (f.printing p b).x (f'.printing p b).x site d ∧
    (∃ A, Coframe (flatI site) A ∧ Joint (f.printing p b).A (f'.printing p b).A A d) ∧
    Ev (Coframe (f.g (f.printing p b).x) (f.printing p b).A ∧
        (Ray.flow f.g 0 gateTime (printTime b) ((f.printing p b).center L)).1 =
          X.tail (f.vertex b)) := by
  have port := has_port hp
  have ready := PreliminarySills.ready_base port
  obtain ⟨C, hC, slot⟩ := ready.slot_range
  obtain ⟨l, ⟨ho, _⟩, hl⟩ := exists_cv_mem (Mount.slot_compact hC) slot
  obtain ⟨A, hc, ha₀⟩ := Seated.coframe_cv (gate port)
  let s := Seat.mk site A
  -- Backward shots match (and have limiting pose from the limiting seat).
  obtain ⟨sh, diff⟩ := backward h (backward h.right.twin (launch hp).1).1
  have launch_joint : Joint (f.shoot p b) (f'.shoot p b) (s.center l) d :=
    ⟨shoot_cv hp hc hl h.left, shoot_cv hp hc hl h.right, diff⟩
  have hx : Joint (f.printing p b).x (f'.printing p b).x site d := by
    have e : Ray.event gateTime (s.center l) = site := X.cons_tail _
    have v := launch_joint.map (f := Ray.event gateTime) (by
      unfold CAt Ray.event
      exact (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_fst)).contDiffAt)
    rwa [e] at v
  -- Thus so do the provisional frames and target covectors for aiming.
  obtain ⟨fr, fr_ok⟩ := frame_joint h (gate port) hc hx
  have mom := launch_joint.map (f := Prod.snd) contDiff_snd.contDiffAt
  have nz := len_pos.mp (s.freq_pos ha₀ ho)
  have cov := ((h.value hx).pair ((Joint.self (cv_const (a := 0))).pair mom)).map
    ((Ray.cov_reg site_temp ((Ray.radicand_zero_pos site_temp).mpr nz)).lower le_top)
  dsimp only at cov
  rw [← s.cov_eq ha₀ ho] at cov
  obtain ⟨v, e⟩ := aim_joint fr ha₀ ho hl cov
  refine ⟨hx, ⟨_, ha₀, v⟩, ?_⟩
  -- The provisional frame is corrected by a spatial rotation sending
  -- the desired direction in that frame to this port direction in the diagram.
  -- So after correction the port covector in cylinder coordinates
  -- shoots back out to the desired vertex (up to frequency scaling).
  have flow := h.left.air.flows (printTime b) gateTime sh.sound
  evt [e, fr_ok, flow, ready.ok] with e frame_ok flow ok
  obtain ⟨fr, r, hr, he⟩ := aimed ok frame_ok
    (by rw [Ray.inv_bil_cov frame_ok.temporal (Ray.radicand_nonneg frame_ok.temporal le_rfl _),
      neg_zero]) e.1 e.2
  have z : (f.printing p b).center L = Ray.dil r (f.shoot p b) := by
    apply Prod.ext
    · rfl
    change X.tail ((f.printing p b).A.tp.mv _) = _
    change (f.printing p b).A.tp.mv _ = _ at he
    rw [he, X.tail_smul]
    rfl
  refine ⟨fr, ?_⟩
  rw [z]
  change (Ray.flow _ _ _ _ (Ray.dil _ (Ray.flow _ _ _ _ (qstar f p b).2.2))).1 = _
  rw [flow.symm.flow_dil hr, flow.flow_symm]; rfl

end Print

lemma repaint_time (ha : Ev (a ∈ board.gates)) : Ev ((f.repaint a).x 0 = gateTime) := by
  evt [seat_time ha] with t
  unfold Film.repaint
  split
  · rfl
  · exact t

lemma repaint_printing (hp : Ev (board.Prints p b)) :
    Ev (f.repaint p.gate = f.printing p b) := by
  evt [hp, Designed.board_wf] with hp w
  have h : ∃ d, Sending p.gate d := ⟨(p, b), rfl, hp⟩
  obtain ⟨g, q⟩ := h.choose_spec
  have e := w.print_unique _ _ ⟨_, q⟩ ⟨_, hp⟩ g
  have r := q.2
  rw [e, hp.2] at r
  injection r with r
  rw [Film.repaint, dite_eq_left h, e, ← r]

derive_ev Joint

/-- Repainting is stable to the twin precision d. Also record coframe property and
that repainting independently in `proto` entails no change at all to the reference seat. -/
lemma Twin.paint (h : Twin f f' d)
    (ha : Ev (a ∈ board.gates)) :
    Joint (f.repaint a).x (f'.repaint a).x site d ∧
    (∃ A, Coframe (flatI site) A ∧ Joint (f.repaint a).A (f'.repaint a).A A d) ∧
    Ev (Coframe (f.g (f.repaint a).x) (f.repaint a).A) ∧
    Ev (proto.repaint a = seat a) := by
  by_cases pr : Ev (∃ q, Sending a q)
  · obtain ⟨q, hq⟩ := Ev.exists_iff.mp pr
    have hp := hq.mono fun h => h.2
    obtain ⟨u, v, w⟩ := print_joint hp h
    evrw [← hq.mono fun h => h.1, repaint_printing (f := f) hp,
      repaint_printing (f := f') hp, repaint_printing (f := proto) hp]
    exact ⟨u, v, w.mono And.left, print_proto hp⟩
  · have e (g : ℋ Film) : Ev (g.repaint a = ⟨(seat a).x, g.frame a (seat a).x⟩) := by
      evt [Ev.not_iff.mpr pr] with n
      rw [Film.repaint, dite_eq_right n]
    obtain ⟨A, hc, fr⟩ := Seated.coframe_cv ha
    have x := Joint.self (r := d) (Seated.center_cv ha)
    obtain ⟨u, v⟩ := frame_joint h ha hc x
    evrw [e f, e f', e proto]
    refine ⟨x, ⟨_, fr, u⟩, v, ?_⟩
    evt [temporal] with t
    rw [frame_proto a (t _).temporal]

lemma Lit.data (hf : Lit f) (ha : Ev (a ∈ board.gates)) :
    GoodData f.g (f.repaint a).x (f.repaint a).A := by
  obtain ⟨x, ⟨_, fr, A⟩, frm, _⟩ := hf.twin.paint ha
  exact ⟨hf.temp.mono fun h => h _,
    frm, ⟨_, _, _, fr, hf.tape x.left, A.left⟩⟩

lemma Twin.close (h : Twin f f' d)
    (ha : Ev (a ∈ board.gates)) :
    Sill.Close (gateOn f a) (gateOn f' a) d := by
  obtain ⟨x, ⟨_, _, A⟩, _⟩ := h.paint ha
  apply (h.left.data ha).close h.small _ x.diff A.diff (h.tape x).diff
  evrw [repaint_time (f := f) ha, repaint_time (f := f') ha]
  exact Ev.all rfl

lemma Lit.close (hf : Lit f) (ha : Ev (a ∈ board.gates)) :
    Sill.Close (gateOn f a) (sillPre a) error := by
  have h := hf.twin.close ha
  unfold gateOn at h
  evrw [(hf.twin.paint ha).2.2.2] at h
  exact h

variable {k : ℋ Knob}

lemma print_hit (hk : Legal k) (hp : Ev (board.Prints p b)) :
    Ev (Ray.event (printTime b) (Ray.flow (host k) 0 gateTime (printTime b)
      ((gateOn (trial k) p.gate).center (optic.label p))) = (trial k).vertex b) := by
  have ha := gate (has_port hp)
  have hf := trial_lit hk
  evt [(hf.data ha).make_coframe, repaint_printing (f := trial k) hp,
    (print_joint hp hf.twin).2.2] with e pr hit
  have e' : (gateOn (trial k) p.gate).center (optic.label p) =
      ((trial k).printing p b).center (optic.label p) := by
    rw [gateOn, center, make_x, cov, e, pr]; rfl
  rw [e']
  change X.cons _ (Ray.flow (trial k).g _ _ _ _).1 = _
  rw [hit.2]; exact X.cons_tail ((trial k).vertex b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial
