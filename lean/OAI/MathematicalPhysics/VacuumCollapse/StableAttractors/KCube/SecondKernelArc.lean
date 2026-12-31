module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Routes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelCompact
import Mathlib.MeasureTheory.Function.JacobianOneDim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot

/-!
# Playing on the compactified arc

Internal to Cubes. Use the estimates of
`Compact` to follow rays all the way to the past end and integrate the
source over finite intervals of compactified time. For a `Piano`:

* `tuck`: change of coordinates. `wind` is the physical ray field
  in those coordinates (up to clock, `dtuck`); `float` its flow.
* `song`: compactified expression for the incoming solution.
* `Leg`, `Loft`: central geometry. Compactified rays from fair
  launches reach to height zero (`reaches`).
* Stable construction of song on such a leg gives chord bounds
  (`sings`); and from any corner, near any loft point and at positive
  height, still get up to the lobby (`shine`) and thus can identify
  song with the actual solution (`play`).
* `melody`: back to physical coordinates, incoming solution has
  chord bounds on forward sky.

Also get past boundary information for use in Coda:

* `limits`: each corner solution tends to zero even along the
  central rays.
* `tail`: compactness; a thicker tail tube covers a neighborhood
  of each compactified limit (at positive heights).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

open Beat.Extensions
open scoped Est

open Station Beat Wedge Ray Cyl Source ER Listening Gauge
open scoped Accelerate FastAdditive Aug.SpectralMemo

variable {c : Config} {s : Station c} {τ : Gap} {R : ℝ}
variable {p : Key c} {u : ℋ (Cube (Key c))}

/-! ## Hamilton field in compactified variables -/

def wind (p : Key c) (h : ℝ) : Phase 3 → Phase 3 :=
  hamil (fun z => compact false p (h, z))

theorem Piano.gale [c.Ready] (P : Piano τ p R u) {x} (hx : Safe p.s x) :
    Chord τ 39 (fun i j => Function.uncurry (wind (u i j))) x
      (Function.uncurry (wind p)) :=
  (P.sheet hx false).hamilton le_rfl

/-- Compactification of extended phase. -/
def tuck (s : Station c) (z : Z) : Tip :=
  (tick s z.time, uncomPhase focus s.v 0 z.time z.phase)

def showZ (s : Station c) (x : Tip) : Z :=
  Z.ofPhase (zoom s x).1 (zoom s x).2

lemma tuck_reg (s : Station c) (z) : CAt ⊤ (tuck s) z := by
  have h : CAt ⊤ (tick s) z.time := by unfold tick; est
  have a := (uncomPhase_reg focus s.v 0 _).bafter (Z.reg_in z) rfl
  exact (h.bafter (Z.reg_in z).fst rfl).prodMk a

lemma show_reg {x} (hx : 0 < x.1) : CAt ⊤ (showZ s) x :=
  (Z.reg_out _).bafter (zoom_reg hx) rfl

lemma lens_tuck (s : Station c) (z : Z) : lens s z.time (tuck s z).2 = z.phase :=
  frame_un ..

lemma tuck_lens (s : Station c) (t) (z) :
    tuck s (Z.ofPhase t (lens s t z)) = (tick s t, z) := by
  have hd := depth_pos s.v 0 t
  simp [tuck, lens, uncomPhase, dilPhase, Listening.frame, pos, dil_inv_dil hd, dil_dil_inv hd]

lemma dtick (s : Station c) (t) :
    HasDerivAt (tick s) (freq s * tick s t) t := by
  unfold tick
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (freq s)).exp

variable [c.Ready]

lemma zoom_tuck (hs : s.Good) (z : Z) : zoom s (tuck s z) = (z.time, z.phase) := by
  simp only [zoom, show (tuck s z).1 = tick s z.time from rfl, past_tick hs, lens_tuck]

lemma show_tuck (hs : s.Good) (z) : showZ s (tuck s z) = z := by
  rw [showZ, zoom_tuck hs]
  exact Z.ofPhase_phase

lemma tuck_show (hs : s.Good) {x : Tip} (hx : 0 < x.1) : tuck s (showZ s x) = x := by
  change tuck s (Z.ofPhase (past s x.1) (lens _ _ _)) = _
  rw [tuck_lens, tick_past hs hx]

private lemma through_lens (hs : p.s.Good) {t : ℝ} {q : Phase 3}
    (hg : Ray.Good p.s.glass 0 t (lens p.s t q)) :
    Moves (Function.uncurry (lens p.s)) (t, q)
      (1, (freq p.s * tick p.s t) • wind p (tick p.s t) q)
      (lens p.s t q) (rhs p.s.glass 0 t (lens p.s t q)) := by
  -- Use the comoving chart to pull back the Hamilton vector field.
  let φ := com focus p.s.v 0
  have hc (y : Phase 3) : ChartAt 1 φ (event t y) := chart_com ..
  have e : cot φ = lens p.s := funext fun _ => funext fun _ => cot_com_at ..
  rw [← e] at hg
  have hm := hg.metric.of_le (show (1:ℕ∞) ≤ 2 by decide)
  have hr := hg.rad
  rw [(hc q).event_cot] at hm hr
  have d := (hc q).rhs_map (μ := 0) hm contDiffAt_const hr
  let h := tick p.s t
  let b := freq p.s * h
  let G := pullMetric φ p.s.glass
  -- Account for change of clock.
  suffices hv : rhs G 0 t q = b • wind p h q by
    rw [← hv, ← e]
    exact ⟨(hc q).cot_reg.diff le_rfl, rfl, d⟩
  -- Compare Third.Wedge.Hamilton (there: further homogeneity reduction).
  have hx : H G 0 t =ᶠ[𝓝 q] b • fun y => compact false p (h, y) := by
    filter_upwards [((hc q).reg.continuousAt.comp
      (event_reg _ _).right.continuousAt).eventually hm.eventually_temporal] with y hy
    refine ((hc y).H_pull hy 0).trans ?_
    have ht : X.tail (pd 0 φ (event t y)) = dilator p.s.v (cot φ t y).1 := by
      rw [pd_com_time, X.tail_cons, show com focus p.s.v 0 = φ from rfl, ← (hc y).event_cot]
      ext i
      cases i using Fin.cases <;>
        simp [event, dilator, αs, ← mul_assoc, mul_div_cancel₀ _ hs.source.pos.ne']
    have hb : cone p.s (h, y) ≠ 0 := (mul_pos (positive hs) (tick_pos ..)).ne'
    rw [ht, e, Pi.smul_apply, smul_eq_mul, compact_over false rfl (tick_pos ..),
      show b = cone p.s (h, y) from rfl, mul_div_cancel₀ _ hb]
    simp [zoom, h, past_tick hs, raw, blow, H]
  unfold rhs wind hamil pd
  rw [hx.fderiv_eq, fderiv_const_smul_field]
  ext <;> simp

variable {z : Z}

/-- The ray field in compact coordinates, including the clock factor. -/
lemma dtuck (hs : p.s.Good) (hg : Ray.Good p.s.glass 0 z.time z.phase) :
    let x := tuck p.s z
    fderiv ℝ (tuck p.s) z (z.ray p.s.glass) =
      cone p.s x • (1, wind p x.1 x.2) := by
  intro x
  let b := cone p.s x
  let v := wind p x.1 x.2
  have h := through_lens hs (q := x.2) (by rw [lens_tuck]; exact hg)
  rw [lens_tuck] at h
  have i := Moves.id (z.time, x.2) (1, b • v)
  -- Tucking after lens: on one hand tuck sees the ray field (by `h`),
  -- on the other the composition is just tick on the first coordinate.
  have a := (((i.fst.cons h.fst).pair h.snd).change Z.ofPhase_phase rfl).trans
    (.of_diff ((tuck_reg p.s z).diff le_top))
  have m := (i.fst.trans (.of_deriv (dtick p.s z.time))).pair i.snd
  rw [Prod.smul_mk, smul_eq_mul, mul_one]
  exact a.eq m (.of_forall fun y => tuck_lens p.s y.1 y.2)

/-! ## Trailing the ray to height zero -/

lemma tick_mono (hs : s.Good) : StrictMono (tick s) :=
  fun _ _ h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (positive hs))

def trail (s : Station c) (z : Z) (h : ℝ) : Tip :=
  tuck s (z.atTime s.glass (past s h))

lemma trail_time (hs : s.Good) (z) {h} (hh : 0 < h) : (trail s z h).1 = h := by
  simp [trail, tuck, tick_past hs hh]

lemma trail_now (hs : s.Good) (z) :
    trail s z (tuck s z).1 = tuck s z := by
  simp only [trail, show (tuck s z).1 = tick s z.time from rfl, past_tick hs, Z.atTime_time]

lemma earlier (hs : s.Good) {h} (hh : 0 < h) (ht : h ≤ (tuck s z).1) :
    past s h ≤ z.time :=
  (tick_mono hs).le_iff_le.mp (by rw [tick_past hs hh]; exact ht)

lemma safe_flying (hs : s.Good) (hz : Flying s z) : Safe s (tuck s z) := by
  refine Or.inr ⟨tick_pos .., ?_⟩
  rw [zoom_tuck hs]
  exact ⟨hs.airGap_tube hz.pilot.inside.le, hz.pilot.ne⟩

lemma flying_earlier (hs : s.Good) (hz : Flying s z) {t} (ht : t ≤ z.time) :
    Flying s (z.atTime s.glass t) := by
  rw [Flying, Z.time_atTime, Z.phase_atTime]
  exact hz.pilot.advance hs (ht.trans_lt (hz.gt hs))

lemma dtrail (hs : p.s.Good) (hz : Flying p.s z) {h} (hh : 0 < h)
    (ht : h ≤ (tuck p.s z).1) :
    HasDerivAt (fun t => (trail p.s z t).2) (wind p h (trail p.s z h).2) h := by
  have hf := hz.can_lt hs ((earlier hs hh ht).trans_lt (hz.gt hs))
  have hd := ((tuck_reg p.s _).diff le_top).hasFDerivAt.comp_hasDerivAt _ hf.hasDerivAt
  rw [dtuck hs (by simpa using hf.seg.flows.good)] at hd
  have dp : HasDerivAt (past p.s) _ h := (Real.hasDerivAt_log hh.ne').div_const (freq p.s)
  have hx := hd.scomp h dp
  change HasDerivAt (trail p.s z) (_ • (cone p.s (trail p.s z h) •
    (1, wind p (trail p.s z h).1 _))) h at hx
  rw [cone, trail_time hs z hh, smul_smul] at hx
  rw [show h⁻¹ / freq p.s * (freq p.s * h) = 1 by field_simp [(positive hs).ne'], one_smul] at hx
  exact hx.snd

lemma positive_interval {h h' t : ℝ} (hh : 0 < h) (ht : h ≤ h') (ha : t ∈ uIcc h' h) :
    0 < t ∧ t ≤ h' :=
  (uIcc_of_ge ht ▸ ha : t ∈ Icc h h').imp_left (lt_of_lt_of_le hh)

def float (p : Key c) (x : Tip) (h : ℝ) : Tip :=
  (h, Ode.flow (wind p) x.1 h x.2)

omit [c.Ready] in
lemma float_self (p : Key c) (x : Tip) : float p x x.1 = x := by simp [float]

abbrev Floats (p : Key c) (x : Tip) (b : ℝ) := Ode.Flows (wind p) x.1 b x.2

/-- Compact ray segment, safe through the closed interval. -/
structure Leg (p : Key c) (x : Tip) (b : ℝ) : Prop where
  ok : Floats p x b
  safe (t) : t ∈ uIcc x.1 b → Safe p.s (float p x t)

lemma float_trail (hs : p.s.Good) (hz : Flying p.s z)
    {h} (hh : 0 < h) (ht : h ≤ (tuck p.s z).1)
    (hf : Floats p (tuck p.s z) h) :
    float p (tuck p.s z) h = trail p.s z h := by
  apply Prod.ext (trail_time hs z hh).symm
  exact hf.flow_of_sol (z := fun t => (trail p.s z t).2)
    (fun r hr =>
      let ha := positive_interval hh ht hr
      (dtrail hs hz ha.1 ha.2).hasDerivWithinAt)
    (by rw [trail_now hs])

lemma float_tick (hs : p.s.Good) (hz : Flying p.s z) {t} (ht : t ≤ z.time)
    (hf : Floats p (tuck p.s z) (tick p.s t)) :
    float p (tuck p.s z) (tick p.s t) = tuck p.s (z.atTime p.s.glass t) := by
  rw [float_trail hs hz (tick_pos ..) ((tick_mono hs).monotone ht) hf, trail, past_tick hs]

namespace Piano
variable (P : Piano τ p R u)
include P

lemma regular {x} (hx : Safe p.s x) : Ode.Regular (wind p) x.1 x.2 :=
  Ode.regular_of_contDiffAt (P.gale hx).reg (by norm_num)

lemma flow_pos (hz : Flying p.s z) {h} (hh : 0 < h) (ht : h ≤ (tuck p.s z).1) :
    Floats p (tuck p.s z) h := by
  refine ⟨fun t => (trail p.s z t).2, fun r hr => ?_, by simp only [trail_now P.good]⟩
  obtain ⟨hr', hr''⟩ := positive_interval hh ht hr
  have a : Safe p.s (trail p.s z r) :=
    safe_flying P.good (flying_earlier P.good hz (earlier P.good hr' hr''))
  exact ⟨by simpa only [trail_time P.good z hr'] using! P.regular a,
    (dtrail P.good hz hr' hr'').hasDerivWithinAt⟩

lemma float_ray (hz : Flying p.s z) {t} (ht : t ≤ z.time) :
    float p (tuck p.s z) (tick p.s t) = tuck p.s (z.atTime p.s.glass t) :=
  float_tick P.good hz ht (P.flow_pos hz (tick_pos ..) ((tick_mono P.good).monotone ht))

/-- Extension of a central ray to height zero. -/
theorem reaches (hz : Flying p.s z) (hn : Fair p.s z) :
    Leg p (tuck p.s z) 0 := by
  let q := p.s.flake z.time z.phase
  let x := tuck p.s z
  have hx : 0 < x.1 := tick_pos ..
  have ha : Safe p.s (0, q) := Or.inl ⟨_, rfl,
    P.good.flake_neg (hz.pilot.tube_mem P.good) hz.pilot.ne hn⟩
  let zt := fun h => (trail p.s z h).2
  have hl : Tendsto zt (𝓝[>] 0) (𝓝 q) := by
    have hf := (P.good.frost_limit (hz.pilot.tube_mem P.good) hz.pilot.ne hn).comp
      (past_limit P.good)
    exact hf.congr' (Eventually.of_forall fun h => by simp [zt, trail, tuck, Station.frost])
  -- Flow computed at positive heights accumulates at a regular point;
  -- this gives flow existence right up to zero.
  have he : ∀ᶠ h in 𝓝[>] 0, Ode.Flows (wind p) x.1 h x.2 ∧
      Ode.flow (wind p) x.1 h x.2 = zt h := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with h hp ht
    have hf := P.flow_pos hz hp (le_of_lt ht)
    exact ⟨hf, congrArg Prod.snd (float_trail P.good hz hp (le_of_lt ht) hf)⟩
  have hf := Ode.flows_of_frequently (P.regular ha)
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hl).frequently he.frequently)
  have h0 : Ode.flow (wind p) x.1 0 x.2 = q :=
    tendsto_nhds_unique (hf.hasDerivAt.continuousAt.continuousWithinAt.tendsto
      |>.congr' (he.mono fun _ h => h.2)) hl
  refine ⟨hf, fun r hr => ?_⟩
  have hr' := (uIcc_of_ge hx.le ▸ hr : r ∈ Icc 0 x.1)
  rcases hr'.1.eq_or_lt with e|hp
  · subst r; simpa only [← h0] using! ha
  rw [float_trail P.good hz hp hr'.2 (hf.mono hr)]
  exact safe_flying P.good (flying_earlier P.good hz (earlier P.good hp hr'.2))

end Piano

/-! ## Primitive -/

open MeasureTheory

def integrand (p : Key c) (y : Tip × ℝ) :=
  y.1.1 * compact true p (float p y.1 (y.1.1 * y.2))

/-- Primitive down to zero, using the flow. -/
def song (p : Key c) (x : Tip) :=
  ∫ t in Icc (0:ℝ) 1, integrand p (x, t)

omit [c.Ready] in
lemma song_eq (p : Key c) (x) :
    song p x = ∫ t in 0..x.1, compact true p (float p x t) := by
  dsimp only [song, integrand]
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left (fun t => compact true p (float p x t)),
    mul_zero, mul_one]

abbrev Key.y (p : Key c) := p.s.incoming (p.s.unstableField p.x)

lemma source_varH (hs : p.s.Good) (hz : Flying p.s z) :
    -varH p.s.orbit.pull (p.s.unstableField p.x) z =
    cone p.s (tuck p.s z) * compact true p (tuck p.s z) := by
  have hp := tick_pos p.s z.time
  have hc : 0 < cone p.s (tuck p.s z) := mul_pos (positive hs) hp
  rw [compact_over true rfl hp, mul_div_cancel₀ _ hc.ne', zoom_tuck hs]
  simp only [raw, Z.event_phase, blow]
  have hx : Temporal (p.s.glass z.1) := (temporal_clear (hz.clear hs)).temporal
  rw [note_eq (p := z.2) (w := p.w z.1) hx hz.pilot.ne (unpack_symm _)]
  rw [varH, neg_div, neg_neg]; rfl

lemma song_y (hs : p.s.Good) (hz : Flying p.s z)
    (hok : Floats p (tuck p.s z) 0) :
    song p (tuck p.s z) = p.y z := by
  let x := tuck p.s z
  have ht : 0 < x.1 := tick_pos ..
  have he : tick p.s '' Iic z.time = Ioc 0 x.1 := by
    ext y
    constructor
    · rintro ⟨t, h, rfl⟩
      exact ⟨tick_pos .., (tick_mono hs).monotone h⟩
    · rintro ⟨h, h'⟩
      exact ⟨_, earlier hs h h', tick_past hs h⟩
  rw [song_eq, intervalIntegral.integral_of_le ht.le, ← he,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Iic
      (fun t _ => (dtick p.s t).hasDerivWithinAt) ((tick_mono hs).monotone.monotoneOn _)]
  apply setIntegral_congr_fun measurableSet_Iic
  intro t h
  have hm := mem_uIcc_of_ge (tick_pos _ t).le ((tick_mono hs).monotone h)
  dsimp only
  rw [source_varH hs (flying_earlier hs hz h),
    float_tick hs hz h (hok.mono hm)]
  simp [cone, tuck]

/-! ## Chords for compact trajectories -/

variable {x : Tip} {b : ℝ}

omit [c.Ready] in
lemma Leg.mono (h : Leg p x b) {a} (ha : a ∈ uIcc x.1 b) : Leg p x a :=
  ⟨h.ok.mono ha, fun _ hr => h.safe _ (uIcc_subset_uIcc left_mem_uIcc ha hr)⟩

omit [c.Ready] in
lemma Leg.move (h : Leg p x b) {a a'} (ha : a ∈ uIcc x.1 b) (ha' : a' ∈ uIcc x.1 b) :
    Leg p (float p x a) a' ∧ float p (float p x a) a' = float p x a' := by
  have hf := (h.mono ha).ok
  have hg := (h.mono ha').ok
  refine ⟨⟨hf.change hg, fun r hr => ?_⟩, Prod.ext rfl (hf.flow_change hg)⟩
  have hx := uIcc_subset_uIcc ha ha' hr
  simpa only [float, hf.flow_change (h.ok.mono hx)] using! h.safe r hx

lemma toward_zero (a : ℝ) {t} (ht : t ∈ Icc (0:ℝ) 1) : a*t ∈ uIcc a 0 := by
  rw [uIcc_comm, ← segment_eq_uIcc, segment_eq_image]
  exact ⟨t, ht, by simp [mul_comm]⟩

namespace Piano
variable (P : Piano τ p R u)
include P

lemma cross (h : Leg p x b) {y : ℋ Tip} {t : ℋ ℝ}
    (hy : Cv y x) (ht : Cv t b) (i j) :
    Ev (Floats (u i j) y t) ∧ Cv (float (u i j) y t) (float p x b) := by
  have hv := hy.fst_nhds.prodMk_nhds (ht.prodMk_nhds hy.snd_nhds)
  obtain ⟨he, hf⟩ := follow (by norm_num) h.ok (fun _ hr => (P.gale (h.safe _ hr)).corner i j)
  exact ⟨(he _ hv :), (ht.prodMk_nhds (hf _ hv).val :)⟩

theorem sings (h : Leg p x 0) :
    Chord τ 12 (fun i j => song (u i j)) x (song p) := by
  refine Chord.integral (u := fun i j => integrand (u i j)) (f := integrand p)
    isCompact_Icc ?_
  intro t ht
  have ht' := toward_zero x.1 ht
  have l := h.mono ht'
  have hf := ride (k := 18) l.ok (fun _ hr => (P.gale (l.safe _ hr)).lower (by norm_num))
  have ha : CAt 18 (fun y => (y.1.1, y.1.1*y.2, y.1.2)) (x, t) := by est
  have a := Chord.fixed (τ := τ) ha
  have g := ((a.snd.fst.lower (by norm_num)).prod (a.seq hf)).seq (l := 14)
    ((P.sheet (h.safe _ ht') true).lower (by norm_num))
  exact ((a.fst.lower (by norm_num)).prod g).post (l := 12)
    (g := fun y => y.1*y.2) (by est)

end Piano

/-! ## Transverse access to the lobby -/

omit [c.Ready] in
lemma tuck_of {r : Station c} (he : r.v = s.v) : tuck r = tuck s := by
  unfold tuck tick freq
  rw [he]

lemma joins (hs : p.s.Good) {w : Z} (hz : Flying p.s z)
    (ht : (tuck p.s w).1 < b) (hok : Floats p (tuck p.s w) b)
    (he : tuck p.s z = float p (tuck p.s w) b) :
    w.time ≤ z.time ∧ z.Joins p.s.glass p.s.clear w := by
  have h : w.time ≤ z.time := (tick_mono hs).le_iff_le.mp
    (ht.le.trans_eq (congrArg Prod.fst he.symm))
  refine ⟨h, hz.can_lt hs (h.trans_lt (hz.gt hs)), ?_⟩
  apply Function.LeftInverse.injective (show_tuck hs)
  rw [← float_tick hs hz h (by rw [he]; exact hok.symm), he]
  exact Prod.ext rfl hok.flow_symm

namespace Piano
variable (P : Piano τ p R u)
include P

/-- In a corner geometry we may return from a ray state compactly close
to the past end of a leg. By segment stability reach up to near the
future end (which is at finite physical time); then if this new point
flies, `float_tick` identifies the physical segment back. -/
lemma lift (leg : Leg p (tuck p.s z) b) (ht : b < (tuck p.s z).1)
    {w : ℋ Z} (hw : Cv (tuck p.s w) (float p (tuck p.s z) b)) (i j) :
    ∃ v : ℋ Z, Cv v z ∧ Ev (Flying (u i j).s v →
      w.time ≤ v.time ∧ v.Joins (u i j).s.glass (u i j).s.clear w) := by
  obtain ⟨leg', e⟩ := leg.move right_mem_uIcc left_mem_uIcc
  obtain ⟨hok, hc⟩ := P.cross leg' hw cv_const i j
  rw [e, float_self] at hc
  have hv := hc.post (show_reg (s := p.s) (tick_pos ..)).continuousAt
  rw [show_tuck P.good] at hv
  refine ⟨_, hv, ?_⟩
  evt [Cv.ev hw.fst_nhds (gt_mem_nhds ht), hok, P.corner i j] with ht hok h
  intro hz
  apply joins h.1 hz (b := (tuck p.s z).1)
  · rwa [tuck_of h.2]
  · rwa [tuck_of h.2]
  · rw [tuck_of h.2]
    exact tuck_show P.good (tick_pos ..)

lemma launch (hz : Beat.Launch R z) (hn : Fair p.s z)
    {w : ℋ Z} (hw : Cv w z) (i j) :
    Ev (Beat.Launch R w ∧ Fair (u i j).s w) := by
  have hx := (flying_iff.mp (hz.flying P.good P.lobby)).2
  have hf := (P.finite _ (P.good.airGap_tube hx.le)).corner i j _ hw.fst_nhds
  have ht := hz.temporal P.good P.lobby
  have h : CAt ⊤ (fun y => y.1.skyFrame.slice.tp.mv y.2) (p.s.glass z.1, z.2) :=
    CAt.mv (CAt.tp ((Mat.slice_reg _).bafter (ht.skyFrame_reg.bafter contDiffAt_fst rfl) rfl))
      contDiffAt_snd
  have hs : Cv (w.sky (u i j).s.glass) (z.sky p.s.glass) :=
    hw.fst_nhds.prodMk_nhds (Cv.post (hf.val.fst_nhds.prodMk_nhds hw.snd_nhds) h.continuousAt)
  have hi := P.lobby.inlet_persist P.good (P.cvg i j)
    ((P.corner i j).mono And.left) ((P.corner i j).mono And.right)
    ((hz.fair_iff P.good P.lobby).mp hn) hs
  evt [hw.ev hz.near, P.corner i j, P.audience i j, hi] with h c l i
  exact ⟨h, (h.fair_iff c.1 l).mpr i⟩

end Piano

/-! ## The loft -/

/-- Point on a backward leg from a fair launch, strictly below
the launch height (possibly at height zero). -/
def Loft (p : Key c) (R : ℝ) (x : Tip) : Prop :=
  ∃ z b, Beat.Launch R z ∧ Fair p.s z ∧
    0 ≤ b ∧ b < (tuck p.s z).1 ∧ x = float p (tuck p.s z) b

namespace Piano
variable (P : Piano τ p R u)
include P

lemma loft (hz : ForwardSky p.s R z) : Loft p R (tuck p.s z) := by
  obtain ⟨t, h, hi⟩ := hz
  let w := z.atTime p.s.glass t
  have hw : Flying p.s w := h.launch.flying P.good P.lobby
  have hn := (h.launch.fair_iff P.good P.lobby).mpr hi
  have ht : z.time < w.time := by simpa [w] using! h.1
  refine ⟨w, _, h.launch, hn, (tick_pos ..).le, tick_mono P.good ht, ?_⟩
  rw [P.float_ray hw ht.le, h.can.joins.symm.lands]

lemma path (hx : Loft p R x) : Leg p x 0 ∧
    ∀ t ∈ uIcc x.1 0, Loft p R (float p x t) := by
  obtain ⟨z, b, hz, hn, hb, ht, rfl⟩ := hx
  have l := P.reaches (hz.flying P.good P.lobby) hn
  have ha := mem_uIcc_of_ge hb ht.le
  refine ⟨(l.move ha right_mem_uIcc).1, fun t (h : t ∈ uIcc b 0) => ?_⟩
  have m := uIcc_subset_uIcc ha right_mem_uIcc h
  rw [uIcc_of_ge hb] at h
  exact ⟨z, t, hz, hn, h.1, h.2.trans_lt ht, (l.move ha m).2⟩

lemma safe (hx : Loft p R x) : Safe p.s x := by
  simpa only [float_self] using (P.path hx).1.safe _ left_mem_uIcc

/-- Even near the past end of a central leg, we can get to the lobby
in any corner geometry. -/
lemma shine (hx : Loft p R x) {w : ℋ Z} (hw : Cv (tuck p.s w) x) (i j) :
    Ev (ForwardSky (u i j).s R w) := by
  obtain ⟨z, b, hz, hn, hb, ht, rfl⟩ := hx
  have l := P.reaches (hz.flying P.good P.lobby) hn
  obtain ⟨v, hv, e⟩ := P.lift (l.mono (mem_uIcc_of_ge hb ht.le)) ht hw i j
  evt [P.launch hz hn hv i j, e, P.corner i j, P.audience i j] with h e c a
  obtain ⟨ht, g⟩ := e (h.1.flying c.1 a)
  exact h.1.forward c.1 a g ht h.2

/-- Identify incoming with the song of that geometry. -/
lemma play (hx : Loft p R x) {w : ℋ Z} (hw : Cv (tuck p.s w) x) (i j) :
    Ev ((u i j).y w = song (u i j) (tuck p.s w)) := by
  evt [P.shine hx hw i j, (P.cross (P.path hx).1 hw cv_const i j).1,
    P.corner i j, P.audience i j] with h g c a
  rw [← tuck_of c.2] at g ⊢
  exact (song_y c.1 (h.flying c.1 a) g).symm

lemma played (hx : Loft p R x) {y : ℋ Tip} (hy : Cv y x) (i j) :
    Ev (∀ᶠ a in 𝓝 y, ∀ z, tuck p.s z = a → (u i j).y z = song (u i j) a) := by
  refine Spillover.germ (y := y) (a := x)
    (p := fun a => ∀ z, tuck p.s z = a → (u i j).y z = song (u i j) a)
    (fun a ha => Ev.forall_iff.mpr fun w => Ev.imp_iff.mpr fun e => ?_) hy
  evt [P.play hx (Cv.congr_ev ha (e.mono Eq.symm)) i j, e] with h e
  rwa [← e]

theorem played_germ (hx : Loft p R x) {w : ℋ Z} (hw : Cv (tuck p.s w) x) (i j) :
    Ev ((u i j).y =ᶠ[𝓝 w] song (u i j) ∘ tuck p.s) := by
  evt [P.played hx hw i j] with h
  exact ((tuck_reg _ _).continuousAt.eventually h).mono fun z g => g z rfl

theorem melody (hz : ForwardSky p.s R z) :
    Chord τ 10 (fun i j => (u i j).y) z p.y := by
  have h := P.sings (P.path (P.loft hz)).1
  have a := (Chord.fixed ((tuck_reg p.s z).lower le_top)).seq (l := 10) h
  refine (a.ref ?_).congr (fun w hw i j =>
    P.play (P.loft hz) (hw.post (tuck_reg p.s z).continuousAt) i j)
  exact (hz.near P.good P.lobby).mono fun _ h =>
    (song_y P.good (h.flying P.good P.lobby) (P.path (P.loft h)).1.ok).symm

/-! ## Compactness of the tucked tail -/

lemma float_cv (leg : Leg p x b) {y : ℋ Tip} {h : ℋ ℝ}
    (hy : Cv y x) (hh : Cv h b) :
    Cv (float p y h) (float p x b) := by
  refine Cv.congr_ev (P.cross leg hy hh none none).2 ?_
  evt [P.center] with e
  rw [e]

lemma tuck_limit (hz : ForwardSky p.s R z) :
    Tendsto (tuck p.s ∘ z.atTime p.s.glass) atBot (𝓝 (float p (tuck p.s z) 0)) := by
  have ht : Tendsto (tick p.s) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (positive P.good))
  have leg := (P.path (P.loft hz)).1
  have h : ContinuousAt (float p (tuck p.s z)) 0 :=
    continuousAt_id.prodMk leg.ok.hasDerivAt.continuousAt
  apply (h.tendsto.comp ht).congr'
  filter_upwards [eventually_le_atBot z.time] with t ht
  exact P.float_ray (hz.flying P.good P.lobby) ht

theorem limits {S : Set Z} (hc : IsCompact S) (hu : ∀ z ∈ S, ForwardSky p.s R z)
    (i j) : Ev (∀ z ∈ S, Tendsto ((u i j).y ∘ z.atTime p.s.glass) atBot (𝓝 0)) := by
  refine Ev.forall_iff.mpr fun w => Ev.imp_iff.mpr fun hw => ?_
  obtain ⟨z, hz, h⟩ := exists_cv_mem hc hw
  obtain ⟨leg, path⟩ := P.path (P.loft (hu z hz))
  have hx := path 0 right_mem_uIcc
  have hf := P.float_cv leg (h.post (tuck_reg p.s z).continuousAt) cv_const
  have a := ((P.sings (P.path hx).1).corner i j _ hf).uc 0 (by norm_num)
  -- Spillover gives agreement with song near the endpoint at height zero
  -- even as that endpoint (along the central station's rays) varies.
  evt [hw, a, P.played hx hf i j] with hw a e
  have t := P.tuck_limit (hu w hw)
  have hl := a.continuousAt.tendsto.comp t
  rw [show song (u i j) (float p (tuck p.s w) 0) = 0 by simp [song_eq, float]] at hl
  exact hl.congr' ((t.eventually e).mono fun _ g => (g _ rfl).symm)

theorem tail {S U : Set Z} {r t : ℝ} (hc : IsCompact S)
    (hu : ∀ z ∈ S, ForwardSky p.s R z ∧ r < z.time)
    (hs : S ⊆ interior U) (ht : r < t)
    {w : ℋ Z} (hw : Ev (w ∈ tailTube p.s S r)) :
    ∃ x, Loft p R x ∧ Cv (tuck p.s w) x ∧
      ∀ v : ℋ Z, Cv (tuck p.s v) x → Ev (v ∈ tailTube p.s U t) := by
  obtain ⟨f, h⟩ := Ev.exists_iff.mp hw
  obtain ⟨z, hz, hf⟩ := exists_cv_mem hc (h.mono And.left)
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp (h.mono And.right)
  have mono := tick_mono P.good
  have hm : Ev (tick p.s q ∈ Icc 0 (tick p.s r)) := hq.mono fun h =>
    ⟨(tick_pos ..).le, mono.monotone h.1⟩
  obtain ⟨b, hb, hc⟩ := exists_cv_mem isCompact_Icc hm
  obtain ⟨hz', hr⟩ := hu z hz
  have ha := hb.2.trans_lt (mono hr)
  obtain ⟨leg, path⟩ := P.path (P.loft hz')
  have mem := mem_uIcc_of_ge hb.1 ha.le
  refine ⟨_, path b mem, ?_, fun v hv => ?_⟩
  · refine Cv.congr_ev (P.float_cv (leg.mono mem)
      (hf.post (tuck_reg p.s z).continuousAt) hc) ?_
    evt [h, hq] with h hq
    obtain ⟨hf, hgt⟩ := hu f h.1
    rw [P.float_ray (hf.flying P.good P.lobby) (hq.1.trans hgt.le), hq.2]
  · obtain ⟨g, hg, he⟩ := P.lift (leg.mono mem) ha hv none none
    evt [hg.ev (hz'.near P.good P.lobby), he, P.center,
      hg.ev (mem_interior_iff_mem_nhds.mp (hs hz)),
      Cv.ev hv.fst_nhds (gt_mem_nhds (hb.2.trans_lt (mono ht)))] with k e k0 u' ht
    rw [k0] at e
    exact ⟨g, u', _, (mono.lt_iff_lt.mp ht).le, (e (k.flying P.good P.lobby)).2.lands⟩

end Piano

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube
