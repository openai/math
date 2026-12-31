module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe.ThirdTuneEmulsion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeatFrame

/-!
# Reading off the probe path

Here and in `Enlargement` we use the stability along the
actual path in `Emulsion`. Here we deduce results for
`ProbeFlight` (e.g., spatial Jacobian lower bound), the
trace relative to nominal casts (including matching the
velocity near detection), radial approximation on short
times after launch. `Enlargement` gives grid placement of
the actual launch data; `ProbeAPI` assembles results.
For transfer formulas among the different frames and
pitches see `Projection`.

As in `Emulsion`, time is aligned to detection at u;
launch at t₀, print-relative times t - t₀.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe

set_option autoImplicit false

noncomputable section

open Ray Cyl Wedge Kit Gauge Set Target PhotoRay
open scoped Accelerate

local infix:50 " ≲ " => ordinary.Dom
open Ep renaming gateTime → u
open Target renaming launch → t₀

variable [Epoch]

section
variable [Cur] (P : Fifth.Probe)

lemma socket_shift (i : ℤ) :
    (socket P).x + step i = (sillAt (detAddr P) i).x := by
  simp [sillAt, socket, step, Sill.shift]

lemma socket_cov (h : (socket P).Normal g0I)
    (e : event u (detector P) = (socket P).x) (i : ℤ) :
    Ray.momentum g0I 0 u (detector P) =
      (freq (tone P))⁻¹ • (sillAt (detAddr P) i).cov ghost := by
  unfold Ray.momentum
  rw [e, ← tune]
  have q : (sillAt (detAddr P) i).cov ghost = (socket P).cov ghost := by
    simp [sillAt, socket, Sill.cov, Sill.coframe_shift]
  have z : (socket P).cov ghost = cov (g0I (socket P).x) 0 (tone P).2 :=
    Seat.cov_eq ⟨(socket P).x, (socket P).coframe⟩ h.frame ghost_ok
  have f : 0 ≤ (freq (tone P))⁻¹ := inv_nonneg.mpr (len_nonneg _)
  rw [q, z, ← cov_dil _ _ f, mul_zero]
  rfl

end

namespace Rack
open scoped Dominance EvRW Price VDom

variable {s t : ℋ ℝ}
variable [Ladder] (p : Rack) (P : ℋ Fifth.Probe)
include p

/-! ## Pitch and momentum bounds -/

lemma pitch_norm :
    Ev (-(probeRay P 0).2 0 = K.val ^ q * P.freq K.val) := by
  evt [(p.ride_window (p.launch_frame P)).neg, D_pos u t₀] with h dp
  have e := ray_eq P t₀
  rw [sub_self] at e
  rw [e, pack_freq, pitchFull, pitch_spec]
  field_simp [h.ne, dp.ne']

variable {P}

lemma prism (ht : Framed P t) (short : t - t₀ ≲ 1) : TestBox (probeDim P (t - t₀)) := by
  simp only [dim_eq]
  apply (prism_occurs (D_pos ..) (p.pitch_pos P) (D_mag p.launch_depth short) (p.pitch_mag P)).mpr
  exact (p.ride_window ht).relax.toPatch

/-- Desingularized Eulerian pose of the actual path.
Remains in a bounded radial patch by comparison in these
variables with the nominal path. -/
abbrev seen [Cur] (P : Fifth.Probe) (t : ℝ) := Ray.dil (D u t) (emitted P t)

lemma seen_patch (ht : Framed P t) : Patch ordinary (seen P t) := by
  have eq := p.ref_eq P t
  obtain ⟨bd, lo⟩ := p.view_bounds (p.phase_window ht)
  have reach : Ev (‖(reference P t).2‖ ≤ design.B * (-(reference P t).2 0)) := by
    evt [p.reach ht, D_pos u t] with h dp
    simp only [reference, Ray.dil, norm_smul, Real.norm_of_nonneg dp.le, Pi.smul_apply,
      smul_eq_mul, ← mul_neg]
    rw [mul_left_comm design.B]
    exact mul_le_mul_of_nonneg_left ((norm_le_len _).trans h.2.2) dp.le
  have r : Patch ordinary (reference P t) :=
    ⟨by vdom [eq, bd], by vdom [reach, eq, lo, p.Bbig], by vdom [reach, eq, lo, p.Bbig]⟩
  have h : Same (seen P t) (reference P t) := p.view_ref ht (p.ride_same ht)
  exact r.near (by vdom [h])

/-- Eulerian covector, at full pitch. Its radial component
and that of the print covector are negative, both at the
scale given by pitch divided by depth. -/
abbrev covOut [Cur] (P : Fifth.Probe) (t : ℝ) :=
  printEu false (event (t - t₀) (probeRay P (t - t₀))) (probeRay P (t - t₀)).2

lemma cov_eq (ht : Framed P t) :
    Ev (covOut P t = pitchFull P • Ray.momentum g0I 0 t (emitted P t)) := by
  evt [p.charts, (p.transfer_gate ht).path, p.full_pos P] with g h b
  exact g.em_covar h b

lemma radial_cov (ht : Framed P t) :
    Ev (covOut P t 1 = pitchFull P * ((D u t)⁻¹ * (seen P t).2 0)) := by
  evt [p.cov_eq ht, D_pos u t] with h dp
  change _ = _ * (_ * (D u t * _))
  rw [h, inv_mul_cancel_left₀ dp.ne']
  rfl

lemma patch_neg (ht : Framed P t) :
    Ev ((probeRay P (t - t₀)).2 0 < 0 ∧ covOut P t 1 < 0) := by
  evt [(p.ride_window ht).neg, (p.seen_patch ht).neg,
    p.radial_cov ht, p.full_pos P, D_pos u t] with a b e pp dp
  rw [ray_eq, pack_freq, e]
  exact ⟨mul_neg_of_pos_of_neg pp (mul_neg_of_pos_of_neg (inv_pos.mpr dp) a),
    mul_neg_of_pos_of_neg pp (mul_neg_of_pos_of_neg (inv_pos.mpr dp) b)⟩

lemma patch_cov (ht : Framed P t) : (probeRay P (t - t₀)).2 0 ≲ covOut P t 1 := by
  simp only [ray_eq, pack_freq]
  have b : (ride P t).2 0 ≲ 1 := by vdom [(p.ride_window ht).top]
  dominance only [p.radial_cov ht, b, (p.seen_patch ht).lo]

omit [Ladder] in
lemma decay (t : ℋ ℝ) : Ev (Real.exp (-κ * (t - t₀)) = D u t₀ / D u t) := by
  evt []
  rw [D, D, depth_div, depth, p.κ_eq, neg_mul, ← mul_neg, neg_sub]

lemma dim_bounds (ht : Framed P t) :
    (probeDim P (t - t₀)).1 ≲ 1 ∧
    (probeDim P (t - t₀)).2 ≲ Real.exp (-κ * (t - t₀)) ∧
    Real.exp (-κ * (t - t₀)) ≲ (probeDim P (t - t₀)).2 0 := by
  have w := p.ride_window ht
  have dp := D_pos u t
  simp only [dim_eq, pack_freq]
  refine ⟨p.dilate dp w.depth w.top.fst, ?_, ?_⟩
  · exact ((p.pitch_unit P).1.smul (p.magnify dp w.depth w.top.snd)).trans
      (by dominance only [dp, p.decay t])
  · dominance only [w.lo, p.decay t, dp, (p.pitch_unit P).2]

/-! ## Solutions, derivatives and detection -/

lemma jac_bound (hs : Framed P s) (ht : Framed P t) :
    K.Bd (4 * j) (response (print0 false) (s - t₀) (t - t₀) (probeDim P (s - t₀))) := by
  simp only [dim_eq]
  exact (p.transfer hs ht).full_bound p.toBooth (p.charts.mono fun g => g.displays)
    (p.pitch_pos P) (p.pitch_mag P) (p.depth_lower hs) (p.depth_lower ht)

lemma horizontal (ht : Framed P t) :
    K.Lo (-4 * j)
      (spatial (print0 false) probeEnd (t - t₀) (probeDim P probeEnd)).det := by
  simp only [← Charts.gate, dim_eq, ride_gate]
  exact (p.transfer_gate ht).horizontal p.toBooth (p.charts.mono fun g => g.displays)
    (p.pitch_pos P) (p.depth_lower ht) (p.transverse ht)

variable (P)

lemma solutions :
    Ev (Sol (print0 false) 0 (probeRay P) (probeWindow P) ∧
      Sol (print0 false) 0 (probeDim P) (probeWindow P)) := by
  have h : Ev (∀ s ∈ probeWindow P, Flows (realFilm u) 0 u (s + t₀) (endState P)) := by
    rw [Ev.forall_iff]
    intro s
    rw [Ev.imp_iff]
    intro hs
    have hs' : Framed P (s + t₀) := hs.mono fun f => (frame_window ..).mpr f
    exact (p.transfer_gate hs').path
  evt [p.charts, h, p.full_pos P, p.pitch_pos P] with g h a b
  exact ⟨g.solution P _ h a (ray_eq P), g.solution P _ h b (dim_eq P)⟩

lemma hit :
    Ev (∀ i, fromPrint false i (event probeEnd (probeRay P probeEnd)) =
      (sillAt (detAddr P) (i + probeLag)).x) := by
  evt [p.charts, p.detector_at P] with g h
  intro i
  rw [← Charts.gate, g.from_ray, g.detector_emit, h.1, socket_shift]

lemma incident :
    ∃ k : ℋ ℝ, K.Mag (q - j) k ∧
      Ev (0 < k ∧ ∀ i,
        printEu false (event probeEnd (probeRay P probeEnd)) (probeRay P probeEnd).2 =
          k • (sillAt (detAddr P) i).cov ghost) := by
  refine ⟨pitchFull P * (freq (tone P))⁻¹, ?_, ?_⟩
  · have a : (1 : ℋ ℝ) ≲ freq (tone P) := p.hear P
    dominance only [a, (freq_pair (p.tone_pair P)).left, (p.hear P).pos, p.full_mag P]
  evt [p.charts, p.full_pos P, (p.hear P).pos, p.cov_eq (p.gate_frame P), p.detector_at P]
    with g pp f e h
  refine ⟨by positivity, ?_⟩
  intro i
  rw [← Charts.gate]
  change covOut P u = _
  rw [e, g.detector_emit, socket_cov P h.2 h.1 i, smul_smul]

variable {P}

/-! ## Neighborhood and boundaries -/

omit [Ladder] in
lemma work_echo {a : ℝ} (ha : a ∈ levels) :
    Ev (∀ x i, x + step i ∈ work a ↔ x ∈ work a) := by
  obtain ⟨_, h⟩ := p.wedge.point
  evt [h]
  intro x i
  exact Iff.of_eq ((h.work a ha).echo.int_mul i x)

lemma pixel (ht : Framed P t) {x : ℋ (X 4)}
    (h : K.Bd (-2 * j) (x - event (t - t₀) (probeRay P (t - t₀)))) :
    ClearPixel (print0 false) x ∧ Ev (∀ i, fromPrint false i x ∈ work 51) := by
  have e : Ev (event (t - t₀) (probeRay P (t - t₀)) + vertexAt false (-probeLag) =
      imageOf u t (ride P t)) := by
    evt []
    rw [Charts.center, ray_eq, Charts.placed]
    simp [imageOf, com, event, comPhase, dilPhase]
  have s : ClearSpot (fromPrint false (-probeLag) x) :=
    p.clear_ball ht (p.ride_same ht) (by vdom [h, e])
  refine ⟨p.toDesk.pixel _ s.regular, ?_⟩
  evt [s.work51, p.work_echo (levN 51), p.charts] with a b g
  intro i
  rw [g.screen_image, b, ← Charts.center]
  exact a

abbrev point [Cur] (P : Fifth.Probe) (t : ℝ) := event t (emitted P t)

lemma near_point (ht : Framed P t) : Close (point P t) ((film P).pt t) :=
  p.near_event ht (p.ride_same ht)

lemma core (ht : Framed P t) (h : ¬ K.Lo 0 (max 0 ((t - t₀) - probeEnd))) :
    Ev (∀ i, fromPrint false i (event (t - t₀) (probeRay P (t - t₀))) ∈ work 19) := by
  simp only [← Charts.gate, sub_sub_sub_cancel_right] at h
  obtain ⟨C, pos, f⟩ := p.film_flight P
  have w : Ev ((film P).pt t ∈ work 18) := by
    have le : Ev (max 0 (t - u) ≤ C⁻¹) := by vdom [pos, h]
    evt [le, f]
    have ex := f.exit (levN 18)
    rw [ex.work_iff]
    apply le_trans _ ex.start
    rw [film_time]
    exact sub_le_iff_le_add'.mp (max_le_iff.mp le).2
  have z : Ev (point P t ∈ work 19) :=
    p.work_near (levN 18) (levN 19) (by norm_num) w (by vdom [p.near_point ht])
  evt [z, p.work_echo (levN 19), p.charts] with z e g
  intro i
  rw [g.from_ray, e]
  exact z

lemma exit (P : ℋ Fifth.Probe) :
    Ev (∀ i, fromPrint false i (event (probeStop P) (probeRay P (probeStop P))) ∉ work 49) := by
  obtain ⟨_, _, f⟩ := p.film_flight P
  have z : Ev (point P (limitTime P) ∉ work 49) := by
    apply Ev.not_iff.mpr
    intro w
    have v : Ev ((film P).pt (limitTime P) ∈ work 49.5) :=
      p.work_near (levN 49) (by constructor <;> norm_num) (by norm_num) w
        (p.near_point (p.limit_frame P))
    apply Ev.const_iff.mp
    evt [v, f, p.wedge.deltaPos] with v f pos
    have g := v.2
    rw [limitTime, (f.exit (levN 50)).radial_eq] at g
    linarith only [g, pos]
  evt [z, p.work_echo (levN 49), p.charts] with z e g
  intro i
  rw [show probeStop P = limitTime P - t₀ from rfl, g.from_ray, e]
  exact z

/-! ## Tangent comparison near detection

On the actual path we have a bound for ray coefficients
and a metric comparison (clearance). Thus we stay close
to detection for short times (Eulerian variables); this
and the matching of phases at detection let us compare
tangents.
-/

lemma site_data (ht : Framed P t) :
    Ray.size g0I (point P t) ≲ 1 ∧ Same (g0I (point P t)) (stationI (point P t)) := by
  have e : Ev (point P t = chart (imageOf u t (ride P t))) :=
    p.active_charted.mono fun g => g.event_emit ..
  have c := p.clear_image ht (p.ride_same ht)
  have b := c.regular.station
  evrw [e]
  exact ⟨(c.regular.mild p.toDesk).size, by dominance! only [b.val]⟩

lemma em_pose (ht : Framed P t) :
    Ev (Flows g0I 0 u t (detector P) ∧ emitted P t = flow g0I 0 u t (detector P)) := by
  evt [p.charts, (p.transfer_gate ht).path] with g f
  exact g.em_flow f

lemma em_short (ht : Framed P t) (near : Same t u) : Same (emitted P t) (film P).z := by
  have f := p.em_pose ht
  have z := (p.match_detector P).1
  have safe : Lens.Safe g0I u t (detector P) := by
    refine ⟨f.mono fun h => h.1, by vdom [near], (p.pitch_nominal P).near
      (cv_zero_iff.mpr (by vdom [z])), fun r hr => ?_⟩
    have h := (p.gate_frame P).between ht hr
    have b := (p.site_data h).1
    unfold point at b
    have e := (p.em_pose h).mono fun g => g.2
    evrw [e] at b
    exact b
  vdom! [safe.move, z, f, near]

abbrev tangent [Cur] (P : Fifth.Probe) (t : ℝ) := event 1 (rhs g0I 0 t (emitted P t))
abbrev gateSpeed [Cur] (P : Fifth.Probe) :=
  speed (stationI (event u (film P).z)) 0 (film P).z.2

omit p [Epoch] [Ladder] in
lemma same_pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a b : ℋ E} {x y : ℋ F} (h : Same a b) (g : Same x y) :
    Same (a, x) (b, y) := by
  change ¬ K.Lo 0 (a - b, x - y)
  dominance only [h, g]

lemma tangent_same (ht : Framed P t) (near : Same t u) :
    Same (tangent P t) (X.cons 1 (gateSpeed P)) := by
  have e : Ev ((rhs g0I 0 t (emitted P t)).1 =
      speed (g0I (point P t)) 0 (emitted P t).2) := by
    evt [p.charts, (p.transfer_gate ht).path] with g f
    exact (g.em_good f).rhs_fst
  unfold tangent event
  evrw [e]
  have z := p.em_short ht near
  have tuple : Same ((t, emitted P t), g0I (point P t)) ((u, (film P).z), stationI (point P t)) :=
    same_pair (same_pair near z) (p.site_data ht).2
  obtain ⟨r, _, small, h⟩ := budget tuple
    (.prodMk (.prodMk (by vdom) (p.match_detector P).2) (p.air.adm _).bd)
  -- Move the reference metric to the nominal point in the same error budget
  have m := h.fst.snd
  have gap : point P t - event u (film P).z ≲ r := (h.fst.fst.cons m.fst).diff
  have lip := mates_one gap (fun y _ => p.stock_low y) (room_for 1)
  have metric : ordinary.Mates r (g0I (point P t)) (stationI (event u (film P).z)) :=
    h.snd.trans lip
  have lo := (p.pitch_nominal P).hi
  have pair := metric.speed (p.base_adm _) (p.air.adm _) m.snd (by vdom! [lo, z]) lo
  dominance! only [((Mates.std 1).cons pair).diff, small]

/-! ## Trace in other epochs -/

omit [Ladder] in
lemma echo (P : ℋ Fifth.Probe) (i : ℋ ℤ) : Ev ((film P).Echo i) := by
  obtain ⟨_, f⟩ := p.spacing.atlas
  evt [p.ok P, f] with a f
  exact f.echo a i

section
variable (i : ℋ ℤ)

-- Cast and time for launch in epoch i

abbrev shifted [Cur] (P : Fifth.Probe) (i : ℤ) := Cast.shift (film P) (i + probeLag)
abbrev τ [Cur] (t : ℝ) (i : ℤ) := t + mark (i + probeLag)

omit [Ladder] in
lemma trace_here (ht : Framed P t) : Cast.Here (shifted P i) (τ t i) := by
  have h := p.echo P (i + probeLag)
  refine ⟨h.mono fun f => f.ok, ?_⟩
  evt [h, (p.here ht).has] with h g
  exact (h.has _).mpr g

omit p [Ladder] in
lemma event_step (t : ℝ) (z : Phase 3) (i : ℤ) :
    event (t + mark i) z = event t z + step i := by
  simp [step, event, ← X.cons_add]

lemma trace_point (ht : Framed P t) :
    Same (fromPrint false i (event (t - t₀) (probeRay P (t - t₀)))) ((shifted P i).pt (τ t i)) := by
  have e : Ev (fromPrint false i (event (t - t₀) (probeRay P (t - t₀))) - (shifted P i).pt (τ t i) =
      point P t - (film P).pt t) := by
    evt [p.echo P (i + probeLag), p.charts] with h g
    rw [g.from_ray, Cast.pt, h.pose, event_step, add_sub_add_right_eq_sub]
    rfl
  vdom [e, p.near_point ht]

lemma trace_phase (ht : Framed P t) :
    Same (Wedge.dil rates ((shifted P i).d (τ t i))⁻¹ (probeRay P (t - t₀)).1)
      ((shifted P i).sample (τ t i)).1 := by
  have v : Ev (Wedge.dil rates ((shifted P i).d (τ t i))⁻¹ (probeRay P (t - t₀)).1 = (ride P t).1 ∧
      (shifted P i).sample (τ t i) = phase P t) := by
    evt [p.echo P (i + probeLag)] with h
    refine ⟨?_, h.sample _⟩
    have d : (shifted P i).d (τ t i) = D u t := by
      rw [Cast.d, h.u, film_time]
      simp only [D, depth, τ, add_sub_add_right_eq_sub]
    rw [d, ray_eq]
    exact dil_inv_dil (depth_pos ..)
  vdom! [v, p.ride_same ht]

lemma trace_tangent (ht : Framed P t) (near : Same (t - t₀) probeEnd) :
    ∃ v : ℋ (X 4),
      Ev (HasDerivAt (fun t => fromPrint false i (event t (probeRay P t))) v (t - t₀)) ∧
      Same v (X.cons 1 (rhs stationI 0 (shifted P i).u (shifted P i).z).1) := by
  refine ⟨tangent P t, ?_, ?_⟩
  · evt [p.charts, (p.transfer_gate ht).path] with g f
    exact g.from_deriv f i
  have tm : Same t u := by
    simpa only [Same, ← Charts.gate, sub_sub_sub_cancel_right] using near
  have e : Ev ((rhs stationI 0 (shifted P i).u (shifted P i).z).1 = gateSpeed P) := by
    obtain ⟨_, reg⟩ := p.reg
    evt [reg, p.backdrop.periodic, (p.pitch_nominal P).ne, p.echo P (i + probeLag)] with r f n h
    rw [h.u, h.z, film_time, (r.flows _ u n).start.rhs_fst, event_step, step, f]
    rfl
  evrw [e]
  exact p.tangent_same ht tm

end

/-! ## Radial approximation on bounded launch windows

Comoving velocity is power-small here since we stay deep.
Thus the radial momentum in print coordinates follows
exponential decay up to a power-small error; add frequency
normalization and box bounds on the remaining components.
-/

abbrev wind [Cur] (P : Fifth.Probe) (t : ℝ) :=
  rhs (realFilm u) 0 t (ride P t)

lemma wind_size (ht : Framed P t) (b : t - t₀ ≲ 1) :
    K.g.Dom (wind P t) (K.val ^ (-10 * l)) := by
  have w := (p.ride_window ht).relax
  have f := p.tint ht (p.ride_same ht)
  have d : K.g.Dom (wind P t) (gain u t) :=
    (w.wind p.toDesk p.base_film f.glass
      (f.gap.mono (by dominance only [sep_small]))).val
  have h := D_mag p.launch_depth b
  apply d.trans
  have le : α / 5 ≤ shellGain rates := by
    unfold shellGain
    have lo : α / 2 ≤ αs rates 0 := by price only [αs_close p.toDesk 0]
    linarith only [lo]
  have cheap : -j * shellGain rates ≤ -10 * l :=
    (mul_le_mul_of_nonpos_left le (by price only)).trans (by price only)
  unfold gain
  dominance only [cheap, h, D_pos u t]

lemma ride_speed (ht : Framed P t) : Ev (HasDerivAt (ride P) (wind P t) t) := by
  evt [(p.transfer_gate ht).path] with f
  unfold wind
  rw [funext (ride_eq P)]
  exact f.hasDerivAt

lemma local_gap (ht : Framed P t) (b : t - t₀ ≲ 1) :
    K.g.Dom (ride P t - ride P t₀) (K.val ^ (-10 * l)) := by
  apply dom_segment'
  intro s hs
  have a : Ev (s ∈ uIcc t₀ t) := by simpa only [segment_eq_uIcc] using hs
  have g := (p.launch_frame P).between ht a
  have h := p.ride_speed g
  refine ⟨h.mono fun d => d.differentiableAt, ?_⟩
  have e : Ev (fderiv ℝ (ride P) s (t - t₀) = (t - t₀) • wind P s) := by
    evt [h]
    rw [h.hasFDerivAt.fderiv]
    rfl
  have bs : s - t₀ ≲ 1 := b.mono_left (a.mono fun h => abs_sub_left_of_mem_uIcc h)
  evrw [e]
  exact b.of_ordinary.smul (p.wind_size g bs) |>.trans (by dominance only)

abbrev tunedDown [Cur] (P : Fifth.Probe) (t : ℝ) :=
  Ray.dil (P.freq K.val)⁻¹ (probeDim P (t - t₀))

lemma radial_zero (ht : Framed P t) (b : t - t₀ ≲ 1) :
    K.Bd (-10 * l) ((tunedDown P t).2 0 + Real.exp (-κ * (t - t₀))) := by
  have w := p.ride_window (p.launch_frame P)
  have e : Ev ((tunedDown P t).2 0 + Real.exp (-κ * (t - t₀)) =
      Real.exp (-κ * (t - t₀)) * ((ride P t).2 0 - (ride P t₀).2 0) / (-(ride P t₀).2 0)) := by
    evt [band P, w.neg, D_pos u t, p.decay t] with f n dp ex
    have fp : 0 < P.freq K.val := lt_of_lt_of_le (by norm_num) f.1
    change (P.freq K.val)⁻¹ * (probeDim P (t - t₀)).2 0 + _ = _
    rw [ex, dim_eq, pack_freq, pitch_spec]
    field_simp [dp.ne', n.ne, fp.ne']
    ring
  have ex := (exp_bd (show -κ * (t - t₀) ≲ 1 by vdom [b])).1
  have gap : K.g.Dom ((ride P t).2 0 - (ride P t₀).2 0) (K.val ^ (-10 * l)) :=
    (p.local_gap ht b).snd.coord 0
  dominance only [e, ex, gap, w.lo, w.neg]

lemma radial [PrismWindow] (ht : Framed P t) (b : t - t₀ ≲ 1) :
    K.Bd (-10 * l) (tunedDown P t - (0, X.cons (-Real.exp (-κ * (t - t₀))) 0)) := by
  have box : TestBox (tunedDown P t) :=
    (p.prism ht b).dil (by dominance only [(freq_unit P).1, (freq_unit P).2]) (by vdom [band P])
  apply Scale.Bd.prodMk
  · simpa only [sub_zero, neg_mul] using! box.pos.bd
  · apply Scale.Bd.pi
    intro i
    cases i using Fin.cases with
    | zero => simpa using! p.radial_zero ht b
    | succ i =>
      simp only [Pi.sub_apply, X.cons_succ, Pi.zero_apply, sub_zero]
      dominance only [box.dir.angle i, (PrismWindow.p i).1]

end Rack

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe
