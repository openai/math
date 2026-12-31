module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch.ThirdLensLaunch

/-!
# Capture: visit compression, on a bootstrap interval

The bootstrap radius as a function of current U is
`b/δ + δ² V(U)`. Importantly it is *variable* (and nondecreasing
while bootstrapping).
The target for strict upgrade is O(δ times radius). This is a power
gain, allowing all comparisons in the same subpower gauge.

A visit forces the two screen readouts to be extremely close. This
can only happen after V greatly exceeds b; subsequently the difference
of readouts drifts at speed ≳ V in a definite sense. Thus two visits
must be close in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Price

open scoped Accelerate
open Ep Filter Ribbon Gauge

-- Work in one fixed configuration for uniformity.

set_option linter.unusedSectionVars false

variable [Epoch] [Ladder] [Lab] [Ready]

variable [Armed] [Chase] [Fair] [Zoom] [Split]

section
variable [Cur]
def u (t) := U (hereX t)
def height (t) := V (u t)
def R (t) := b / δ + δ ^ 2 * height t
def pace (t) := du (hereX t) (dx t)
end

variable {s t v : ℋ ℝ}

lemma height_nn (t : ℋ ℝ) : Ev (0 ≤ height t) := V_nn _

structure Budget (t : ℋ ℝ) : Prop where
  pos : Ev (0 < R t)
  bd : R t ≲ δ ^ 2
  lo : b ≲ δ * R t
  high : δ ^ 2 * height t ≲ R t

lemma budget (t : ℋ ℝ) : Budget t := by
  have d : height t ≲ 1 := .of_ordinary (V_arc _).bd
  constructor
  all_goals unfold R
  all_goals zoom [height_nn t, bpos, d, Split.small]

lemma Rmono (d : Ev (height s ≤ height t)) : R s ≲ R t :=
  Dom.of_le (by
    evt [d, (budget s).pos] with d p
    have a : R s ≤ R t :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left d (sq_nonneg _))
    price)

def Late (t : ℋ ℝ) := Ev (t ∈ Set.Icc cut finish)

lemma Late.on (h : Late t) : On t := by
  unfold Late at h; have p := Split.on; unfold On at *
  evt [p, h]; exact ⟨p.1.trans h.1, h.2⟩

lemma cut_last : Ev (cut ≤ finish) :=
  Ev.mono (show Ev (_ ∈ _) from Split.on) fun c => c.2

lemma Late.le (h : Late t) : Ev (cut ≤ t) := by
  unfold Late at h; exact h.mono fun c => c.1
lemma Late.span (h : Late t) : t - cut ≲ δ ^ 8 :=
  (Split.last.via Split.near.switch).mono_left (by
    unfold Late at h; evt [h]; price [h.1, h.2])
lemma Late.soon (h : Late t) : Soon t :=
  (h.span.via Split.near).trans (by zoom [])

/-- Bootstrap through t (within the final short segment). -/
structure Boot (t : ℋ ℝ) : Prop where
  late : Late t
  bound : Ev (∀ s ∈ Set.Icc cut t, ‖z s - line s‖ ≤ R s)

def Before (s t : ℋ ℝ) : Prop := Ev (s ∈ Set.Icc cut t)

lemma Before.between (a : Before s t) (d : Ev (v ∈ Set.uIcc s t)) : Before v t := by
  unfold Before at *; evt [a, d]; rw [Set.uIcc_of_le a.2] at d
  exact ⟨a.1.trans d.1, d.2⟩

namespace Boot
variable (h : Boot t)
include h

lemma sub (d : Before s t) : Boot s := by
  unfold Before at d
  refine ⟨?_, ?_⟩
  · have a := h.late; unfold Late at *
    evt [a, d]; exact ⟨d.1, d.2.trans a.2⟩
  · evt [d, h.bound] with d b
    exact fun v m => b v ⟨m.1, m.2.trans d.2⟩

lemma self : Before t t := h.late.le.mono fun d => ⟨d, le_rfl⟩
lemma begin : Before cut t := h.late.le.mono fun d => ⟨le_rfl, d⟩
lemma on : On t := h.late.on
lemma soon : Soon t := h.late.soon
lemma close : Close t := h.soon.close

lemma error : z t - line t ≲ R t := Dom.of_le (by
  evt [h.late.le, h.bound] with a f; exact (f t ⟨a, le_rfl⟩).trans (le_abs_self _))

lemma off : η t ≲ R t := dom_event (by simp only [sub_self]; dominance) h.error
lemma spot : Spot (hereX t) := (spot_track h.soon).add (h.off.trans (budget t).bd)

lemma light : Light realG t (z t) :=
  lit h.spot.near.halo (h.close.light.sound.close (by zoom [h.error, (budget t).bd]))

lemma residual : dz t - Ray.rhs realG 0 t (z t) ≲ ℓ ^ 9 := Fair.residual h.on h.light

lemma metric {r : ℋ ℝ} (d : η t ≲ r) (large : b ≲ r) :
    K.g.Mates r (realG (hereX t)) (host (track t)) :=
  ⟨h.light.adm.bd, h.close.light.adm.bd,
    ((Armed.force h.spot.near).metric.trans (by pay [Fair.large, large])).via
      (mates_one (show hereX t - track t ≲ r from d)
        (fun x _ => Sym.of_ordinary (host_clear.low x))).diff⟩

lemma like : Like (R t) realG t (z t) host t (line t) :=
  ⟨h.light, h.close.light, h.metric h.off (by zoom [(budget t).lo]),
    ⟨.of_ordinary h.light.sound.bd, .of_ordinary h.close.light.sound.bd, h.error⟩⟩

lemma slope : dx t - speed t ≲ R t :=
  (dom_event (show (1 - 1 : ℋ ℝ) ≲ R t by dominance)
    (h.residual.trans (by zoom [Fair.large, (budget t).lo]))).via h.like.slope.diff

lemma dx_bd : dx t ≲ 1 := by zoom [h.slope, h.close.speed_bd, (budget t).bd]

lemma pace_pos : Positive (pace t) :=
  (h.soon.du_speed h.spot).shift
    ((h.spot.du_bd.eval h.slope).congr (by evt []; rw [map_sub]; rfl))
    (by zoom [(budget t).bd])

lemma u_deriv : Ev (HasDerivAt u (pace t) t) := by
  evt [h.spot.near.U_low.uc.diff (by decide), h.on.event] with f g
  exact f.hasFDerivAt.comp_hasDerivAt _ g

lemma u_mono (a : Before s t) : Ev (u s ≤ u t) := by
  obtain ⟨v, d, e⟩ := mvt s t u pace (fun _ p => (h.sub (a.between p)).u_deriv)
  have f := h.sub (a.between d)
  unfold Before at a
  evt [e, a, f.pace_pos.pos] with e a p
  rw [← sub_nonneg, e]
  exact mul_nonneg p.le (sub_nonneg.mpr a.2)

lemma high_mono (a : Before s t) : Ev (height s ≤ height t) :=
  (h.u_mono a).mono fun d => Shutter.V_mono shutter_pos d

lemma mono (a : Before s t) : R s ≲ R t := Rmono (h.high_mono a)

lemma drift : η t - η cut ≲ δ ^ 8 * R t := by
  refine (dom_interval (r := R t) ?_).trans (by dominance only [h.late.span])
  intro s d
  have a := h.begin.between d
  have g := h.sub a
  refine ⟨_, ?_, g.slope.trans (h.mono a)⟩
  evt [g.on.event, track_deriv s] with p q; exact p.sub q

lemma position : η t ≲ δ * R t := by
  have e : η cut ≲ b := dom_event (by simp only [sub_self]; dominance) deviation
  exact ((h.drift.trans (by zoom [])).add (e.trans (budget t).lo)).congr (by evt []; abel)

end Boot

/-! ## Readout difference -/

def gapView [Cur] (t) := view (hereX t) - view (wall (u t))
def rateView [Cur] (t) :=
  dv (hereX t) (dx t) - pace t • dv (wall (u t)) (walk (u t))

def InRange (t : ℋ ℝ) := Ev (u t ∈ Set.Icc rin rout)

namespace InRange
variable (a : InRange t)
include a

lemma wide : OpenU (u t) := in_time.between out_time (by
  unfold InRange at a; exact a.mono fun d => Set.mem_uIcc.mpr (.inl d))

lemma soon : Soon (wt (u t)) := (spot_wall a.wide).time

lemma ueq : Ev (U (hereX t) = U (wall (u t))) := a.wide.U_wall.mono fun d => d.symm

lemma expansion :
    wall (u t) - track (wt (u t)) ≲ δ ^ 2 * R t ∧
    runner (u t) - laff (wt (u t)) - kick (u t) ≲ δ ^ 2 * R t :=
  wall_turn a.wide (by unfold InRange at a; evt [a]; exact a.1)
    (by zoom [(budget t).lo, hue_b])
    (by change height t * shutter ≲ _; zoom [(budget t).high])

lemma runner_gap :
    runner (u t) - laff (wt (u t)) - kick (u t) ≲ R t :=
  a.expansion.2.trans (by zoom [])

end InRange

def Passing [Cur] (t : ℝ) : Prop :=
  u t ∈ Set.Icc rin rout ∧ ‖sep (hereX t)‖ < ℓ ^ (0.95 : ℝ)
def Visit (t : ℋ ℝ) := Ev (Passing t)

lemma Visit.range (a : Visit t) : InRange t := by
  unfold Visit at a; exact a.mono fun d => d.1

lemma Visit.small (a : Visit t) : gapView t ≲ ℓ ^ (0.95 : ℝ) :=
  (view_pair a.range.wide).trans (Dom.of_le (by
    unfold Visit at a; evt [a]
    rw [norm_norm]; exact a.2.le.trans (le_abs_self _)))

namespace Boot
variable (h : Boot t)
include h

lemma delta (a : InRange t) :
    t - wt (u t) ≲ R t ∧ hereX t - wall (u t) ≲ R t :=
  paired h.soon a.soon h.off (a.expansion.1.trans (by zoom [])) a.ueq (budget t).bd

/-- Readout gap still equals screen offset at cut, modulo δ² R.
Evaluate at equal U but possibly different times: screen sees little of
the displacement along the unturned trajectory. -/
lemma reading (a : InRange t) :
    gapView t - screen (η cut) ≲ δ ^ 2 * R t := by
  have m := (spot_wall a.wide).linear (h.delta a).2 (budget t).bd
  have n := h.soon.step_screen a.soon
  have w := screen_bd.eval a.expansion.1
  have p := screen_bd.eval h.drift
  refine (((m.add (n.trans ?_)).sub (w.trans ?_)).add (p.trans ?_)).congr ?_
  · dominance only [(h.delta a).1]
  · dominance
  · zoom []
  · evt []; simp only [gapView, η, map_sub]; abel

lemma crossed_raw (v : Visit t) : b ≲ δ ^ 2 * R t :=
  launch.trans (by
    have d := h.reading v.range
    have s := v.small.trans (show ℓ ^ (0.95 : ℝ) ≲ δ ^ 2 * R t by
      zoom [Fair.large, (budget t).lo])
    dominance only [d, s])

lemma crossed (v : Visit t) : R t ≲ δ ^ 2 * height t := by
  have e : Ev (R t = b / δ + δ ^ 2 * height t) := .all rfl
  zoom [h.crossed_raw v, e]

lemma after (v : Visit s) (d : Before s t) : R t ≲ δ ^ 2 * height t := by
  have g := h.sub d
  have q : b / δ ≲ δ ^ 2 * height t := by
    zoom [(budget s).lo, g.crossed v, h.high_mono d, height_nn s]
  unfold R; dominance only [q]

lemma rate (a : InRange t) : Ev (HasDerivAt gapView (rateView t) t) := by
  evt [dv_view h.spot.near, h.on.event, dv_view a.wide.wall_near,
    a.wide.wall_rate, h.u_deriv] with f p g q d
  exact (f.comp_hasDerivAt t p).sub ((g.comp_hasDerivAt _ q).scomp t d)

end Boot

/-! ## Drift of the readout

Freeze the U and view differentials at the wall. At equal U, the two
event velocities (with respect to ray time) differ, modulo errors of
size R, by the turn vector plus a multiple of the unturned affine
velocity. Applying dU controls the multiple; applying dv reads off the
turn.
-/

section
variable [Cur]
def Wt (t) := wt (u t)
def center (t) := wall (u t)
def ratio (t) := pace t / aim.a (u t)
def extra (t) := (laff (Wt t) 0)⁻¹ - ratio t
def change (t) := extra t • laff (Wt t) - ratio t • kick (u t)
end

namespace Boot
variable (h : Boot t)
include h

lemma ratio_pos (a : InRange t) : Positive (ratio t) :=
  (h.pace_pos.mul (wall_pos a.wide).inv).congr (.all (div_eq_mul_inv ..).symm)

lemma velocity_gap (a : InRange t) :
    dx t - pace t • walk (u t) - change t ≲ R t := by
  have m : dx t - speed (Wt t) ≲ R t :=
    h.slope.via (h.close.like a.soon.close (h.delta a).1).slope.diff
  have p : ratio t ≲ 1 := by dominance only [(h.ratio_pos a).mag]
  refine (m.sub ((p.smul a.runner_gap).trans (by dominance))).congr ?_
  evt [speed_aff (Wt t), a.soon.aff_pos.ne, (wall_pos a.wide).ne] with e n z
  have i : (laff (Wt t) 0)⁻¹ • laff (Wt t) = speed (Wt t) := by
    nth_rw 2 [e]; exact inv_smul_smul₀ n _
  have j : ratio t • runner (u t) = pace t • walk (u t) := by
    rw [ratio, runner, smul_smul, div_mul_cancel₀ _ z]
  rw [smul_sub, smul_sub, j, change, extra, sub_smul, i, Wt]; abel

lemma speed_read (a : InRange t) :
    rateView t - dv (center t) (change t) ≲ R t := by
  have z := spot_wall a.wide
  have b := (dv_bd z.near).eval (h.velocity_gap a)
  have c := (z.vision (h.delta a).2 (budget t).bd).eval h.dx_bd
  refine ((b.trans (by dominance)).add (c.trans (by dominance))).congr ?_
  evt []
  rw [sub_apply, map_sub, map_sub, map_smul, rateView, center]; abel

lemma speed_null (a : InRange t) : du (center t) (change t) ≲ R t := by
  have z := spot_wall a.wide
  have b := z.du_bd.eval (h.velocity_gap a)
  have c := (z.duel (h.delta a).2 (budget t).bd).eval h.dx_bd
  refine ((b.trans (by dominance)).add (c.trans (by dominance))).neg.congr ?_
  evt [a.wide.dU_walk] with e
  change du (wall _) _ = 1 at e
  rw [sub_apply, map_sub, map_sub, map_smul, e, smul_eq_mul, mul_one, pace, center]; abel

section
variable (a : InRange t) (large : R t ≲ δ ^ 2 * height t)
include a large

lemma extra_bd : extra t ≲ height t := by
  have z : Spot (center t) := spot_wall a.wide
  have n := h.speed_null a
  simp only [change, map_sub, map_smul, smul_eq_mul] at n
  unfold Wt at n; unfold height at large ⊢
  have e : extra t * du (center t) (laff (wt (u t))) ≲ V (u t) := by
    have r := (h.ratio_pos a).mag
    refine ((n.trans (by zoom [large])).add ?_).congr
      (.all (sub_add_cancel ..))
    exact ((show ratio t ≲ 1 by dominance only [r]).mul
      (z.du_bd.eval (kick_bd (u t)))).trans (by dominance)
  dominance only [e, (a.soon.du_aff z).mag]

/-- Thus after the first visit we have a definite drift. -/
lemma ray_drift :
    rateView t + (ratio t * height t) • design.turn ≲ δ ^ 2 * height t := by
  have z : Spot (center t) := spot_wall a.wide
  have k := (h.extra_bd a large).smul (a.soon.dv_aff z)
  have r : ratio t ≲ 1 := by dominance only [(h.ratio_pos a).mag]
  have g := r.smul (z.defocus.eval (kick_bd (u t)))
  refine ((((h.speed_read a).trans large).add (k.trans (by dominance))).sub
    (g.trans (by unfold height; dominance))).congr ?_
  evt [screen_kick (u t)] with e
  rw [change, map_sub, map_smul, map_smul, sub_apply, e, smul_sub, smul_smul]
  unfold Wt height; abel
end
end Boot

/-! ## Two visits -/

namespace Boot

lemma signal (h : Boot t) (a : InRange t)
    (large : R t ≲ δ ^ 2 * height t)
    {i : ℋ (Fin 2)} (l : K.Lo 0 (design.turn i)) :
    b ≲ rateView t i := by
  have e : rateView t i + (ratio t * height t) * design.turn i ≲ δ ^ 2 * height t :=
    (h.ray_drift a large).coord i
  zoom [l, e, (h.ratio_pos a).mag, large, (budget t).lo]

/-- Visit compression. Test a readout coordinate with large signal by MVT. -/
lemma visit_span (h : Boot t) (p : Visit t)
    (d : Before s t) (q : Visit s) :
    t - s ≲ ℓ ^ (0.05 : ℝ) := by
  have d' {v : ℋ ℝ} (e : Ev (v ∈ Set.uIcc s t)) : Before s v := by
    unfold Before at *
    evt [e, d]; rw [Set.uIcc_of_le d.2] at e; exact ⟨d.1, e.1⟩
  have rng {v : ℋ ℝ} (e : Ev (v ∈ Set.uIcc s t)) : InRange v := by
    have b := p.range; have c := q.range; unfold InRange at *
    evt [b, c, h.u_mono (d.between e), (h.sub (d.between e)).u_mono (d' e)] with b c m n
    exact ⟨c.1.trans n, m.trans b.2⟩
  obtain ⟨i, f⟩ := Ev.exists_iff.mp
    (show Ev (∃ i, ‖design.turn i‖ = ‖design.turn‖) from Ev.all (IsGreatest.pi_norm _).1)
  obtain ⟨v, e, w⟩ := mvt s t (fun y => gapView y i) (fun y => rateView y i)
    (fun _ e => ((h.sub (d.between e)).rate (rng e)).mono fun g => hasDerivAt_pi.mp g i)
  have g := h.sub (d.between e)
  have l := g.signal (rng e) (g.after q (d' e))
    (show K.Lo 0 (design.turn i) by dominance only [f, Ready.focus.turn])
  pay [p.small.coord i, q.small.coord i, w, l, Fair.large]

end Boot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Lab.Catch
