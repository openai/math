module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumCleanCompare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Actual-versus-clean comparisons

Contract `DrumForecast`. The annual schedule tells us which
clean ticket we can compare the actual drum to at each time.
Within large windows the ticket can be chosen the same. We can
then make predictions for the actual equation based on that
of the ticket and its first variation.

* `Forecast tk t`: chosen ticket over such a window.
* `Prediction`: on a field known to be near the ticket field plus a
  direction. Error estimates through jets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Stab Ultra Param EAlg WJ Code
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section
variable [Cal.Device] [Bench] [Stock] [Annual]

/-- Actual ticket near here. Even across power-long windows we can
forecast with the same ticket. -/
structure Forecast [Scale] (tk : Hy Station) (t : Hy ℝ) : Prop where
  alive : Alive t
  near : ∃ r : Hy ℝ, t - r ≲[powb] 1 ∧
    Ev (tk = ticket (cal.label (cal.cycle r)))

variable [Cal.Program] [Scope] [Drum]

class DrumForecast : Prop where
  printed (p : Hy Plate) : CleanTicket (ticket p)
  adjacent [Scale] {p q : Hy Plate} {w : Hy ℝ} :
    AlivePlate p → AlivePlate q → Ev (cal.Adj p q) →
    Std YY w → Ev (0 < w) → TicketMatch w (ticket p) (ticket q)
  reference_diff [Scale] {tk : Hy Station} {x : Hy (V 4)} {a : Hy ℝ} :
    Forecast tk (x 0) → Ev (rad (sp x) ≤ 0.13293) → Std YY a →
    Jet (health + 100) 0 a (U_d - uT tk) x
  env_exact [Scale] {tk : Hy Station} {x : Hy (V 4)} {a : Hy ℝ} {m : Hy Fld} :
    Forecast tk (x 0) → Std YY a → Ev (0 < a) → Heard a m x →
    Typed 0 (2 * a) (env (uT tk + m) - envT tk - denvT tk m) x

namespace Forecast
export DrumForecast (reference_diff env_exact)
end Forecast

/-- Positive displacement cost and predicted accuracy, at most twice that cost. -/
structure PricePair (a b : Hy ℝ) : Prop where
  std : Std YY a
  std' : Std YY b
  pos : Ev (0 < a)
  le : Ev (a ≤ b)
  double : Ev (b ≤ 2 * a)

variable [Scale]

/-- Predicting the equation at an event, given the field displacement up to `b`. -/
structure Prediction (k : Hy ℕ) (a b : Hy ℝ) (tk : Hy Station)
    (m f : Hy Fld) (x : Hy (V 4)) : Prop where
  forecast : Forecast tk (x 0)
  radius : Ev (rad (sp x) ≤ 0.13295)
  price : PricePair a b
  direction : Voice k a m x
  error : Voice k b (f - uT tk - m) x

end

variable [Scale] {k : Hy ℕ} {a b : Hy ℝ} {f g m : Hy Fld} {x y : Hy (V 4)}

omit [Scale] in
lemma PricePair.pos' (h : PricePair a b) : Ev (0 < b) :=
  (h.pos.and h.le).mono fun e => e.1.trans_le e.2

section
variable [Fact Scale.Ok]

lemma SlicePrior.perturb (hf : SlicePrior f x)
    (sa : Std YY a) (pa : Ev (0 < a)) (hd : Jet 1 0 a (g - f) x) :
    SlicePrior g x ∧ ‖j1 g x - j1 f x‖ ≲[sub] hh ^ a := by
  have c : Ev (ContDiffAt ℝ 1 g x) := by
    filter_upwards [hf.cd, hd.cd] with i c d
    simpa only [Pi.sub_apply, sub_add_cancel] using! d.add c
  have e := (hd.j1_zero (k := 0)).congr ((c.and hf.cd).mono fun h => (j1_sub_germ h.1 h.2).symm)
  exact ⟨⟨c, ((Warm.of_lim hf.lim).perturb (Mic.of_pos sa pa e.val).tiny).lim,
    hf.good.perturb (Mic.of_pos sa pa hd.val).tiny⟩, e.val⟩

lemma ReadyAt.perturb (hf : ReadyAt f x)
    (sa : Std YY a) (pa : Ev (0 < a)) (hd : Heard a (g - f) x) :
    ReadyAt g x :=
  fun y hy => ((hf y hy).perturb sa pa (hd y hy)).1

end

variable [Cal.Device] [Bench] [Stock] {tk tk' : Hy Station}

omit [Scale] in
lemma CleanTicket.ready [Cal.Program] [Scope] [DrumClean] (h : CleanTicket tk) :
    ReadyAt (uT tk) x :=
  fun _ e => (h.atPoint (e.radius.mono fun r => r.trans (by norm_num))).firm.prior

lemma MatchAt.of_all [Cal.Program] [Scope] [DrumClean] [Fact Scale.Ok]
    (h : ∀ w : Hy ℝ, Std YY w → Ev (0 < w) → TicketMatch w tk tk')
    (s : Std YY a) (p : Ev (0 < a)) (l : Ev (k ≤ health + 100))
    (r : Ev (rad (sp x) ≤ 0.13294)) :
    MatchAt k a tk tk' x := by
  let w : Hy ℝ := a * (health + 200)
  refine ((h w (s.map₂ std_health (fun a n => a * (n + 200)))
    (p.mono fun g => mul_pos g (by positivity))).atPoint l r).mono s p ?_
  unfold fade w
  filter_upwards [p, l] with i p l
  generalize k = k', health = n at *
  rw [mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
  exact le_mul_of_one_le_right p.le (le_sub_iff_add_le.mpr
    (by exact_mod_cast show 1 + (k' + 2) ≤ n + 200 from by omega))

namespace CleanTicket
variable [Cal.Program] [Scope] [DrumClean]
  (h : CleanTicket tk) {r : Hy ℝ} (v : Voice k a (r • m) x)
include h v

lemma scale_state : Ev (r • dstateT tk m =ᶠ[𝓝 x] dstateT tk (r • m)) := by
  filter_upwards [h.extends_touch, h.touche v] with i e t
  filter_upwards [t] with y ty
  rw [Pi.smul_apply, ← e _ _ ty, map_smul, Pi.smul_apply]
  by_cases hz : r = 0
  · simp only [hz, zero_smul]
  · refine congrArg _ (e _ _ ?_).symm
    rw [← inv_smul_smul₀ hz m]
    exact ⟨ty.1.const_smul r⁻¹, fun z hr ht => (ty.2 z hr ht).const_smul r⁻¹⟩

lemma scale_lin : Ev (r • dlinT tk m =ᶠ[𝓝 x] dlinT tk (r • m)) := by
  filter_upwards [h.scale_state v] with i t
  filter_upwards [t] with y ty
  unfold dlinT
  rw [← ty, Pi.smul_apply, Pi.smul_apply, map_smul]

lemma scale_accel : Ev (r • daccelT tk m =ᶠ[𝓝 x] daccelT tk (r • m)) := by
  filter_upwards [h.scale_state v] with i t
  filter_upwards [t] with y ty
  unfold daccelT
  rw [← ty, Pi.smul_apply, Pi.smul_apply, map_smul]

end CleanTicket

variable [Annual] {t u : Hy ℝ}

namespace Forecast
open scoped Ultra.Grow

lemma current (h : Alive t) : Forecast (ticket (cal.label (cal.cycle t))) t :=
  ⟨h, t, by simp only [sub_self]; ugrow [], .of_forall rfl⟩

variable [Cal.DeviceOK]

lemma shift (h : Forecast tk t) (d : u - t ≲[powb] 1) : Forecast tk u :=
  let ⟨r, e, he⟩ := h.near
  ⟨h.alive.shift d, r, by simpa only [sub_add_sub_cancel] using d.add e, he⟩

lemma ear (h : Forecast tk (x 0)) (e : InEar x y) : Forecast tk (y 0) :=
  h.shift (e.time.mono level_le_powb)

end Forecast

variable [Cal.Program] [Scope] [Drum] [DrumForecast]

lemma Forecast.clean (h : Forecast tk t) : CleanTicket tk :=
  let ⟨r, _, e⟩ := h.near
  let ⟨q, hq, eq⟩ := DrumForecast.printed (cal.label (cal.cycle r))
  ⟨q, hq, (e.and eq).mono fun g => g.1.trans g.2⟩

lemma Prediction.clean (h : Prediction k a b tk m f x) : CleanAt tk x :=
  h.forecast.clean.atPoint h.radius

lemma Forecast.matchAt [Cal.DeviceOK]
    (h : Forecast tk (x 0)) (h' : Forecast tk' (x 0))
    (s : Std YY a) (p : Ev (0 < a)) (l : Ev (k ≤ health + 98))
    (r : Ev (rad (sp x) ≤ 0.13293)) :
    MatchAt k a tk tk' x := by
  let := h.alive.ok.fact
  have here {y : Hy (V 4)} (g : Forecast tk (y 0)) (g' : Forecast tk' (y 0))
      (e : Ev (rad (sp y) ≤ 0.13293)) :
      Jet (health + 100) 0 a (uT tk - uT tk') y := by
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_left] using!
      (g'.reference_diff e s).sub (g.reference_diff e s)
  have r' := r.mono (fun b => b.trans (show (0.13293 : ℝ) ≤ 0.13295 by norm_num))
  exact ⟨h.clean.atPoint r', h'.clean.atPoint r', s, p, l.mono (fun _ => by omega),
    (here h h' r).of_le (l.mono fun _ => by omega),
    fun _ e => (here (h.ear e) (h'.ear e)
      (e.radius.mono fun b => b.trans (by norm_num))).of_le (.of_forall (by omega))⟩

variable [DrumClean]

lemma AlivePlate.matchAt {p q : Hy Plate} (hp : AlivePlate p) (hq : AlivePlate q)
    (e : Ev (cal.Adj p q)) (s : Std YY a) (pa : Ev (0 < a))
    (l : Ev (k ≤ health + 100)) (r : Ev (rad (sp x) ≤ 0.13294)) :
    MatchAt k a (ticket p) (ticket q) x :=
  letI := hp.ok.fact
  .of_all (fun _ => DrumForecast.adjacent hp hq e) s pa l r

variable [DrumOK]

/-- Environment prediction only requires first-order sensor data. -/
lemma Forecast.env_prediction (h : Forecast tk (x 0)) (p : PricePair a b)
    (v : Heard a m x) (d : Heard b (f - uT tk - m) x) :
    Typed 0 b (env f - envT tk - denvT tk m) x := by
  let := h.alive.ok.fact
  have g : ReadyAt (uT tk + m) x :=
    h.clean.ready.perturb p.std p.pos (by simpa only [add_sub_cancel_left])
  have e : Heard b (f - (uT tk + m)) x := by simpa only [← sub_sub] using d
  have l := env_lip h.alive (g.perturb p.std' p.pos' e) g
    (fun y he => ((g y he).perturb p.std' p.pos' (e y he)).2)
  simpa only [Pi.sub_apply, sub_add_sub_cancel, sub_sub] using!
    l.add ((h.env_exact p.std p.pos v).mono_cost p.double)

namespace Prediction
variable (h : Prediction k a b tk m f x)
include h

omit [Cal.Program] [Drum] [DrumForecast] [DrumClean] [DrumOK] in
lemma field : Voice k a (f - uT tk) x := by
  let := h.forecast.alive.ok.fact
  simpa only [sub_add_cancel] using (h.error.mono_cost h.price.le).add h.direction

protected lemma env : Typed 0 b (env f - envT tk - denvT tk m) x :=
  h.forecast.env_prediction h.price h.direction.heard h.error.heard

omit [DrumOK] in
lemma snug : Snug f x :=
  letI := h.forecast.alive.ok.fact
  ⟨h.forecast.alive, h.clean.firm.perturb h.price.std h.price.pos h.field.jet_two,
   h.forecast.clean.ready.perturb h.price.std h.price.pos h.field.heard⟩

protected lemma state : Jet k 0 b (state f - stateT tk - dstateT tk m) x := by
  let := h.forecast.alive.ok.fact
  refine (h.env.jet h.error.std).prodMk (h.error.jet.j2_zero.congr ?_)
  filter_upwards [h.snug.firm.cd, h.clean.firm.cd, h.field.jet_two.cd, h.direction.jet_two.cd]
    with i cf ct cd cm
  exact ((j2_sub_germ cd cm).trans ((j2_sub_germ cf ct).sub (.refl _ _))).symm

lemma state_diff : Jet k 0 a (state f - stateT tk) x := by
  let := h.forecast.alive.ok.fact
  simpa only [Pi.sub_apply, sub_add_cancel] using!
    (h.state.mono_cost h.price.le).add (h.clean.dstate_jet h.direction)

lemma transform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Hy (State → E)} (s : Std YY F)
    (e : Ev (∀ z, State.Good z → ContDiffAt ℝ ∞ F z)) :
    Jet k 0 b (fun y => F (state f y) - F (stateT tk y)
      - fderiv ℝ F (stateT tk y) (dstateT tk m y)) x :=
  letI := h.forecast.alive.ok.fact
  Taylor.second (h.clean.state_jet.of_le h.error.le) h.clean.warm h.error.std
    h.price.std h.price.pos h.state_diff s e h.state (by simpa only [two_mul] using h.price.double)

protected lemma accel : Jet k 0 b (accel f - accelT tk - daccelT tk m) x :=
  (h.transform (.const _) state_resid_cd).congr
    ((accel_germ f x).mono fun e => (e.sub (.refl _ _)).sub (.refl _ _))

lemma accel_diff : Jet k 0 a (accel f - accelT tk) x := by
  let := h.forecast.alive.ok.fact
  simpa only [Pi.sub_apply, sub_add_cancel] using!
    (h.accel.mono_cost h.price.le).add (h.clean.daccel_jet h.direction)

protected lemma lin : Jet k 0 b (lin f - linT tk - dlinT tk m) x :=
  (h.transform (.const _) state_lin_cd).congr
    ((lin_germ f x).mono fun e => (e.sub (.refl _ _)).sub (.refl _ _))

lemma lin_diff : Jet k 0 a (lin f - linT tk) x := by
  let := h.forecast.alive.ok.fact
  simpa only [Pi.sub_apply, sub_add_cancel] using!
    (h.lin.mono_cost h.price.le).add (h.clean.dlin_jet h.direction)

end Prediction

namespace Prediction
variable {r : Hy ℝ} (h : Prediction k a b tk (r • m) f x)
include h

lemma state_smul : Jet k 0 b (state f - stateT tk - r • dstateT tk m) x :=
  h.state.congr ((h.forecast.clean.scale_state h.direction).mono
    fun e => Filter.EventuallyEq.sub (.refl _ _) e)

lemma lin_smul : Jet k 0 b (lin f - linT tk - r • dlinT tk m) x :=
  h.lin.congr ((h.forecast.clean.scale_lin h.direction).mono
    fun e => Filter.EventuallyEq.sub (.refl _ _) e)

lemma accel_smul : Jet k 0 b (accel f - accelT tk - r • daccelT tk m) x :=
  h.accel.congr ((h.forecast.clean.scale_accel h.direction).mono
    fun e => Filter.EventuallyEq.sub (.refl _ _) e)

end Prediction

/-! ## Background forecast -/

@[upar_def] def horizonK : Hy ℕ := health - 10 ^ 26 * A

@[upar_def] def fidelity : Hy ℝ := 100 * (A : ℝ)

variable [Cal.DeviceOK] [CbLow]

namespace Parade
variable (h : Parade x) (p : Forecast tk (x 0))
include h p

section
omit [DrumClean]

lemma field_diff : Jet (horizonK + 2) 0 fidelity (Z₀ - uT tk) x := by
  let := h.alive.ok.fact
  have l : Ev (horizonK + 2 ≤ health) := by upar
  have j : Jet (horizonK + 2) 0 fidelity (Z₀ - U_d) x :=
    (h.error' l).mono_cost (by upar)
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
    j.add ((p.reference_diff (h.radius x (.refl _)) (by upar)).of_le (by upar))

lemma prediction : Prediction horizonK fidelity fidelity tk 0 Z₀ x := by
  let := h.alive.ok.fact
  have l : Ev (horizonK ≤ health + 100) := by upar
  refine ⟨p, (h.radius x (.refl _)).mono (fun r => r.trans (by norm_num)), ?_, .zero l, ?_⟩
  · constructor <;> upar
  · simp only [sub_zero]
    exact ⟨l, h.field_diff p, fun _ e =>
      ((e.inCh h.alive).parade.field_diff (p.ear e)).of_le (.of_forall (by omega))⟩

end

lemma lc_diff : Jet horizonK 0 fidelity (lc 0 - linT tk) x := by
  refine (h.prediction p).lin_diff.congr ?_
  filter_upwards [h.atZ.lc_germ, z_zero] with i e ez
  rw [ez] at e
  exact e.sub (.refl _ _)

end Parade

/-- Reading the displacement at an event: agreement there and at
potential sensors (as germs). -/
structure DrumEcho (n m : Hy Fld) (x : Hy (V 4)) : Prop where
  germ : Ev (m =ᶠ[𝓝 x] n)
  ear (y : Hy (V 4)) : InEar x y → Ev (m =ᶠ[𝓝 y] n)

namespace AtZ
variable {n : Hy Fld} (h : AtZ n x) (p : Forecast tk (x 0))
include h p

omit [DrumClean] in
lemma prediction : Prediction horizonK nCost (2 * nCost) tk n (Z n) x := by
  let := h.alive.ok.fact
  have b := h.parade.prediction p
  refine ⟨p, b.radius, ?_, ?_, ?_⟩
  · constructor <;> upar
  · exact ⟨b.direction.le, h.jet_n.of_le (by upar), fun _ e => (h.ear e).jet_n.of_le (by upar)⟩
  · have e (a b c : Fld) : a + c - b - c = a - b := by abel
    simpa only [Z, e, sub_zero] using!
      b.error.mono_cost (b := 2 * nCost) (by upar)

omit [DrumClean] in
lemma echo (e : DrumEcho n m x) : Prediction horizonK nCost (2 * nCost) tk m (Z n) x :=
  let b := h.prediction p
  ⟨p, b.radius, b.price, b.direction.congr e.germ e.ear,
    b.error.congr (e.germ.mono fun g => Filter.EventuallyEq.sub (.refl _ _) g)
      (fun y hy => (e.ear y hy).mono fun g => Filter.EventuallyEq.sub (.refl _ _) g)⟩

lemma lc_diff : Jet horizonK 0 nCost (lc n - linT tk) x :=
  (h.prediction p).lin_diff.congr (h.lc_germ.mono fun e => e.sub (.refl _ _))

lemma lc_echo {r : Hy ℝ} (e : DrumEcho n (r • m) x) :
    Jet horizonK 0 (2 * nCost) (lc n - linT tk - r • dlinT tk m) x :=
  (h.echo p e).lin_smul.congr (h.lc_germ.mono fun g => (g.sub (.refl _ _)).sub (.refl _ _))

end AtZ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
