module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play.Plant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumTuned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.ExecAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamModeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll.RollListen

/-!
# Playing the low record — anchors for the field and indicial words

Cf. Cg, Cl. The record need not include near-infinite preparation data:
the servo and replay arguments compare against *actual* solutions of
the station linearization. Solutions can vary from one comparison to
the next. Besides the field and slot information these comparisons give
access to indicial identities.

* `Screen`: reading off one slice's worth of indicial words, as well as
  associated estimates and coherence. This reads only the indirect
  variation read off from field and slots, not the direct tape variation.
* `PlayKey`: specifies chamber field and indicial words used in playback,
  on inputs without force.
* `Cast`: witness useful within a window, for the combined response to
  tape messages *and* forcing.
* `Pure`: cancellation for pure tape messages, to very high grade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Param Stab Low Weyl Cal Feas
open Filter
open scoped Topology Matrix.Norms.Elementwise

/-- What we read from a linearized solution, without gauge adjustment. -/
class Screen where
  halo : Family (Plate → Body turf →ₗ[ℝ] (ℝ → Cusp.Word))

export Screen (halo)

@[upar_def] def brightOrder : Hy ℕ := 9*S/10

section
variable [Device]

/-- Smoothness and cost assumptions for reading words at t. -/
structure Bright [Scale] (t a : Hy ℝ) (v : Family (Body turf)) : Prop where
  cd : Ev (ContDiff ℝ brightOrder v.slots)
  slots (u : Hy ℝ) : Lim (u - t) → jnorm brightOrder v.slots u ≲[sub] hh ^ a
  field (x : Hy (V 4)) : Lim (x 0 - t) → Jet brightOrder 0 a v.u.uncurry x

/-- Execution from body observations. -/
structure BrightExec [Session] (W : Work) (c : Var ℝ) (v : Vars (Body turf)) : Prop where
  bright : ∀ [Point], Active W → ∀ t : Hy ℝ, NearTime c t → Bright t 0 v
  field {U : Work} : U ⊒[model] W → ∀ x : Var (V 4), ValidPoint U c x →
    Comp (plan .low) U (v.u.uncurry x)
  slots {U : Work} : U ⊒[model] W → ∀ t : Var ℝ, ValidTime U c t →
    Comp (plan .low) U (v.slots t)

variable [Screen]

class ScreenOk [Bench] [Scope] [Stock] [Annual] : Prop where
  locality [Scale] {z : Hy Plate} : AlivePlate z →
    Ev (∀ v v' : Body turf, ∀ t, v.slots t = v'.slots t →
      (∀ y, rad y ≤ 0.13 → v.u t y = v'.u t y) → halo z v t = halo z v' t)
  read [Scale] {z : Hy Plate} {v : Family (Body turf)} {t a : Hy ℝ} :
    AlivePlate z → Std YY a → Bright t a v →
    Ev ((halo z v t).On (fun m => -1 ≤ m.gain (Scope.rates (ticket z)).weight)) ∧
    Ev ((halo z v t).depth ≤ ellDepth) ∧ Jet (kReader+1) 0 a (halo z v) t
  close [Scale] {z z' : Hy Plate} {v v' : Family (Body turf)} {t : Hy ℝ} :
    AlivePlate z → AlivePlate z' → Ev (cal.Adj z z') →
    Bright t 0 v → Bright t 0 v' →
    ‖v.slots t - v'.slots t‖ ≺[powb] 1 →
    (∀ y : Hy (V 3), Ev (rad y ≤ 0.13) → ‖v.u t y - v'.u t y‖ ≺[powb] 1) →
    ‖halo z v t - halo z' v' t‖ ≺[powb] 1

class ScreenExec : Prop where
  run [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {s : Hy ℕ} {v : Vars (Body turf)} :
    WriteHere W i b s → BrightExec W (start i) v →
    ∀ t : Var ℝ, ValidTime W (start i) t →
    CompW (plan .low) W (halo (cal.labelStack i) v t)

end

section

/-- Chamber field. Cut off abruptly only *outside*. -/
def confine : Ground (EAlg.Ten ℝ) →ₗ[ℝ] Fld where
  toFun u x := if rad (sp x) ≤ Rcpu then u.uncurry x else 0
  map_add' u v := by funext x; simp only [Pi.add_apply]; split <;> simp [Ground.uncurry_apply]
  map_smul' c u := by funext x; simp only [Pi.smul_apply]; split <;> simp [Ground.uncurry_apply]

theorem confine_apply (u : Ground (EAlg.Ten ℝ)) (x : V 4) :
    confine u x = if rad (sp x) ≤ Rcpu then u.uncurry x else 0 := rfl

variable [Bench] [Scope] [Venue] [Display] [Stock] [Annual] [Screen]

/-- Take at the actual ticket. -/
abbrev take : Family (Plate → Take turf) := fun z =>
  (view (ticket z) turf).toTake

/-- Reading of a song. Only uses its body. -/
def listen : Family (Plate → Song turf →ₗ[ℝ] Low.Pair) :=
  fun z => LinearMap.comp
    (LinearMap.prod (confine ∘ₗ (rollT (ticket z)).adjustLinear ∘ₗ Body.u) (halo z))
    Song.body

/-- Actual playback on a tape message sequence. -/
class PlayKey [Tracks] [Playback] : Prop where
  eqn : Ev (wake = fun z => listen z ∘ₗ (take z).response ∘ₗ (take z).wordDrive)

variable [Device] [Cusp.Engine]

/-- Local in the observation point. Comparisons in a window can be anchored
to a song. Smooth remainder fields include the scale correction here.
For the linearization germs we use the *unadjusted* song
(the slot-supplied identity). -/
structure CastAt [Scale] (z : Hy Plate) (bk : Hy Book) (v : Hy Low.Pair)
    (x : Hy (V 4)) (s : Family (Song turf)) (Y : Hy Fld) : Prop where
  tune : Ev ((take z).TuneOn true Set.univ s)
  rates : Ev (s.rates = 0)
  tape : Ev (s.tape = ((take z).wordDrive bk.pages).tape)
  fed : Ev (Cusp.Fed turf (take z).P s.tape)
  bright (t : Hy ℝ) : Bright t (A - 90) s.body
  read : Ev (v.2 = halo z s.body)
  linear : Ev (∀ y, sp y ∈ (take z).tip.footprint (take z).cut (y 0) →
    dlinT (ticket z) v.1 =ᶠ[𝓝 y] (take z).tip.dlc s.tip)
  image (y : Hy (V 4)) : Mic 0 x y →
    Ev (uT (ticket z) y + v.1 y = Y y + ((take z).cusp + (take z).dcusp s).uncurry y)
  continuous (y : Hy (V 4)) : Mic 0 x y → Ev (ContinuousAt Y y)
  spatial (y : Hy (V 4)) : Mic 0 x y →
    Jet (S + B + B/2) 0 (-(3 * b * B)) (fun w => Y (tx (y 0) w)) (sp y)

class Cast [Playback] : Prop where
  atPoint [Scale] {c : Hy ℝ} {R : Hy Fld} {bk : Hy Book} {x : Hy (V 4)} :
    Alive c → Force A R → BookOk c bk → InCh x → NearTime c (x 0) →
    ∃ (s : Family (Song turf)) (Y : Hy Fld),
      CastAt (focus c) bk (play (focus c) R bk) x s Y

/-- Pure variation identity for actual playback; the mode is based at time zero. -/
class Pure [Tracks] : Prop where
  ward [Scale] {z : Hy Plate} : AlivePlate z →
    Ev (∀ w, WOp.glint turf.a w = w →
      let τ := take z
      let s := τ.response (τ.wordDrive (τ.score w))
      s.rates = 0 ∧ ∀ t,
      (τ.tip.dcenter s.tip t + τ.tip.center t * τ.rates.move t w).On
        (fun p => 0.001 * turf.α^2 * Cusp.N turf ≤ p.gain τ.rates.weight))

omit [Cusp.Engine] in
theorem shadow_score [Tracks] [Playback] [Plant] [PlayKey] {z : Hy Plate}
    (period : Ev ((take z).P = cal.P)) :
    Ev (∀ t w, shadow z t w =
      let τ := take z
      listen z (τ.response (τ.wordDrive (τ.score (τ.rates.move (-t) w))))) := by
  filter_upwards [PlayKey.eqn, Plant.rates, period] with _ hw hr hp t w
  have e : (fun p => (rates z).move (cal.time p - t) w) =
      (take z).score ((take z).rates.move (-t) w) := by
    funext p
    rw [hr, Take.score_apply, ← Frame.Rates.move_add, show (take z).P = _ from hp]
    rfl
  change wake z (fun p => (rates z).move (cal.time p - t) w) = _
  rw [e,hw]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Play
