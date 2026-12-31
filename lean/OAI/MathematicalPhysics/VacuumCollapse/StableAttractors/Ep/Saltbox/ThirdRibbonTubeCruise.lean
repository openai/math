module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox.ThirdRibbonTubeSpin

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Stable
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Sym
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODERhythm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord

/-!
# Guided tube: the guide ODE

Over a bounded multiple of the shutter width, follow the guide,
with correction sourced by the tuners. In aiming coordinates this
curve has longitudinal label `z+u`; it solves a normalized
acceleration equation. We prove:

* `Season.durable`: existence through the shutter and stability, comparing at
  shutter precision to an explicit frozen solution. Its velocity is from
  the entrance frame turning; positions found by integrating.
* `Season.riding`: high and low jets by isotropic box estimates for
  the ODE normalized at shutter scale.
* `Season.gliding`: exact ODE holds as a germ (plot and u).
* `Season.loaded`: seed from this curve meets the specification.
  Thus we get the embedding; `Face` will verify Fermi
  properties.

See `Spin` for frozen velocities.

Coordinates: guide parameter u; normalized time t (in units of
shutter width r). Typically `Wide u`, `Short t`.
On plots lift `Context` trajectory (`ride` normalized,
`posn`, `vector` for guide); thus e.g. `P.ride S`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive SpaceMemo
open StableAttractors.Extensions
open scoped Dominance Price

open Ribbon DraftPlan Deck Set _root_.Filter _root_.Function Topology

variable [Epoch] {n : ℕ} {P : Saltbox n} {S : Plot n}

/-! ## Estimates at normalized times -/

open Ray (Phase)
open DraftPlan.Context (Course)
attribute [local fun_prop] ContDiff.xcons ContDiff.xtail contDiff_ixt mv_c

/-- High frequency in normalized units: `rR`. -/
@[expose] def rho (P : Saltbox n) : ℋ ℝ := shutter * P.R

/-- Bounded states, normalized times, etc. -/
abbrev Short {E : Type} [NormedAddCommGroup E] (z : ℋ E) := ordinary.Dom z 1

/-- The corresponding range of guide parameter. -/
abbrev Wide (u : ℋ ℝ) := Short (u / shutter)

variable {t : ℋ ℝ}

lemma Short.wide (h : Short t) : Wide (shutter * t) :=
  h.congr (Ev.all (mul_div_cancel_left₀ _ shutter_pos.ne').symm)

lemma wide {u : ℋ ℝ} (h : Ev (|u| ≤ 16 * shutter)) : Wide u := by
  apply Gauge.Dom.of_const (C := 16)
  evt [h]; price only [h, shutter_pos]

lemma shutter_bd : ordinary.Dom shutter 1 := by dominance only [short_shutter]

lemma pc_price (P : Saltbox n) : Eq (α := ℋ (X n)) P.pc (Price P.D P.A 0 0) := by
  funext
  rw [Price, Real.rpow_zero, one_smul]; rfl

lemma fare_bill (P : Saltbox n) : Weaker P.fare P.pc := by
  rw [P.pc_price]
  exact weaker (by norm_num) (.refl _)

lemma rho_upper : K.g.Dom P.rho P.R := by unfold rho; dominance only [shutter_bd]

variable [Resources]

lemma Accept.rho_lower (h : P.Accept) : K.g.Dom (1 : ℋ ℝ) P.rho := by
  unfold rho
  dominance only [h.normal_rate, show Ev (0 < shutter) from Ev.all shutter_pos]

/-- Normalized estimate in original coordinates for the tuners
(the curve gets the acceleration tuner as input). Use their
smallness to absorb an extra plot discount and pay through
140 derivatives with unit costs. -/
lemma Season.fine (h : P.Season S) (u : ℋ ℝ) : P.Fine u S := by
  have hb : K.g.Sym ⊤ (uncurry S) (P.p, u)
      (Sum.elim P.fare (fun _ => P.R)) (P.R⁻¹ ^ 141) Mask.simple.left := by
    have : Ladder := Resources.rates -- for price
    have hm : K.g.Dom (P.ℓ ^ (0.02 : ℝ)) (P.R⁻¹ ^ 141 * salt ^ (0.00005 : ℝ)) := by
      unfold salt
      dominance only [P.waist_pos, P.charge, h.cap.mono (·.2), h.Rpos]
    refine shrink h.req.lanes (h.state u) ?_ fun i => ?_
    · dominance only [hm, Tariff.salt_pos, Fleck.zero_iff.mp Tariff.small_salt]
    · simpa only [mul_assoc] using! hm.mul_right (P.pc i)

  have hr := h.unit
  have hl : ordinary.Sym 140 (uncurry S) (P.p, u)
      (Sum.elim P.fare (fun _ => 1)) 1 Mask.simple.left := by
    refine ⟨hb.uc.lower le_top, fun w hw hm => ?_⟩
    have hcost (i : Fin n ⊕ Unit) : K.g.Dom (Sum.elim P.fare (fun _ => P.R) i)
        (P.R * Sum.elim P.fare (fun _ => 1) i) := by
      cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> dominance only [hr]
    have hd := scale_prod hr hcost w (k := 140) (by exact_mod_cast hw)
    dominance only [hb.bound w le_top hm, hd, short_shutter, h.normal_rate]
  exact ⟨⟨hb.mono (by dominance only [hr]), hl.of_ordinary,
    hl.onFiber.lower (show (1 : ℕ∞) ≤ 140 by decide)⟩,
    hb.drift.mono (by dominance only [hr])⟩

/-- Scoped estimates after scaling. High tier cost and saving
`rR`. Plot and low-tier costs as in the aiming chart (`fare`, 1). -/
abbrev Easy (P : Saltbox n) {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (z : ℋ E) :=
  P.Clear z P.rho P.rho (F := F)

omit [Resources] in
/-- Upgrade the high saving to `R` by scaling by `r`. -/
lemma Easy.step {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℋ E} {f : ℋ (X n → E → F)}
    (hf : P.Easy z f) :
    P.Clear z P.rho P.R (fun q y => shutter • f q y) := by
  refine ⟨((Scope.Solid.const shutter_bd).smul hf.toSolid).mono (by dominance only), ?_⟩
  have hl : K.g.Dom (ContinuousLinearMap.lsmul ℝ ℝ (E := F) shutter) shutter :=
    Gauge.Dom.refl.clm _
  exact (hf.glide.map hl).mono (by unfold rho; dominance only)

/-! ## Normalized field

Use t; phase = positions (relative to entrance, in shutter units,
omitting the known zeroth component) and velocities k.
Joint variable of time and phase: `Slice`.

Reveal main term of the scaled field and its remainder.
-/

abbrev Slice := ℝ × Course

@[expose] section

/-- Corresponding aiming position. -/
def foot (P : Saltbox n) : ℋ (X n → Slice → X 4) :=
  fun q z => (P.C q).coords (shutter * z.1) z.2.1

def stepSize (z : Slice) : X 4 := X.cons (z.1 - origin) z.2.1

def density (t : ℝ) := Shutter.W 1 t

/-- Veer in normalized units. -/
def wave (P : Saltbox n) : ℋ (X n → ℝ → X 4) :=
  fun q t => (P.C q).flash (density t)

def leading [Cur] (c : Context) (w x k : X 4) : Course :=
  (X.tail (c.track x k), (c.send x k).mv (c.pitch x k • w))

/-- Tuner and host connection contributions. -/
def correctionField (P : Saltbox n) (S : Plot n) : ℋ (X n → Slice → Course) :=
  fun q z =>
    let x := P.foot q z
    let k := z.2.2
    (0, ((P.C q).send x k).mv (S q (shutter * z.1)).1 + (P.C q).bend x k)

def fields (P : Saltbox n) (S : Plot n) : ℋ (X n → ℝ → Course → Course) :=
  fun q => (P.C q).field (S q)

end

section
omit [Resources]

lemma foot_eq [Cur] (q z) :
    P.foot q z = (P.C q).start + shutter • stepSize z := by
  unfold foot stepSize Context.coords Context.z
  rw [show _ - entryU + shutter * z.1 = (P.C q).start 0 + shutter * (z.1 - origin) by
    unfold entryU; ring]
  rw [X.cons_add, X.cons_tail, X.cons_smul]

lemma density_eq [Cur] (t : ℝ) :
    density t = shutter * Shutter.W shutter (shutter * t) := by
  simp only [density, Shutter.W, Shutter.χ, div_one, mul_div_cancel_left₀ _ shutter_pos.ne']
  rw [mul_div_cancel₀ _ shutter_pos.ne']

lemma wave_eq [Cur] (q t) :
    P.wave q t = shutter • (P.C q).veer (shutter * t) := by
  rw [wave, density_eq, Context.veer, flash_eq, flash_eq, mul_smul]

lemma field_eq [Cur] (q) (z : Slice) :
    P.fields S q z.1 z.2 =
      leading (P.C q) (P.wave q z.1) (P.foot q z) z.2.2 - shutter • P.correctionField S q z := by
  dsimp only [leading, correctionField]
  rw [wave_eq, smul_comm _ shutter, Mat.mv_smul]
  refine Prod.ext (by rw [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero]; rfl) ?_
  rw [Prod.snd_sub, Prod.smul_snd, ← smul_sub, ← sub_sub, ← Mat.mv_sub]
  rfl

end

/-! ## A frozen comparison solution -/

@[expose] section

def progress : ℋ (ℝ → ℝ) := Shutter.V shutter
def angle : ℋ (ℝ → ℝ) := fun t => progress (shutter * t)

/-- Frozen velocity in normalized time. -/
def target (P : Saltbox n) : ℋ (ℝ → X 4) := fun t => nose (P.C P.p) (angle t)

/-- Normalized field at frozen state, omitting correction. -/
def current (P : Saltbox n) : ℋ (ℝ → Course) :=
  fun t => leading (P.C P.p) (P.wave P.p t) (P.C P.p).start (P.target t)

/-- Frozen phase: position by integration. -/
def frozen (P : Saltbox n) : ℋ (ℝ → Course) := fun t =>
  (∫ s in origin..t, (P.current s).1, P.target t)

def initial (P : Saltbox n) : ℋ (X n → Course) :=
  fun q => (P.C q).initial

/-- Actual trajectory, for the current tuners. -/
def ride (P : Saltbox n) (S : Plot n) : ℋ (X n → ℝ → Course) :=
  fun q => (P.C q).ride (S q)

end

section
omit [Resources]

lemma angle_deriv [Cur] (t) :
    HasDerivAt angle (density t) t := by
  rw [density_eq t, mul_comm]
  apply (Shutter.V_deriv shutter _).comp t
  simpa using (hasDerivAt_id' t).const_mul shutter

lemma progress_in (u : ℋ ℝ) : Ev (progress u ∈ Icc 0 1) :=
  Ev.all ⟨Shutter.V_nonneg shutter_pos _, Shutter.V_le_one shutter_pos _⟩

lemma progress_bd (u : ℋ ℝ) : Short (progress u) := by
  apply Gauge.Dom.of_le; evt [progress_in u] with h; price!

lemma angle_start [Cur] : angle origin = 0 :=
  Shutter.V_eq_zero shutter_pos (by unfold origin; price only [shutter_pos])

lemma angle_bd (t : ℋ ℝ) : Short (angle t) := progress_bd _

lemma target_c [Cur] (P : Saltbox n) : ContDiff ℝ 1 P.target := by
  have ha : ContDiff ℝ 1 angle :=
    ((Shutter.V_smooth shutter).of_le (by simp)).comp (by fun_prop)
  exact (nose_smooth _).comp ha

lemma target_deriv [Cur] (h : Spark (P.C P.p)) (t) :
    HasDerivAt P.target (P.current t).2 t :=
  h.motion (angle_deriv t)

lemma current_c [Cur] (h : Spark (P.C P.p)) : Continuous P.current := by
  change Continuous fun t => ((P.current t).1, (P.current t).2)
  apply Continuous.prodMk
  · apply ContDiff.continuous (𝕜 := ℝ) (n := 1)
    simp only [current, leading, Context.track, Context.tangent, target, h.tuned]
    apply ContDiff.xtail
    apply mv_c contDiff_const
    exact ContDiff.fun_smul contDiff_const P.target_c
  · exact (P.target_c.continuous_deriv le_rfl).congr (fun t => (target_deriv h t).deriv)

lemma frozen_deriv [Cur] (h : Spark (P.C P.p)) (t) :
    HasDerivAt P.frozen (P.current t) t :=
  ((current_c h).fst.integral_hasStrictDerivAt ..).hasDerivAt.prodMk (target_deriv h _)

lemma onboard [Cur] : P.frozen origin = P.initial P.p := by
  simp [frozen, target, initial, Context.initial, angle_start, nose_zero]

omit [Epoch]

lemma Short.dur (h : Short t) : Short (t - origin) := h.sub (.const _)

lemma Short.seg (h : Short t) {s : ℋ ℝ} (hs : Ev (s ∈ uIcc origin t)) : Short s := by
  simp only [← segment_eq_uIcc] at hs
  exact ((h.dur.segment_left hs).add (.const origin)).congr (.all (sub_add_cancel ..))

end

namespace Accept
variable (h : P.Accept)
include h

lemma target_bd (t : ℋ ℝ) : Short (P.target t) :=
  h.nose_bd (angle_bd _)

lemma frozen_bd (ht : Short t) : Short (P.frozen t) := by
  refine Gauge.Dom.prodMk ((Ode.Mass.one ht.dur).dom_integral (fun s _ => ?_)) (h.target_bd t)
  simpa only [one_mul] using! ((h.stance (angle_bd s) (.refl _)).track.here.clm (X.tailL 3))

lemma initial_plot : P.Still P.initial :=
  h.k.post (fun z => (0, z)) (by fun_prop)

end Accept

/-! ## Estimates of the field -/

lemma Couple.leading
    {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I] {z : ℋ E} {c : ℋ ℝ}
    {x k w : ℋ (X n → E → X 4)}
    (h : P.Couple z c x k) (hw : P.Clear z c c w) :
    P.Clear z c c (fun q y => leading (P.C q) (w q y) (x q y) (k q y)) :=
  (h.track.pair (h.send.pair (h.pitch.pair hw))).post
    (fun z => (X.tail z.1, z.2.1.mv (z.2.2.1 • z.2.2.2))) (by fun_prop)

/-- Strip around frozen solution. -/
@[expose] def Strip (P : Saltbox n) (z : ℋ Slice) :=
  Short z.1 ∧ Fleck z.2 (P.frozen z.1)

omit [Resources] in
lemma strip (ht : Short t) : P.Strip (t, P.frozen t) := ⟨ht, .refl _⟩

variable {z : ℋ Slice}

namespace Accept
variable (h : P.Accept)
include h

lemma short (hz : P.Strip z) : Short z :=
  hz.1.prodMk (hz.2.bounded (h.frozen_bd hz.1))

lemma slice (hz : P.Strip z) : P.Easy z (fun _ z => z) :=
  Clear.id h.rho_lower (h.short hz)

lemma step_size (hz : P.Strip z) : P.Easy z (fun _ => stepSize) :=
  (h.slice hz).post _ (by unfold stepSize; fun_prop)

lemma foot_step (hz : P.Strip z) :
    ordinary.Dom (P.foot P.p z - (P.C P.p).start) shutter := by
  simp only [foot_eq, add_sub_cancel_left]
  dominance only [(h.step_size hz).here]

lemma foot_near (hz : P.Strip z) :
    Twin (P.foot P.p z) (P.C P.p).start :=
  Twin.of_right h.start.here (h.foot_step hz).of_ordinary

/-- Position and velocity estimates. Note position is within shutter
error of the start; it is normalized in aiming coordinates with
higher saving (`R`, not just `rR`). This lets us feed it to
the aiming geometry at `R`. -/
lemma pair (hz : P.Strip z) : P.Couple z P.rho P.foot (fun _ y => y.2.2) where
  toAccept := h
  pos := ((h.start.again.pair (h.step_size hz).step).post
    (fun z => z.1 + z.2) (by fun_prop)).eq (Ev.all (fun q z => foot_eq ..))
  vel := (h.slice hz).second.second
  onZone := h.stationed.move (h.foot_near hz).fleck
  lower := h.rho_lower
  upper := rho_upper
  safe := (h.stance (angle_bd z.1) ((h.foot_near hz).fleck.pair hz.2.snd)).safe

lemma wave_plot (hz : P.Strip z) : P.Easy z (fun q z => P.wave q z.1) := by
  have hp := (h.slice hz).first.post _ (Shutter.W_smooth 1)
  exact (hp.pair (h.w.again.spend h.rho_lower rho_upper)).post (fun z => ixt 0 ((z.1 / 2) • z.2) 0)
    (by fun_prop)

end Accept

namespace Season
variable (h : P.Season S)
include h

lemma corrective (hz : P.Strip z) : P.Easy z (P.correctionField S) := by
  have hs := (h.slice hz).first
  have hw := ((Easy.step hs).next (h.fine _).first).spend h.rho_lower rho_upper
  have g := h.pair hz
  exact ((g.send.pair hw).pair g.bend).post
    (fun z => (0, z.1.1.mv z.1.2 + z.2)) (by fun_prop)

/-- Field estimates throughout the strip. -/
lemma field (hz : P.Strip z) :
    P.Easy z (fun q => uncurry (P.fields S q)) := by
  have hf := (h.pair hz).leading (h.wave_plot hz)
  have hc := (h.corrective hz).step.spend h.rho_lower rho_upper
  exact ((hf.pair hc).post (fun z => z.1 - z.2) (by fun_prop)).eq (Ev.all field_eq)

/-! ## Stability -/

/-- At frozen phase, equation residual is a shutter error. -/
lemma residual (ht : Short t) :
    Twin (P.fields S P.p t (P.frozen t)) (P.current t) := by
  have hz : P.Strip (t, P.frozen t) := strip ht
  have hc : Twin (shutter • P.correctionField S P.p (t, P.frozen t)) 0 :=
    Twin.of_right .zero (by dominance only [(h.corrective hz).here])
  have hf := h.duo (angle_bd t) ((h.foot_near hz).pair (.refl (h.target_bd t)))
    (fun q => leading (P.C q) (P.wave P.p t)) (fun _ g => g.leading (.const (h.wave_plot hz).here))
  exact ((hf.subtract hc).eq (Ev.all (sub_zero _))).left_eq
    (Ev.all (field_eq (P := P) (S := S) P.p (t, P.frozen t)).symm)

variable {y : ℋ Course}

lemma core (hy : P.Strip (t, y)) :
    ordinary.Sym 1 (P.fields S P.p t) y 1 1 :=
  ((h.field hy).compact.cost (c' := Sum.elim 1 1)
    (by rintro (_|_) <;> exact .refl)).curryRight (fun _ _ => by simp)

lemma safe (hy : P.Strip (t, y)) :
    Ev (Ode.Regular (P.fields S P.p) t y) ∧
    ordinary.Dom (P.fields S P.p t y - P.fields S P.p t (P.frozen t)) (1 * ‖y - P.frozen t‖) := by
  constructor
  · exact ((h.field hy).compact.uc.ev_one le_rfl).mono
      fun hc => Ode.regular_of_contDiffAt hc (by simp)
  · simpa only [one_mul] using! Twin.slope hy.2 (fun _ hz => h.core ⟨hy.1, hz⟩)

/-- Flows; actual trajectory close to frozen by Grönwall. -/
lemma durable (ht : Short t) :
    Ev (Ode.Flows (P.fields S P.p) origin t (P.initial P.p)) ∧
      Twin (P.ride S P.p t) (P.frozen t) := by
  have hm := Ode.Mass.one ht.dur
  let δ : ℋ ℝ := shutter ^ (0.5 : ℝ)
  have hp : Ev (0 < shutter) := Ev.all shutter_pos
  have hd : ¬ K.g.Dom δ shutter := by unfold δ; dominance only [short_shutter, hp]
  have hs : ¬ K.g.Dom (1 : ℋ ℝ) δ := by unfold δ; dominance only [short_shutter, hp]
  obtain ⟨hf, hg⟩ := Ode.stable_gronwall (v := P.fields S P.p) (x := P.initial P.p)
    (h.spark.mono fun h r _ => (frozen_deriv h r).hasDerivWithinAt)
    (h.spark.mono fun h => (current_c h).intervalIntegrable ..)
    hm.1 (by simpa using! hm.exp) (hm.gauge _)
    hd (.congr .zero (Ev.all (by intro; rw [onboard, sub_self])))
    (fun r hr => by simpa only [one_mul] using! (h.residual (ht.seg hr)).diff)
    (fun r hr y hy =>
      have hz : Fleck y (P.frozen r) := .of_not_lo (by dominance only [hy, hs])
      h.safe ⟨ht.seg hr, hz⟩)
  exact ⟨hf, Twin.of_right (h.frozen_bd ht) (hg t (Ev.all right_mem_uIcc))⟩

lemma flows (ht : Short t) :
    Ev (Ode.Flows (P.fields S P.p) origin t (P.initial P.p)) :=
  (h.durable ht).1

lemma near (ht : Short t) :
    Twin (P.ride S P.p t) (P.frozen t) :=
  (h.durable ht).2

/-! ## Jets of the ride -/

lemma along (ht : Short t) : P.Strip (t, P.ride S P.p t) := ⟨ht, (h.near ht).fleck⟩

/-- Regularity and existence locally in plot and time. -/
lemma active (ht : Short t) :
    UCAt ⊤ (uncurry (P.ride S)) (P.p, t) ∧
      Ev (∀ᶠ z : X n × ℝ in 𝓝 (P.p, t),
        Ode.Flows (P.fields S z.1) origin z.2 (P.initial z.1)) :=
  (Ode.ivp_reg (v := P.fields S) le_top (.const origin) h.initial_plot.sym.uc (h.flows ht)
    (fun _ hr => (h.field (h.along (ht.seg hr))).high.uc) :)

/-- Propagate the drift on the normalized trajectory with isotropic
box pricing (frequency w); field drift and initial drift have the
corresponding saving, and low, ordinary estimates give control of
exponential factor. -/
lemma ivp (ht : Short t) {j : ℕ∞} {w : ℋ ℝ}
    (hj : 1 ≤ j) (hw : K.g.Dom (1 : ℋ ℝ) w) (hw' : K.g.Dom w P.R)
    (hf : ∀ z : ℋ Slice, P.Strip z →
        K.g.Drift j (uncurry (fun q => uncurry (P.fields S q))) (P.p, z)
          (Sum.elim P.fare (fun _ => w)) (w⁻¹) Mask.simple.left) :
    K.g.Drift j (uncurry (P.ride S)) (P.p, t)
      (Sum.elim P.fare (fun _ => w)) (w⁻¹) Mask.simple.left := by
  have hb : Ode.BoxField K.g j (P.fields S) P.p (P.ride S P.p) origin t P.fare
      (fun _ _ => w) (fun _ => w) Mask.simple := by
    refine .of_gronwall hj (.one ht.dur.of_ordinary) ?_ (by intros; exact .refl) ?_ ?_
    · intro r hr
      have hz := h.along (ht.seg hr)
      refine ⟨hw, fun i => ⟨?_, ?_⟩⟩
      · exact ((h.field hz).here.of_ordinary.clm (Axes.coord i)).trans (by dominance only [hw])
      · exact (((hf _ hz).coord i).mono (by dominance only)).cost (by
          rintro (_|(_|_)) <;> exact .refl)
    · exact Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hr =>
        slice_uc (h.active (ht.seg hr)).1 0 le_top
    · refine Gauge.Dom.of_ordinary ((Ode.Mass.one ht.dur).gronwall fun _ hr => ?_)
      have hs := ht.seg hr
      exact ((h.core (h.along hs)).drift.d1_one le_rfl).norm
  have hi : K.g.Drift j P.initial P.p P.fare (w⁻¹) Mask.simple :=
    (h.initial_plot.glide.onBase.lower le_top).mono (by dominance only [hw, hw'])
  exact .of_coord (Ode.BoxField.drift_ivp (x := P.initial) hb hj (h.flows ht) hi.coord :)

/-- Thus the ride estimates, by high and low applications together. -/
lemma riding (ht : Short t) : P.Easy t (P.ride S) := by
  have hd := h.ivp ht le_top h.rho_lower rho_upper fun _ hz =>
    (h.field hz).glide.mono (by dominance only)
  have hl := h.ivp ht (j := 140) (by decide) .refl h.budget fun _ hz =>
    (h.field hz).low.drift.mono (by dominance only)
  have hv := (h.near ht).left
  refine ⟨⟨(hd.mono (by dominance only [h.rho_lower])).sym hv.of_ordinary,
    (hl.mono (by dominance only)).sym hv.of_ordinary, ?_⟩, hd.mono (by dominance only)⟩
  exact compact_one (hd.onFiber.uc.lower le_top) hv fun _ =>
    (h.field (h.along ht)).here.congr ((h.flows ht).mono fun h => h.hasDerivAt.deriv.symm)

end Season

/-! ## Shutter trajectory

Return to the guide with original parameter u. Combine:

* Pointwise comparison to frozen model (`motion`);
  thus we have estimates in all position and velocity variables
  at such points (`guided`).
* Estimates along the guide, still using scaled time (`cruising`). -/

@[expose] section

section
variable [Cur] (c : Context) (S : Context.State)

/-- Guide velocity tracks k; k evolves by the prescribed forcing. -/
structure Glides (u : ℝ) : Prop where
  pitch : 0 < c.pitch (c.posn S u) (c.vector S u)
  pos : HasDerivAt (c.posn S) (c.track (c.posn S u) (c.vector S u)) u
  vel : HasDerivAt (c.vector S) (c.steer S u (c.posn S u) (c.vector S u)) u

end

variable (P : Saltbox n) (S : Plot n)

def posn : ℋ (X n → ℝ → X 4) := fun q => (P.C q).posn (S q)
def vector : ℋ (X n → ℝ → X 4) := fun q => (P.C q).vector (S q)

end

variable {u : ℋ ℝ}

/-- Pass a function of guide time to normalized time. -/
@[expose] def zip {F : Type} (f : ℋ (X n → ℝ → F)) : ℋ (X n → ℝ → F) :=
  fun q t => f q (shutter * t)

omit [Resources] in
lemma zip_guide [Cur] (q t) :
    zip (P.posn S) q t = P.foot q (t, P.ride S q t) ∧
    zip (P.vector S) q t = (P.ride S q t).2 := by
  dsimp only [zip, posn, vector, Context.posn, Context.vector]
  rw [mul_div_cancel_left₀ _ shutter_pos.ne']
  exact ⟨rfl, rfl⟩

omit [Resources] in
lemma boards [Cur] (c : Context) (S : Context.State) :
    c.posn S entryU = c.start ∧ c.vector S entryU = c.k0 := by
  have he : (entryU : ℝ) / shutter = origin := mul_div_cancel_right₀ _ shutter_pos.ne'
  simp only [Context.posn, Context.vector, Context.ride, he, Ode.flow_self, Context.initial,
    Context.coords, Context.z, smul_zero, add_zero, sub_add_cancel, X.cons_tail, and_self]

namespace Season
variable (h : P.Season S)
include h

lemma launch (hu : Wide u) :
    ordinary.Dom (P.posn S P.p u - (P.C P.p).start) shutter := by
  refine (h.foot_step (h.along hu)).congr ?_
  evt []
  dsimp only [foot]
  rw [mul_div_cancel₀ _ shutter_pos.ne']; rfl

/-- Position stays near the start. -/
lemma launching (hu : Wide u) : Twin (P.posn S P.p u) (P.C P.p).start :=
  Twin.of_right h.start.here (h.launch hu).of_ordinary

lemma zone (hu : Wide u) : P.Zone (P.posn S P.p u) :=
  h.stationed.move (h.launching hu).fleck

/-- Guide state matches frozen entrance turn. -/
lemma motion (hu : Wide u) :
    Twin (P.posn S P.p u, P.vector S P.p u) (P.model (progress u)) := by
  refine (h.launching hu).pair ((h.near hu).snd.eq ?_)
  evt []
  rw [frozen, target, angle, mul_div_cancel₀ _ shutter_pos.ne']

lemma guided (hu : Wide u) : P.Stance (P.posn S P.p u, P.vector S P.p u) :=
  h.stance (progress_bd u) (h.motion hu).fleck

lemma pitch_near (hu : Wide u) : Twin (P.freq S P.p u) (P.C P.p).a0 :=
  (h.duo (progress_bd u) (h.motion hu) (fun q => (P.C q).pitch) (fun _ g => g.pitch)).eq
    (h.spark.mono fun hs => hs.tuned _)

lemma freq_positive (hu : Wide u) : Ev (0 < P.freq S P.p u) :=
  ((h.pitch_near hu).fast h.boost.1 h.boost.2).1

/-- Normalized estimates of position and velocity. -/
lemma cruising (ht : Short t) :
    P.Couple t P.rho (zip (P.posn S)) (zip (P.vector S)) := by
  have hg := h.pair (h.along ht)
  have hj := (Clear.id h.rho_lower ht).pair (h.riding ht)
  exact ⟨⟨h.toAccept,
    (hj.next hg.pos).eq (Ev.all fun q t => (zip_guide q t).1),
    (hj.next hg.vel).eq (Ev.all fun q t => (zip_guide q t).2),
    h.zone ht.wide, h.rho_lower, rho_upper⟩, (h.guided ht.wide).safe⟩

end Season

/-! ## Unscale estimates -/

section
omit [Resources]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (X n → ℝ → F)} {c d w : ℋ ℝ}

/-- Unscaling derivative estimates. -/
lemma unzip {j : ℕ∞}
    (hf : K.g.Sym j (uncurry (zip f)) (P.p, u / shutter)
      (Sum.elim P.fare (fun _ => c)) 1 Mask.simple.left)
    (hd : K.g.Dom (c / shutter) d) :
    K.g.Sym j (uncurry f) (P.p, u)
      (Sum.elim P.fare (fun _ => d)) 1 Mask.simple.left := by
  refine (hf.fiber (g := fun z => z.2 / shutter) (shutter_fit hd)).congr ?_
  exact Ev.all (Eventually.of_forall fun z =>
    congrArg (f z.1) (mul_div_cancel₀ _ shutter_pos.ne').symm)

lemma Clear.fastZip (hf : P.Clear (u / shutter) P.rho w (zip f)) :
    K.g.Sym ⊤ (uncurry f) (P.p, u) (Sum.elim P.fare (fun _ => P.R)) 1 Mask.simple.left :=
  unzip (c := P.rho) hf.high (by unfold rho; dominance only)

lemma Clear.slowZip (hf : P.Clear (u / shutter) P.rho w (zip f)) :
    K.g.Sym 140 (f P.p) u (fun _ => shutter⁻¹) 1 :=
  (unzip (c := 1) (d := shutter⁻¹) hf.low (by dominance only)).onFiber

end

namespace Season
variable (h : P.Season S)
include h

lemma posn_reg (hu : Wide u) : UCAt ⊤ (uncurry (P.posn S)) (P.p, u) :=
  (h.cruising hu).pos.fastZip.uc

lemma freq_jet (hu : Wide u) : P.T.J P.p (P.freq S) u 0 (fun _ => P.R) 1 := by
  have hz : P.Easy (u / shutter) (zip (P.freq S)) := (h.cruising hu).pitch
  refine hz.fastZip.cost ?_
  rintro (i|i)
  · exact P.fare_bill i
  · exact .refl

end Season

/-! ## Thus the exact guide equation -/

omit [Resources] in
lemma glide_ride [Cur] (c : Context) (S : Context.State) (u : ℝ)
    (hl : Lit c (c.posn S u))
    (ha : 0 < c.freq S u)
    (hd : HasDerivAt (c.ride S)
      (c.field S (u / shutter) (c.ride S (u / shutter))) (u / shutter)) :
    Glides c S u := by
  let Y (s) := c.ride S (s / shutter)
  let v := c.track (c.posn S u) (c.vector S u)
  let a := c.steer S u (c.posn S u) (c.vector S u)
  unfold Context.field at hd
  rw [mul_div_cancel₀ _ shutter_pos.ne'] at hd
  have hy : HasDerivAt Y (shutter⁻¹ • (X.tail v, shutter • a)) u :=
    (hd.scomp u (show HasDerivAt (fun z => z / shutter) shutter⁻¹ u by
      simpa using (hasDerivAt_id' u).div_const shutter) :)
  refine ⟨ha, ?_, ?_⟩
  · have hx := hy.fst_val.const_smul shutter
    simp only [Prod.smul_fst, smul_inv_smul₀ shutter_pos.ne'] at hx
    have hv : v 0 = 1 := hl.track_one ha.ne'
    exact (((hasDerivAt_id' u).const_add _).xcons (hx.const_add _)).congr_deriv
      (show X.cons 1 (X.tail v) = v by rw [← hv, X.cons_tail])
  · simpa only [Prod.smul_snd, inv_smul_smul₀ shutter_pos.ne'] using! hy.snd_val

namespace Season
variable (h : P.Season S)
include h

lemma gliding (hu : Wide u) :
    Ev (∀ᶠ z : X n × ℝ in 𝓝 (P.p, u), Glides (P.C z.1) (S z.1) z.2) := by
  evt [(h.active hu).2, h.lit (h.zone hu), (h.posn_reg hu).continuous,
    h.freq_positive hu, (h.freq_jet hu).uc.continuous] with ha hl hx hp hf
  filter_upwards [(continuousAt_fst.prodMk (continuousAt_snd.div_const shutter)).eventually ha,
    (continuousAt_fst.prodMk hx).eventually hl, hf.eventually (lt_mem_nhds hp)]
    using fun _ hd hl hp => glide_ride _ _ _ hl hp hd.hasDerivAt

/-- Position has bounded first derivative even in `u`. -/
lemma calm (hu : Wide u) : ordinary.Sym 1 (P.posn S P.p) u 1 1 :=
  compact_one ((slice_uc (h.posn_reg hu)).lower le_top)
    (h.launching hu).left (fun _ => (h.guided hu).track.here.congr <|
      (h.gliding hu).mono fun hg => hg.self_of_nhds.pos.deriv.symm)

end Season

/-! ## Loading the seed -/

/-- Ruling and waist clock prescription from aiming position. -/
@[expose] def arcPlot (P : Saltbox n) : ℋ (X n → X 4 → Phase 3 × ℝ × ℝ × ℝ) :=
  fun q x => ((P.C q).label x, x 3, (P.C q).null x 0, (P.C q).corrected x)

lemma Accept.arc_plot (h : P.Accept) {x : ℋ (X 4)} (hx : P.Zone x) :
    P.Fine x P.arcPlot := by
  have hp := h.dial_fine hx
  exact ((hp.pair (h.null hx)).pair (h.correction hx)).post
    (fun z => (z.1.1.2, z.1.1.1, z.1.2 0, z.2)) (by fun_prop)

namespace Season
variable (h : P.Season S)
include h

lemma arc_now (hu : Wide u) :
    ordinary.Sym 1 (P.seed S P.p).arc u 1 1 :=
  ((h.calm hu).drift.fits_one.postSym (h.arc_plot (h.zone hu)).compact :)

lemma seed_easy (ht : Short t) :
    P.Easy t (zip (fun q => (P.seed S q).coords)) := by
  have g := h.cruising ht
  exact (g.carries (h.arc_plot g.onZone)).pair g.lift

lemma brief (hu : Wide u) : ordinary.Dom (P.posn S P.p u 3) shutter := by
  refine ((h.launch hu).clm (ContinuousLinearMap.proj 3)).congr ?_
  evt [h.start_time] with he
  simp [he]

/-- The seed is ready for building. Its entries besides lift
even have the compact bound through order one, as position functions. -/
lemma loaded : P.D.Loaded P.A (P.seed S) where
  base := {
    compact := fun u hw =>
      have hu := wide hw
      have hx := h.zone hu
      ⟨h.arc_now hu, (h.guided hu).lift.here, h.brief hu, h.toAccept.speed hx⟩
    key := fun _ hu => (h.near_dial (h.zone (wide hu))).snd
    high := fun _ hu => (h.seed_easy (wide hu)).fastZip.onFiber
    low := fun _ hu => (h.seed_easy (wide hu)).slowZip
  }
  plotted t u hu := (h.seed_easy (wide hu)).fastZip.cost (by
    rintro (i|i)
    · exact weaker (show (0.00001 : ℝ) ≤ 0.00005 by norm_num) (h.rate 0 t) i
    · exact .refl)
  freeze t := h.label_fee (show (0.00001 : ℝ) ≤ 1 by norm_num) t

lemma etched : Etch P.D P.A (P.seed S) :=
  Resources.salon.inner h.ok h.req.toInner h.loaded

end Season

/-! ## The annular inputs -/

omit [Resources] in
lemma label_wide (hu : P.T.Label u) : Wide u := by
  change Ev (|u| ≤ 8 * shutter) at hu
  apply wide
  evt [hu]
  price

omit [Resources] in
lemma Still.cost {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (X n → F)}
    (hf : P.Still f) : K.g.Sym ⊤ f P.p P.pc 1 Mask.simple :=
  hf.sym.cost P.fare_bill

lemma Accept.harmonic (h : P.Accept) (j : ℕ) :
    P.Still (fun q => (P.C q).harmonic j) := by
  unfold Context.harmonic
  by_cases hj : j < txJ
  · simp only [dite_eq_left hj]
    have hc : ContDiff ℝ (⊤ : ℕ∞) Leg.fromC := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact Complex.reCLM.contDiff
      · exact Complex.imCLM.contDiff
    exact h.icon.second.second.second.post
      (fun z => ((j + 1).factorial : ℝ) • Leg.fromC (Complex.conjCLE (z ⟨j, hj⟩)))
      (by fun_prop)
  · simp only [dite_eq_right hj]
    exact .const .zero

namespace Season
variable (h : P.Season S)
include h

lemma ann : P.T.AnnOK P.p (P.ann S) where
  orth := h.sparkly.mono fun hk => hk.mono fun _ hs => hs.orth
  w := h.w.cost
  O := h.O.cost
  c u _ := (h.state u).snd.mono (by
    change K.g.Dom (P.ℓ ^ (0.02 : ℝ)) (P.ℓ ^ (0.015 : ℝ))
    dominance only [P.waist_pos, P.charge])

lemma geometry : P.T.Geometry P.p (P.tube S) :=
  h.etched.product.geometry

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Saltbox
