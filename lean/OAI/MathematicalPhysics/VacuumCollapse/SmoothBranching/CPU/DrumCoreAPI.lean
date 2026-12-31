module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUDrumStateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbLowPass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Actual drum API

The core properties of the equation, its reference and background
fields `Z n`, and its local coefficients `lc n`. This is the
actual drum (against which replay is performed), with no station data
required here.

* `DrumOK`: environment estimates, regularity and equations.
* Input lemmas: on legal fields.
* Background estimates: through `health`, also `Typed`, path
  regularity, comparison with the baseline, and bounds for local
  coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open EAlg WJ Ultra Param
open scoped Matrix.Norms.Elementwise
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- An envelope for the sensors pertinent at an event. -/
structure InEar (x y : Hy (V 4)) : Prop where
  time : Lim (y 0 - x 0)
  radius : Ev (rad (sp y) ≤ 0.121)

/-- Legal input at an event for sensing. -/
structure SlicePrior (f : Hy Fld) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ 1 f x)
  lim : Lim ‖j1 f x‖
  good : Warm Reduced.Good (f x)

def ReadyAt (f : Hy Fld) (x : Hy (V 4)) :=
  ∀ y : Hy (V 4), InEar x y → SlicePrior f y

/-- Through two derivatives, for using the equation locally. -/
structure Firm (f : Hy Fld) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ 2 f x)
  lim : Lim ‖j2 f x‖
  good : Warm Reduced.Good (f x)

class DrumOK [Clock] [Drum] : Prop where
  accel_eq : Ev (∀ f, accel f = fun x => Reduced.form.resid (state f x))
  lin_eq : Ev (∀ f, lin f = fun x => Reduced.form.lin (state f x))
  env_cd (f : Hy Fld) : Ev (ContDiff ℝ ∞ (env f))
  env_lim [Scale] {f : Hy Fld} {x : Hy (V 4)} :
    Alive (x 0) → ReadyAt f x → Lim ‖env f x‖
  env_typed [Scale] {f : Hy Fld} {x : Hy (V 4)} :
    Alive (x 0) → ReadyAt f x → Typed 0 0 (env f) x
  env_lip [Scale] {f g : Hy Fld} {x : Hy (V 4)} {a : Hy ℝ} :
    Alive (x 0) → ReadyAt f x → ReadyAt g x →
    (∀ y : Hy (V 4), InEar x y → ‖j1 f y - j1 g y‖ ≲[sub] hh ^ a) →
    Typed 0 a (env f - env g) x
  env_reg [Scale] {u : Hy (ℝ → Fld)} {x : Hy (V 4)} :
    Alive (x 0) → (∀ t : Hy ℝ, Lim t → ReadyAt (u t) x) →
    (∀ y : Hy (V 4), InEar x y → Regular (fun t => j1 (u t) y)) →
    Regular (fun t => env (u t) x)
  reference [Scale] {x : Hy (V 4)} :
    Alive (x 0) → Ev (rad (sp x) ≤ 0.13293) →
    Jet (health + 100) 0 0 U_d x ∧ Firm U_d x

export DrumOK (accel_eq lin_eq env_cd env_lim env_typed env_lip env_reg)

/-! ## Legal inputs -/

section
variable {f g : Hy Fld} {u : Hy (ℝ → Fld)} {x y : Hy (V 4)}
  {p a : Hy ℝ} {k : Hy ℕ}

lemma InEar.inCh [Clock] [ClockOK] [Scale] (h : InEar x y) (hx : Alive (x 0)) :
    InCh y :=
  ⟨(Zone.of_lim hx.ok h.time).alive hx,
   Inner.of_le (by unfold Rcpu; norm_num) h.radius⟩

lemma Firm.prior (hf : Firm f x) : SlicePrior f x := by
  refine ⟨hf.cd.mono fun c => c.of_le (by decide), ?_, hf.good⟩
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (le_max_left _ _))).trans hf.lim

lemma j2_interval (hf : Ev (ContDiffAt ℝ 2 f x)) (hd : Ev (ContDiffAt ℝ 2 (g - f) x)) :
    Ev (ContDiffAt ℝ 2 g x) ∧ Ev (j2 g - j2 f =ᶠ[𝓝 x] j2 (g - f)) := by
  have hg : Ev (ContDiffAt ℝ 2 g x) := by
    filter_upwards [hf, hd] with i c d
    simpa only [Pi.sub_apply, sub_add_cancel] using d.add c
  exact ⟨hg, (hg.and hf).mono fun h => (j2_sub_germ h.1 h.2).symm⟩

lemma Firm.perturb [Scale] [Fact Scale.Ok] (hf : Firm f x) (sa : Std YY a) (pa : Ev (0 < a))
    (hd : Jet 2 0 a (g - f) x) : Firm g x := by
  obtain ⟨hc, he⟩ := j2_interval hf.cd hd.cd
  refine ⟨hc, ?_, hf.good.perturb (Mic.of_pos sa pa hd.val).tiny⟩
  have ht := Mic.of_pos sa pa (((hd.j2_zero (k := 0)).congr he).val)
  exact ((Warm.of_lim hf.lim).perturb ht.tiny).lim

variable [Clock]

structure Snug [Scale] (f : Hy Fld) (x : Hy (V 4)) : Prop where
  alive : Alive (x 0)
  firm : Firm f x
  ready : ReadyAt f x

/-- Smooth fields we run through the drum. -/
structure Buttoned (p : Hy ℝ) (f : Hy Fld) : Prop where
  std : Std YY p
  nonneg : Ev (0 ≤ p)
  ch : Ch p 0 f
  firm [Scale] {x : Hy (V 4)} : InCh x → Firm f x

variable [Drum]

structure Crisp [Scale] (p : Hy ℝ) (f : Hy Fld) (x : Hy (V 4)) : Prop extends Snug f x where
  state_cd : Ev (ContDiffAt ℝ ∞ (state f) x)
  state_typed : Typed p 0 (state f) x

variable [DrumOK]

lemma state_cd {f : Hy Fld} {x : Hy (V 4)} (hf : Ev (ContDiffAt ℝ ∞ f x)) :
    Ev (ContDiffAt ℝ ∞ (state f) x) :=
  ((env_cd f).and hf).mono fun h => h.1.contDiffAt.prodMk (j2_cd h.2 (by decide))

section
variable [Scale]

lemma Snug.warm (h : Snug f x) : Warm State.Good (state f x) :=
  warm_state (env_lim h.alive h.ready) h.firm.lim h.firm.good

lemma Snug.jet (h : Snug f x)
    (hk : Std YY k) (hf : Jet (k + 2) 0 0 f x) :
    Jet k 0 0 (state f) x :=
  letI := h.alive.ok.fact
  ((env_typed h.alive h.ready).jet hk).prodMk hf.j2_zero

omit [Scale] in
lemma accel_germ (f : Hy Fld) (x : Hy (V 4)) :
    Ev (accel f =ᶠ[𝓝 x] (fun y => Reduced.form.resid (state f y))) :=
  accel_eq.mono fun h => Filter.Eventually.of_forall (congrFun (h _))

lemma Snug.accel_jet (h : Snug f x) (hf : Jet k p 0 (state f) x) (sk : Std YY k) :
    Jet k p 0 (accel f) x :=
  letI := h.alive.ok.fact
  (((h.warm.typed (.const _) state_resid_cd).jet sk).comp hf sk).congr (accel_germ f x)

lemma Crisp.accel_typed (h : Crisp p f x) :
    Typed p 0 (accel f) x :=
  fun _ sk => h.toSnug.accel_jet (h.state_typed.jet sk) sk

lemma Crisp.accel_cd (h : Crisp p f x) :
    Ev (ContDiffAt ℝ ∞ (accel f) x) := by
  filter_upwards [h.toSnug.warm.ev_state, state_resid_cd, h.state_cd, accel_germ f x] with i g c d e
  exact ((c _ g).comp _ d).congr_of_eventuallyEq e

omit [Scale] in
lemma lin_germ (f : Hy Fld) (x : Hy (V 4)) :
    Ev (lin f =ᶠ[𝓝 x] (fun y => Reduced.form.lin (state f y))) :=
  lin_eq.mono fun h => Filter.Eventually.of_forall (congrFun (h _))

lemma Snug.lin_jet (h : Snug f x) (hf : Jet k p 0 (state f) x) (sk : Std YY k) :
    Jet k p 0 (lin f) x :=
  letI := h.alive.ok.fact
  (((h.warm.typed (.const _) state_lin_cd).jet sk).comp hf sk).congr (lin_germ f x)

lemma Crisp.lin_typed (h : Crisp p f x) :
    Typed p 0 (lin f) x :=
  fun _ sk => h.toSnug.lin_jet (h.state_typed.jet sk) sk

lemma Crisp.lin_cd (h : Crisp p f x) :
    Ev (ContDiffAt ℝ ∞ (lin f) x) := by
  filter_upwards [h.toSnug.warm.ev_state, state_lin_cd, h.state_cd, lin_germ f x] with i g c d e
  exact ((c _ g).comp _ d).congr_of_eventuallyEq e

lemma Crisp.of_local (sp : Std YY p) (pp : Ev (0 ≤ p))
    (hf : Snug f x) (cd : Ev (ContDiffAt ℝ ∞ f x))
    (h : ∀ y : Hy (V 4), Mic p x y → Typed p 0 f y ∧ Firm f y) :
    Crisp p f x := by
  let := hf.alive.ok.fact
  have j : Typed p 0 (j2 f) x := typed_sharpen (sp.map (fun p => 0 - 2 * p)) (.const _) pp
    (fun y m => (h y m).1.j2 pp) fun y m => by
      simpa using (h y m).2.lim.mono level_le_sub
  exact ⟨hf, CPU.state_cd cd, ((env_typed hf.alive hf.ready).mono_p pp).prodMk j⟩

end

variable [ClockOK]

omit [Drum] [DrumOK] in
lemma Buttoned.snug [Scale] (hf : Buttoned p f) (hx : InCh x) : Snug f x :=
  ⟨hx.alive, hf.firm hx, fun _ e => (hf.firm (e.inCh hx.alive)).prior⟩

lemma Buttoned.crisp [Scale] (hf : Buttoned p f) (hx : InCh x) : Crisp p f x :=
  Crisp.of_local hf.std hf.nonneg (hf.snug hx) (hf.ch.1.mono fun c => c.contDiffAt)
    (fun _ m => ⟨hf.ch.typed (hx.mic m), hf.firm (hx.mic m)⟩)

lemma Buttoned.ch_state (hf : Buttoned p f) : Ch p 0 (state f) :=
  Ch.mk (((env_cd f).and hf.ch.1).mono fun h =>
    h.1.prodMk (contDiff_iff_contDiffAt.mpr fun _ => j2_cd h.2.contDiffAt (by decide)))
    (fun _ hx => (hf.crisp hx).state_typed)

lemma Buttoned.ch_env (hf : Buttoned p f) : Ch 0 0 (env f) :=
  Ch.mk (env_cd f) fun _ hx => env_typed hx.alive (hf.snug hx).ready

section
variable [Scale] {c : Hy ℝ} (hu : ChPath c u)
  (h : ∀ t : Hy ℝ, Lim t → Buttoned p (u t))
include hu h

protected lemma ChPath.env : ChPath c (fun t => env (u t)) := by
  intro x hx z
  have h0 := h 0 (Std.level_bound (.const _))
  have hp := hu.j1 (fun t ht => (h t ht).ch) h0.std (.const _) h0.nonneg
  exact env_reg hx.alive (fun t ht => ((h t ht).snug hx).ready)
    fun y m => hp y (m.inCh hx.alive) (z.trans (.of_lim hx.ok m.time))

protected lemma ChPath.state : ChPath c (fun t => state (u t)) :=
  have h0 := h 0 (Std.level_bound (.const _))
  (hu.env h).prodMk (hu.j2 (fun t ht => (h t ht).ch) h0.std (.const _) h0.nonneg)

protected lemma ChPath.accel : ChPath c (fun t => accel (u t)) := by
  intro x hx z
  let := hx.ok.fact
  apply ((hu.state h x hx z).comp (.const _) state_resid_cd
    (fun t ht => ((h t ht).snug hx).warm)).congr
  exact fun _ _ => accel_eq.mono fun e => (congrFun (e _) _).symm

protected lemma ChPath.lin : ChPath c (fun t => lin (u t)) := by
  intro x hx z
  let := hx.ok.fact
  apply ((hu.state h x hx z).comp (.const _) state_lin_cd
    (fun t ht => ((h t ht).snug hx).warm)).congr
  exact fun _ _ => lin_eq.mono fun e => (congrFun (e _) _).symm

end

end

/-! ## Backgrounds in the chamber, and the baseline on a larger disk -/

lemma std_health : Std YY health := by upar
lemma std_nCost : Std YY nCost := by upar
lemma nCost_pos : Ev (0 < nCost) := by upar
private lemma b0_pos : Ev (0 < b0) := by upar
private lemma b0_nn : Ev (0 ≤ b0) := b0_pos.mono fun h => h.le

variable {x y : Hy (V 4)} {n : Hy Fld} {p : Hy ℝ}

lemma Mic.rad_le_of_lt [Scale] {a b : ℝ} (h : Mic p x y) (lt : a < b)
    (hx : Ev (rad (sp x) ≤ a)) : Ev (rad (sp y) ≤ b) := by
  have d : rad (sp y) - rad (sp x) ≺[Budget.level YY] 1 := by
    have e : Ev (|rad (sp y) - rad (sp x)| ≤ ‖sp y - sp x‖ * Real.sqrt ((3 : ℕ) : ℝ)) :=
      .of_forall ((abs_rad_sub_rad_le ..).trans ((SmoothBranching.rad_le _).trans_eq (mul_comm ..)))
    ugrow [h.sp.tiny, e]
  have dd := Budget.infinitesimal_level_iff.mp d _ (.const _) (.of_forall (sub_pos.mpr lt))
  filter_upwards [dd, hx] with i hi hx
  linarith only [(abs_lt.mp hi).2, hx]

variable [Clock]

lemma ValidN.zero : ValidN 0 := by
  refine ⟨Ch.zero, Scaled.mk fun _ hx => ?_⟩
  let := hx.ok.fact
  exact Jet.zero

section
variable [Scale]

/-- Larger disk for the baseline. -/
structure Parade (x : Hy (V 4)) : Prop where
  alive : Alive (x 0)
  radius : ∀ y : Hy (V 4), Mic 0 x y → Ev (rad (sp y) ≤ 0.13293)

lemma Parade.of_le (ax : Alive (x 0)) (hx : Ev (rad (sp x) ≤ 0.1329)) :
    Parade x :=
  ⟨ax, fun _ m => m.rad_le_of_lt (by norm_num) hx⟩

lemma InCh.parade (hx : InCh x) : Parade x :=
  .of_le hx.alive (hx.inner.lt.mono fun h => h.le.trans (by unfold Rcpu; norm_num))

lemma Parade.mic [ClockOK] (hx : Parade x) (m : Mic p x y) : Parade y :=
  ⟨hx.alive.shift (m.time.lim.mono level_le_powb), fun _ g => hx.radius _ (m.zero.trans g)⟩

structure AtZ (n : Hy Fld) (x : Hy (V 4)) : Prop where
  valid : ValidN n
  parade : Parade x
  region : InCh x ∨ Ev (n = 0)

lemma ValidN.atZ (h : ValidN n) (hx : InCh x) : AtZ n x :=
  ⟨h, hx.parade, .inl hx⟩

lemma Parade.atZ (hx : Parade x) : AtZ 0 x :=
  ⟨.zero, hx, .inr (.of_forall rfl)⟩

namespace AtZ
variable (h : AtZ n x)
include h

lemma alive : Alive (x 0) := h.parade.alive

lemma mic [ClockOK] (m : Mic p x y) : AtZ n y :=
  ⟨h.valid, h.parade.mic m, h.region.imp_left (fun hx => hx.mic m)⟩

lemma ear [ClockOK] (e : InEar x y) : AtZ n y := h.valid.atZ (e.inCh h.alive)

lemma typed_n : Typed b0 nCost n x := by
  let := h.alive.ok.fact
  rcases h.region with g | e
  · exact h.valid.1.typed g
  · exact Typed.zero.congr (e.mono fun g => Filter.Eventually.of_forall (congrFun g))

lemma jet_n : Jet health 0 nCost n x := by
  let := h.alive.ok.fact
  rcases h.region with g | e
  · exact Scaled.now h.valid.2 x g
  · exact Jet.zero.congr (e.mono fun g => Filter.Eventually.of_forall (congrFun g))

end AtZ
end

variable [Drum]

lemma z_sub : Ev (∀ n, Z n - Z₀ = n) := by
  unfold Z; exact .of_forall (fun _ => add_sub_cancel_left ..)

lemma z_zero : Ev (Z 0 = Z₀) := by
  unfold Z; exact .of_forall (add_zero _)

lemma ValidN.z_cd [ClockOK] (h : ValidN n) : Ev (ContDiff ℝ ∞ (Z n)) :=
  ((low_cd b0 U_d).and h.1.1).mono fun e => e.1.add e.2

variable [DrumOK]

lemma Parade.jet_reference [Scale] (h : Parade x) :
    Jet (health + 100) 0 0 U_d x ∧ Firm U_d x :=
  DrumOK.reference h.alive (h.radius x (.refl _))

variable [ClockOK] [CbLow]

namespace Parade
variable [Scale] (h : Parade x)
include h

lemma typed : Typed b0 0 Z₀ x :=
  (low_at (.const _) b0_pos h.alive).typed
    (fun _ m => (h.mic m).jet_reference.1.cd.mono fun c => c.continuousAt)
    (fun _ m => (h.mic m).jet_reference.1.val)

lemma jet : Jet health 0 0 Z₀ x :=
  (low_at (.const _) b0_pos h.alive).jet std_health (.const _) b0_nn
    (fun _ m => (h.mic m).jet_reference.1.of_le (.of_forall (Nat.le_add_right ..)))

lemma error : Jet health b0 (health * b0) (Z₀ - U_d) x := by
  have g := (low_at (.const _) b0_pos h.alive).jet_error std_health (.const _) b0_nn
    (fun _ m => (h.mic m).jet_reference.1.of_le (.of_forall (Nat.le_add_right ..)))
  simpa only [zero_add, sub_zero] using! g

lemma error' {k : Hy ℕ} (lk : Ev (k ≤ health)) :
    Jet k 0 (((health : ℝ) - k) * b0) (Z₀ - U_d) x := by
  have g := (low_at (.const _) b0_pos h.alive).jet_error' std_health (.const _) b0_nn
    (fun _ m => (h.mic m).jet_reference.1.of_le (.of_forall (Nat.le_add_right ..))) lk
  simpa only [zero_add, sub_zero] using! g

lemma firm : Firm Z₀ x :=
  letI := h.alive.ok.fact
  h.jet_reference.2.perturb (by upar) (by upar) (h.error' (by upar))

lemma snug : Snug Z₀ x :=
  ⟨h.alive, h.firm, fun _ e => (e.inCh h.alive).parade.firm.prior⟩

lemma crisp : Crisp b0 Z₀ x :=
  .of_local (.const _) b0_nn h.snug ((low_cd _ _).mono fun c => c.contDiffAt)
    fun _ m => ⟨(h.mic m).typed, (h.mic m).firm⟩

end Parade

namespace AtZ
variable [Scale] (h : AtZ n x)
include h

lemma typed : Typed b0 0 (Z n) x :=
  letI := h.alive.ok.fact
  h.parade.typed.add (h.typed_n.mono_cost (nCost_pos.mono fun g => g.le))

lemma jet : Jet health 0 0 (Z n) x :=
  letI := h.alive.ok.fact
  h.parade.jet.add (h.jet_n.mono_cost (nCost_pos.mono fun g => g.le))

lemma firm : Firm (Z n) x :=
  letI := h.alive.ok.fact
  h.parade.firm.perturb std_nCost nCost_pos ((h.jet_n.of_le (by upar)).congr
    (z_sub.mono fun g => Filter.Eventually.of_forall (congrFun (g _))))

lemma snug : Snug (Z n) x :=
  ⟨h.alive, h.firm, fun _ e => (h.ear e).firm.prior⟩

lemma crisp : Crisp b0 (Z n) x :=
  .of_local (.const _) b0_nn h.snug (h.valid.z_cd.mono fun c => c.contDiffAt)
    fun _ m => ⟨(h.mic m).typed, (h.mic m).firm⟩

lemma state_jet : Jet (health - 2) 0 0 (state (Z n)) x :=
  h.snug.jet (by upar) (h.jet.of_le (by upar))

lemma lin_jet : Jet (health - 2) 0 0 (lin (Z n)) x :=
  h.snug.lin_jet h.state_jet (by upar)

lemma lc_germ : Ev (lc n =ᶠ[𝓝 x] lin (Z n)) :=
  full_eventually (.const 0) h.alive fun _ m => (h.mic m).crisp.lin_cd

lemma lc_eq : Ev (lc n x = Reduced.form.lin (state (Z n) x)) := by
  filter_upwards [h.lc_germ, lin_eq] with i e g
  exact e.eq_of_nhds.trans (congrFun (g _) _)

lemma lc_typed : Typed b0 0 (lc n) x :=
  h.crisp.lin_typed.congr h.lc_germ

lemma lc_jet : Jet (health - 2) 0 0 (lc n) x :=
  h.lin_jet.congr h.lc_germ

end AtZ

lemma ch_z₀ : Ch b0 0 Z₀ :=
  Ch.mk (low_cd _ _) fun _ hx => hx.parade.typed

lemma ValidN.ch_z (h : ValidN n) : Ch b0 0 (Z n) :=
  Ch.mk h.z_cd fun _ hx => (h.atZ hx).typed

lemma ValidN.buttoned (h : ValidN n) : Buttoned b0 (Z n) :=
  ⟨.const _, b0_nn, h.ch_z, fun hx => (h.atZ hx).firm⟩

lemma ValidN.ch_lc (h : ValidN n) : Ch b0 0 (lc n) :=
  Ch.mk (full_cd _) fun _ hx => (h.atZ hx).lc_typed

section
variable [Scale] {c : Hy ℝ} {u : Hy (ℝ → Fld)}

protected lemma ChPath.z (hu : ChPath c u) : ChPath c (fun t => Z (u t)) :=
  (ChPath.const (.const _) ch_z₀).add hu

protected lemma ChPath.lc (hu : ChPath c u) (h : ∀ t : Hy ℝ, Lim t → ValidN (u t)) :
    ChPath c (fun t => lc (u t)) :=
  ChPath.full_of (hu.z.lin fun t ht => (h t ht).buttoned)
    (fun t ht _ hx => ((h t ht).atZ hx).crisp.lin_cd)

end

/-! ## Comparing backgrounds -/

section
variable [Scale] {f g : Hy Fld} {a : Hy ℝ} {k : Hy ℕ}
omit [ClockOK] [CbLow]

lemma Snug.lin_diff (hf : Snug f x)
    (sk : Std YY k) (sa : Std YY a) (pa : Ev (0 < a))
    (h : Jet k p 0 (state f) x) (hd : Jet k p a (state g - state f) x) :
    Jet k p a (lin g - lin f) x :=
  letI := hf.alive.ok.fact
  (Taylor.diff h hf.warm sk sa pa hd (.const _) state_lin_cd).congr <|
    ((lin_germ g x).and (lin_germ f x)).mono fun e => e.1.sub e.2

lemma Snug.accel_diff (hf : Snug f x)
    (sk : Std YY k) (sa : Std YY a) (pa : Ev (0 < a))
    (h : Jet k p 0 (state f) x) (hd : Jet k p a (state g - state f) x) :
    Jet k p a (accel g - accel f) x :=
  letI := hf.alive.ok.fact
  (Taylor.diff h hf.warm sk sa pa hd (.const _) state_resid_cd).congr <|
    ((accel_germ g x).and (accel_germ f x)).mono fun e => e.1.sub e.2

end

namespace AtZ
variable [Scale] {m : Hy Fld} (hn : AtZ n x) (hm : AtZ m x)
include hn hm

lemma j2_sub : Jet (health - 2) 0 nCost (j2 (Z n) - j2 (Z m)) x := by
  let := hn.alive.ok.fact
  have g : Jet health 0 nCost (Z n - Z m) x := by
    unfold Z
    simpa only [add_sub_add_left_eq_sub] using! hn.jet_n.sub hm.jet_n
  refine ((g.of_le ?_).j2_zero).congr ?_
  · upar
  · exact (hn.firm.cd.and hm.firm.cd).mono fun h => (j2_sub_germ h.1 h.2).symm

lemma state_sub_jet : Jet (health - 2) 0 nCost (state (Z n) - state (Z m)) x :=
  letI := hn.alive.ok.fact
  ((env_lip hn.alive hn.snug.ready hm.snug.ready
    (fun _ e => ((hn.ear e).j2_sub (hm.ear e)).fst.val)).jet (by upar)).prodMk
      (hn.j2_sub hm)

lemma state_sub_typed : Typed b0 nCost (state (Z n) - state (Z m)) x :=
  letI := hn.alive.ok.fact
  typed_sharpen (.const 0) std_nCost b0_nn
    (fun _ e => (hn.mic e).crisp.state_typed.sub (hm.mic e).crisp.state_typed)
    (fun _ e => ((hn.mic e).state_sub_jet (hm.mic e)).val)

lemma lin_sub_jet : Jet (health - 2) 0 nCost (lin (Z n) - lin (Z m)) x :=
  hm.snug.lin_diff (by upar) std_nCost nCost_pos hm.state_jet (hn.state_sub_jet hm)

lemma lin_sub_typed : Typed b0 nCost (lin (Z n) - lin (Z m)) x :=
  fun _ sk => hm.snug.lin_diff sk std_nCost nCost_pos (hm.crisp.state_typed.jet sk)
    ((hn.state_sub_typed hm).jet sk)

lemma accel_sub_jet : Jet (health - 2) 0 nCost (accel (Z n) - accel (Z m)) x :=
  hm.snug.accel_diff (by upar) std_nCost nCost_pos hm.state_jet (hn.state_sub_jet hm)

lemma accel_sub_typed : Typed b0 nCost (accel (Z n) - accel (Z m)) x :=
  fun _ sk => hm.snug.accel_diff sk std_nCost nCost_pos (hm.crisp.state_typed.jet sk)
    ((hn.state_sub_typed hm).jet sk)

lemma lc_sub_jet : Jet (health - 2) 0 nCost (lc n - lc m) x :=
  (hn.lin_sub_jet hm).congr ((hn.lc_germ.and hm.lc_germ).mono fun e => e.1.sub e.2)

lemma lc_sub_typed : Typed b0 nCost (lc n - lc m) x :=
  (hn.lin_sub_typed hm).congr ((hn.lc_germ.and hm.lc_germ).mono fun e => e.1.sub e.2)

end AtZ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
