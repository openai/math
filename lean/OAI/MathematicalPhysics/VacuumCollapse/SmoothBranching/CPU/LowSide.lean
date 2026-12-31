module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftToast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBothAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.SoftPays
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI

/-!
# The low side

Cl4, the low-side fields and the estimates
needed from them for the final splice. We prove `Soft` and `Toast`
from the low servo and station results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.LowSide

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.UPar

open Ultra Param
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-! ## Filter estimates

We work from a single delivery of the servo at first, with its
chamber jet estimate. There are two fields here:

* The **whole** field (reference plus servo), of limited regularity.
  It suffices for comparisons on a station window.
* The **soft** field, cut off at `5*b`, above the replay range.
  Its difference from the whole field is small in value (cost `4*b*S`).
-/

lemma b0_pos : Ev (0 < b0) := by upar
lemma b0_nn : Ev (0 ≤ b0) := by upar
lemma b_pos : Ev (0 < b) := by upar
lemma top_pos : Ev (0 < 5*b) := by upar
lemma top_nn : Ev (0 ≤ 5*b) := by upar
lemma b0_le : Ev (b0 ≤ b) := by upar

section
variable [Clock]

structure Band (f : Hy Fld) : Prop where
  gain : DiskJet health b0 (health*b0) f
  filtered [Scale] {x k : Hy (V 4)} {a r : Hy ℝ} :
    InCh x → Freq k r → Std YY a → FoundR 0 f x k a → Ev (b0 ≤ r)

variable {f g : Hy Fld}

lemma Band.add (hf : Band f) (hg : Band g) : Band (f + g) :=
  ⟨hf.gain.add hg.gain, fun hx hk sa d =>
    d.of_add.elim (hf.filtered hx hk sa) (hg.filtered hx hk sa)⟩

lemma Band.sub (hf : Band f) (hg : Band g) : Band (f - g) :=
  ⟨hf.gain.sub hg.gain, fun hx hk sa d =>
    d.of_sub.elim (hf.filtered hx hk sa) (hg.filtered hx hk sa)⟩

lemma Band.congr (hf : Band f) (h : Ev (f = g)) : Band g :=
  ⟨hf.gain.congr_ev h, fun hx hk sa d => hf.filtered hx hk sa (d.congr_ev (h.mono Eq.symm))⟩

lemma low_band [ClockOK] [CbLow] (hf : DiskJet health 0 0 f)
    {q : Hy ℝ} (sq : Std YY q) (le : Ev (b0 ≤ q)) :
    Band (low q f - f) := by
  have pq : Ev (0 < q) := by upar [le]
  refine ⟨(hf.low_error sq pq std_health (.const _) (pq.mono le_of_lt)).mono_top ?_, ?_⟩
  · simp only [sub_zero, zero_add, sub_self, le_refl, and_true]
    exact le.mono (fun h => mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  · intro _ x k a r hx hk sa h
    by_contra e
    exact not_found_low_residual sq pq hx (hf.mic_mod hx (.const _)) hk
      (by upar [le, ev_not.mpr e]) sa h

end

section
variable [Clock] [Servo]

structure Delivery (R : Hy Fld) : Prop where
  disk : DiskJet health 0 nCost (sw R)

namespace Delivery

variable {R : Hy Fld} (h : Delivery R)
include h

lemma raw : DiskJet health 0 0 (sw R) :=
  h.disk.mono_cost (by upar)

variable [ClockOK] [CbLow]

lemma valid : ValidN (softN R) :=
  ⟨h.disk.low_ch (.const _) b0_pos,
   h.disk.low (.const _) b0_pos std_health (.const _) b0_nn⟩

end Delivery
end

section
variable [Clock] [Drum] [DrumOK]

lemma ref_disk : DiskJet health 0 0 U_d :=
  DiskJet.mk fun _ hx => hx.parade.jet_reference.1.of_le (by upar)

lemma ref_firm : DiskFirm U_d := ⟨fun hx => hx.parade.jet_reference.2⟩

variable [Servo]

def whole : Hy (Fld → Fld) :=
  fun R => U_d + sw R

namespace Delivery

variable {R : Hy Fld} (h : Delivery R)
include h

lemma whole_disk : DiskJet health 0 0 (whole R) :=
  ref_disk.add h.raw

lemma whole_firm : DiskFirm (whole R) :=
  ref_firm.perturb ((h.disk.of_le (by upar)).congr_ev (.of_forall (add_sub_cancel_left ..).symm))
    std_nCost nCost_pos

variable [ClockOK] [CbLow]

lemma bound : Ch (5*b) 0 (Bsoft R) :=
  h.whole_disk.low_ch (.const _) top_pos

lemma healthy : DiskJet health 0 0 (Bsoft R) :=
  h.whole_disk.low (.const _) top_pos std_health (.const _) top_nn

lemma band : Band (Bsoft R - Z (softN R)) := by
  unfold Bsoft Z softN Z₀
  have hz := (low_band ref_disk (.const b0) (.of_forall le_rfl)).add
    (low_band h.raw (.const b0) (.of_forall le_rfl))
  refine ((low_band h.whole_disk (.const (5*b)) (by upar)).sub hz).congr ?_
  exact .of_forall (by intro; unfold whole; abel)

lemma v_band : Band (Vsoft R) :=
  ((low_band h.healthy (.const b) b0_le).add h.band).congr
    (.of_forall (sub_add_sub_cancel ..))

lemma v_healthy : DiskJet health 0 0 (Vsoft R) :=
  h.v_band.gain.mono_top (by upar)

lemma v_bound : Ch b 0 (Vsoft R) :=
  (h.bound.low (.const _) b_pos).sub (h.valid.ch_z.mono_p b0_le)

lemma error : DiskJet 2 0 (4*b*S) (Bsoft R - whole R) :=
  (h.whole_disk.low_error' (.const _) top_pos std_health (.const _) top_nn
    (by upar)).mono_cost (by upar)

lemma firm : DiskFirm (Bsoft R) :=
  h.whole_firm.perturb h.error (by upar) (by upar)

lemma accel_error : DiskJet 0 0 (4*b*S) (accel (Bsoft R) - accel (whole R)) :=
  h.whole_firm.accel_diff (h.whole_disk.of_le (by upar)) h.error (.const _) (by upar) (by upar)

end Delivery

/-! ## Paths -/

variable [ClockOK] [CbLow] [Scale]

omit [Drum] [DrumOK] [Servo] in
lemma low_path {q c : Hy ℝ} (sq : Std YY q) (pq : Ev (0 < q)) {f : Hy (ℝ → Fld)}
    (h : ChPath c f) (bound : ∀ t : Hy ℝ, Lim t → DiskJet health 0 0 (f t)) :
    ChPath c (fun t => low q (f t)) :=
  h.low_of sq pq (.const _)
    (fun t ht _ hx _ => ((bound t ht).jet hx).cd.mono (fun c => c.continuousAt))
    (fun t ht _ hx _ => (bound t ht).val hx)

omit [Servo] [ClockOK] [CbLow] in
lemma reference_path (c : Hy ℝ) : ChPath c (fun _ => U_d) := by
  intro x hx _
  let := hx.ok.fact
  apply Regular.const
  exact hx.ok.moderate_iff.mpr ⟨_, .const _, ref_disk.val hx⟩

lemma path {c : Hy ℝ} {f : Hy (ℝ → Fld)}
    (h : ChPath c (fun t => sw (f t)))
    (d : ∀ t : Hy ℝ, Lim t → Delivery (f t)) :
    ChPath c (fun t => softN (f t)) ∧
    ChPath c (fun t => Bsoft (f t)) ∧
    ChPath c (fun t => Vsoft (f t)) := by
  have n : ChPath c (fun t => softN (f t)) :=
    low_path (.const _) b0_pos h (fun t ht => (d t ht).raw)
  have s : ChPath c (fun t => Bsoft (f t)) :=
    low_path (.const _) top_pos ((reference_path c).add h) (fun t ht => (d t ht).whole_disk)
  exact ⟨n, s, (low_path (.const _) b_pos s (fun t ht => (d t ht).healthy)).sub n.z⟩

end

/-! ## Expansion in the replay band

On that band (`b ≤ r ≤ 3*b`) the linear wave residual can be used
in place of the acceleration. Expand around the background state,
taking the derivative in the entire state. The zeroth and first
orders, less the desired local linear expression, are a bias of
type `b0`. That does not detect here. The quadratic error pays
about `b0*S` even after paying `r*S`.
-/

namespace Backlight

open EAlg

/-- Second-order residual. -/
def quad (z y : State) : Ten ℝ :=
  Reduced.form.resid y - Reduced.form.resid z - fderiv ℝ Reduced.form.resid z (y - z)

def shade (z : State) (e : Ambient) : Ten ℝ :=
  Reduced.form.resid z + fderiv ℝ Reduced.form.resid z ((e, 0) - z)

lemma expansion {z : State} (h : State.Good z) (e : Ambient) (j : WJ.Jet2 (Ten ℝ)) :
    Reduced.form.resid (e, j) - (Reduced.form.lin z).resid j =
      shade z e + quad z (e, j) := by
  have eq : ((e, j) : State) - z = ((e, 0) - z) + (0, j) := by
    rw [sub_add_eq_add_sub, Prod.mk_add_mk, add_zero, zero_add]
  rw [Reduced.lin_resid h, shade, quad, eq, map_add]
  abel

variable [Clock] [Drum]

def bias : Hy (Fld → Fld → Fld) :=
  fun n f x => shade (state (Z n) x) (env f x)

def error : Hy (Fld → Fld → Fld) :=
  fun n f x => quad (state (Z n) x) (state f x)

variable [ClockOK] [DrumOK] [CbLow] [Scale] {n f : Hy Fld} {x : Hy (V 4)}

lemma residual (h : AtZ n x) :
    Ev (accel f x - lWave n f x = bias n f x + error n f x) := by
  filter_upwards [h.snug.warm.ev_state, accel_eq, h.lc_eq] with _ good acc lc
  rw [acc, lWave, lc]
  exact expansion good _ _

lemma bias_typed (h : AtZ n x) (hf : ReadyAt f x) :
    Typed b0 0 (bias n f) x := by
  let := h.alive.ok.fact
  have w := h.snug.warm.typed (.const _) state_resid_cd
  have s := h.crisp.state_typed
  have e := (env_typed h.alive hf).mono_p (by upar : Ev (0 ≤ b0))
  have t := (w.fderiv.comp s).clm_apply ((e.prodMk Typed.zero).sub s)
  exact (w.comp s).add (t.congr_cost (.of_forall (by intro; simp)))

lemma error_jet {k : Hy ℕ} {a p : Hy ℝ} (h : AtZ n x)
    (sk : Std YY k) (sa : Std YY a) (pa : Ev (0 < a)) (pp : Ev (b0 ≤ p))
    (d : Jet k p a (state f - state (Z n)) x) :
    Jet k p (a + a) (error n f) x := by
  let := h.alive.ok.fact
  exact Taylor.second ((h.crisp.state_typed.mono_p pp).jet sk) h.snug.warm sk sa pa d
    (.const _) state_resid_cd (by simp only [sub_self]; exact Jet.zero) (.of_forall le_rfl)

end Backlight

lemma headroom (r : Hy ℝ) (hr : Ev (r ≤ 3*b)) :
    Ev (r*S + 1.9*A ≤ ((health*b0 - 2*b0) + (health*b0 - 2*b0)) +
      (↑(health - 2) : ℝ) * (r-b0)) := by
  have k : Ev ((↑(health - 2) : ℝ) = (S : ℝ)-1002) := by upar
  have g : Ev (r*S + 1.9*A ≤ ((health*b0 - 2*b0) + (health*b0 - 2*b0)) +
      ((S:ℝ)-1002) * (r-b0)) := by upar [hr]
  filter_upwards [k, g] with _ k g
  rwa [k]

namespace Delivery

open Backlight

variable [Clock] [ClockOK] [Drum] [DrumOK] [CbLow] [Servo]
  {R : Hy Fld} (h : Delivery R)
include h

lemma replay_error :
    DiskJet (health - 2) b0 ((health*b0 - 2*b0) + (health*b0 - 2*b0))
      (Backlight.error (softN R) (Bsoft R)) := by
  have sk : Std YY (fun [UIdx] => health - 2) := by upar
  have d := h.valid.buttoned.disk_firm.state_diff h.firm
    (h.band.gain.of_le (by upar)) sk b0_nn
  exact DiskJet.mk fun _ hx => error_jet (h.valid.atZ hx) sk (by upar) (by upar)
    (.of_forall le_rfl) (d.jet hx)

lemma replay [FocusTheory] [Scale] {x k : Hy (V 4)} {r : Hy ℝ}
    (hx : InCh x) (hk : Freq k r) (hr : Ev (b ≤ r ∧ r ≤ 3*b)) :
    Pays (accel (Bsoft R) - lWave (softN R) (Bsoft R)) x k (r*S + 1.9*A) := by
  have low : MicTyped 0 b0 (bias (softN R) (Bsoft R)) x :=
    ⟨0, .const _, fun _ m =>
      bias_typed (h.valid.atZ (hx.mic m)) (h.firm.snug (hx.mic m)).ready⟩
  have e := (h.replay_error.pays hx hk (by upar) (.const _) b0_nn
    (by upar)).mono (headroom r hr.right)
  exact ((Pays.of_high hx.ok (.const _) b0_nn low hk (by upar [hr])).add e).congr
    (fun _ m => (residual (h.valid.atZ (hx.mic m))).mono Eq.symm)

end Delivery

/-! ## Station comparisons

Here `via_jet` will be used on the difference between actual
and predicted quantities. The prediction is at an anchor,
by first variation of the station solution. `BookLaw`
then estimates its residual; much higher accuracy there,
but a value estimate is enough.
-/

lemma stdLo : Std YY healthLo := by upar
lemma stdBook : Std YY (4*b*S) := by upar
lemma booking (r : Hy ℝ) (hr : Ev (r ≤ 3*b)) :
    Ev (r*S + 50*A ≤ 4*b*S) := by upar [hr]

lemma via_jet {a r c : Hy ℝ} (h : Ev (c ≤ a - 0.01*A))
    (hr : Ev (r ≤ 3*b)) :
    Ev (r*S + c ≤ a + (↑(healthLo - 2) : ℝ)*r) := by
  have e : Ev ((↑(healthLo - 2) : ℝ) = S - 1002 - 1000*(A:ℝ)) := by upar
  have g : Ev (r*S + c ≤ a + (S - 1002 - 1000*(A:ℝ))*r) := by upar [h, hr]
  filter_upwards [e, g] with _ e g
  rwa [e]

open Stab Low
lemma delivery [Cal.Device] [Servo] [ServoOk] {R : Hy Fld} (h : Force A R) :
    Delivery R := ⟨ServoOk.disk h⟩

lemma heard [Clock] [ClockOK] [Scale] {f : Hy Fld} {c a : Hy ℝ} {x : Hy (V 4)}
    (hx : InCh x) (near : NearTime c (x 0))
    (h : WindowJet c healthLo 0 a f) :
    Voice (healthLo - 2) a f x :=
  ⟨by upar, (h x hx near).of_le (by upar),
   fun y e => (h y (e.inCh hx.alive) (near.trans (.of_lim hx.ok e.time))).of_le (by upar)⟩

variable [Cal.Device] [Cal.DeviceOK] [Bench] [Stock] [Scope] [Annual]
  [Drum] [Servo] [Cal.Program] [DrumForecast]

section
variable [Scale] {c : Hy ℝ} {R m : Hy Fld}

def ideal : Hy (ℝ → Fld → Fld) :=
  fun c m => accelT (ticket (focus c)) + daccelT (ticket (focus c)) m

lemma match_whole (hc : Alive c) (agree : WindowJet c healthLo 0 (100*A) (sw R - m)) :
    WindowJet c healthLo 0 (100*A) (whole R - (uT (ticket (focus c)) + m)) := by
  have v : WindowJet c healthLo 0 (100*A) (U_d - uT (ticket (focus c))) := by
    intro x hx near
    let := hx.ok.fact
    have p := (Forecast.current hc).shift (near.moderate hx.ok)
    exact (p.reference_diff (hx.parade.radius x (.refl _)) (by upar)).of_le (by upar)
  exact (v.add agree).congr_ev (.of_forall (by intro; unfold whole; abel))

lemma predict [DrumClean] [DrumOK] (hc : Alive c)
    (voice : WindowJet c health 0 nCost m)
    (agree : WindowJet c healthLo 0 (100*A) (sw R - m)) :
    WindowJet c (healthLo - 2) 0 (2*nCost) (accel (whole R) - ideal c m) := by
  intro x hx near
  let := hx.ok.fact
  have p : Prediction (healthLo - 2) nCost (2*nCost) (ticket (focus c)) m (whole R) x := by
    refine ⟨(Forecast.current hc).shift (near.moderate hx.ok),
      (hx.parade.radius x (.refl _)).mono (fun h => h.trans (by norm_num)),
      ?_, heard hx near (voice.of_le (by upar)), heard hx near ?_⟩
    · constructor <;> upar
    · simp only [sub_sub]
      exact (match_whole hc agree).mono_cost (by upar)
  simpa only [sub_sub] using! p.accel

end

variable [DrumOK] [CbLow] [FocusTheory] [ServoOk]

public theorem provideToast : Toast where
  read _ hr hag := by
    have d := (delivery hr).raw.low_error' (.const _) b0_pos std_health (.const _)
      b0_nn (m := kReader) (by upar)
    exact ((d.window _).mono_cost (by upar)).trans
      ((hag.of_le (by upar)).mono_cost (by upar))
  pays hc hr hag _ _ _ hx near hk band := by
    have j := (match_whole hc hag).of_le (m := healthLo - 2) (by upar)
    have p := j.pays hx near hk (stdLo.map (· - 2)) (.const _) (.of_forall le_rfl) (by upar)
    simp only [sub_zero] at p
    exact (((delivery hr).error.pays_val hx stdBook).mono (booking _ band)).trans
      (p.mono (via_jet (by upar) band))

variable [DrumClean] [Playback] [Tables] [Low.Program] [AnchorOk] [BookLaw]

lemma accel_pays {R : Hy Fld} (hr : Force A R)
    [Scale] {x k : Hy (V 4)} {r : Hy ℝ}
    (hx : InCh x) (hk : Freq k r) (band : Ev (r ≤ 3*b)) :
    Pays (accel (Bsoft R) - R) x k (r*S + 1.9*A) := by
  have h := delivery hr
  have le : Ev (r*S + 1.9*A ≤ 4*b*S) := by upar [band]
  refine ((h.accel_error.pays_val hx stdBook).mono le).trans ?_
  let c : Hy ℝ := x 0
  obtain ⟨bk, _, a⟩ := AnchorOk.anchor hx.alive hr
  let m : Hy Fld := (play (focus c) R bk).1
  have pred := predict (m := m) hx.alive a.smooth a.agree
  have pay := pred.pays hx (.refl _) hk (stdLo.map (· - 2)) (.const _) (.of_forall le_rfl)
    (by upar)
  simp only [sub_zero] at pay
  refine (pay.mono (via_jet (by upar) band)).trans
    ((Pays.of_value hx.ok stdBook ?_ ?_).mono le)
  · intro y w
    let := hx.ok.fact
    have hy := hx.mic w
    have s := h.whole_firm.snug hy
    have e := s.accel_jet (s.jet (.const 0)
      ((h.whole_disk.jet hy).of_le (by upar))) (.const 0)
    filter_upwards [e.cd, (pred.mic hx (.refl _) y w).cd, hr.1.cd] with _ q p r
    simpa using (q.continuousAt.sub p.continuousAt).sub r.continuous.continuousAt
  · exact fun y w => BookLaw.accel hx.alive hr a.ok a.smooth a.read y (hx.mic w)
      (.of_mic hx.ok w.time)

public theorem provideSoft : Soft where
  law h :=
    let d := delivery h
    { valid := d.valid
      bound := d.bound
      healthy := d.healthy
      close := d.band.gain
      v_bound := d.v_bound
      v_healthy := d.v_healthy
      v_close := d.v_band.gain
      v_filtered := d.v_band.filtered
      accel_pays := accel_pays h
      wave_pays hx hk hr := by
        refine Pays.trans ?_ (accel_pays h hx hk hr.right)
        simpa only [neg_sub] using (d.replay hx hk hr).neg }
  path hc h p := path (ServoOk.path hc h p) (fun t ht => delivery (h t ht))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.LowSide.provideToast SmoothBranching.CPU.LowSide.provideSoft

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.LowSide
