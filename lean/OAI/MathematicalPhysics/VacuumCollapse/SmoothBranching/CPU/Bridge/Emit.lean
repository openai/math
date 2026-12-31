module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PayloadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PulseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.PacketJets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbFocusMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUWordJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Actual emissions

The packet sources in the replay equation. We isolate one stack and
lane at a time using the microphone time pins; the scalar profile,
independent of the unknown field, carries the tape. See Cl2–4.

* `Sent` provider, including pinning the fee of a launch to an actual
  spatial location using decay of a good scalar payload.
* `PayloadOk` via program row and tape estimates.
* Billing to finite sets of pages: `hosts`, `blast`, `billing`.
* `flash`, `blast_heat`: the emission is charged back to an operator in
  stack coordinates, including in comparisons across plates.

We use pulse pins here to isolate a writing lane, also obtaining
literal agreement in a neighborhood (e.g. for continuity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false
public section
noncomputable section
open scoped Ultra.Grow Ultra.UPar

section

open Ultra Param Weyl SmoothBranching.Frame Ultra.Frame Cal Low
open Filter
open scoped Topology Matrix.Norms.Elementwise

/-! ### Spatial frequencies -/

section
open SmoothBranching.Extensions

variable [Scale] {x k : Hy (V 4)} {f : Hy Fld} {q a : Hy ℝ}

/-- Estimates across space slices (all orders in space). -/
structure Stripe (f : Hy Fld) (x : Hy (V 4)) (q a : Hy ℝ) : Prop where
  cont : Ev (ContinuousAt f x)
  space : Typed q a (fun w => f (tx (x 0) w)) (sp x)

lemma Stripe.val (h : Stripe f x q a) : ‖f x‖ ≲[sub] hh ^ a := by simpa using h.space.val

lemma Stripe.freq [FocusTheory] (ok : Scale.Ok) (sq : Std YY q) (nn : Ev (0 ≤ q))
    (sa : Std YY a) (onMic : ∀ y : Hy (V 4), Mic 0 x y → Stripe f y q a)
    {r d : Hy ℝ} (fr : Freq (sp k) r) (sd : Std YY d)
    (hit : FoundR 0 f x k d) :
    Ev (r ≤ q) := by
  obtain ⟨t,mt,there⟩ := hit.slice ok fun y m => (onMic y m).cont
  have typed : MicTyped 0 q (fun w => f (tx t w)) (sp x) := by
    refine ⟨a,sa,fun w mw => ?_⟩
    simpa using (onMic (tx t w) (by simpa using mt.tx mw)).space
  have size := there.freq ok (.const _) (.of_forall le_rfl) (by ustd [sd]) sq typed
  exact (fr.bound_iff ok sq nn).mp (size.trans (.of_ev_eq (nn.mono fun e => by rw [max_eq_right e])))

lemma Stripe.hush [Fact Scale.Ok] (h : Ev (f =ᶠ[𝓝 x] 0)) : Stripe f x q a := by
  refine ⟨h.mono (fun g => continuousAt_const.congr_of_eventuallyEq g), ?_⟩
  refine Typed.zero.congr ?_
  filter_upwards [h] with _ g
  have map : Tendsto (tx (x 0)) (𝓝 (sp x)) (𝓝 x) := by
    have c : Continuous (tx (x 0) : V 3 → V 4) := continuous_const.tx continuous_id
    simpa using (c.continuousAt (x := sp x)).tendsto
  exact map.eventually g

end

/-! ### Moving the origin of a source -/

section
variable [Playback] [UIdx]

lemma Dz_scale (s : Plate) (Δ : ℝ) : Dz.scale (shift s Δ) = lam s Δ • Dz := by
  simp [Dz, WOp.letter, WOp.scale_single, shift, lam]

variable [RedRead]

lemma signal_origin {n : Type} [Fintype n] (s : Plate) (T T' : ℝ)
    (P : ℝ → Word n) (f : Profile n) (mom : ∀ N, Mom N f) (x : V 4) :
    signal s T (fun t => (P t).scale (shift s (T - T'))) f x =
      let t := x 0
      let y := sp (RedRead.unchart s x)
      ((RedRead.cut s y * vol s (T - t)) *
        (RedRead.mixed s t * lam s (T' - t))) •
        ((Dz * P t).act (Weyl.dilate (shift s (T - T')) f) ((rates s).dil (T' - t) * y)) := by
  have dil (t : ℝ) (y : V 3) : dilation (shift s (T - T')) ((rates s).dil (T' - t) * y)
      = (rates s).dil (T - t) * y := by
    change (rates s).dil (T - T') * _ = _
    rw [← mul_assoc, ← Rates.dil_add, sub_add_sub_cancel]
  have amp : lam s (T - x 0) = lam s (T' - x 0) * lam s (T - T') := by
    rw [← sub_add_sub_cancel T T' (x 0), lam, add_mul, Real.exp_add, mul_comm]; rfl
  simp only [signal, packet, WOp.act_dilate _ _ (mom _), Weyl.dilate_apply, dil]
  rw [WOp.scale_mul, Dz_scale, WOp.smul_mul, amp]
  rw [WOp.act_smul, WOp.act_smul]
  simp [smul_smul, mul_assoc]

end

/-! ### Small shifts -/

section

variable [Device] [Scale] {i p : Hy ℤ}

/-- Shift between page and stack origin. -/
lemma small_shift [DatesOk] (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i))) :
    Ev (|cal.time p - origin i| ≤ 3 * stackSpan) := by
  change Ev (|cal.time p - edge (dest i)| ≤ _)
  filter_upwards [(DatesOk.span (DatesOk.dates hi).dest_alive).pages_lag hp] with _ h
  linarith only [h, abs_nonneg (cal.time p - edge (dest i))]

variable [Playback] [FlightOk]

lemma little {s : Hy Plate} {Δ : Hy ℝ} (hs : AlivePlate s)
    (h : Ev (|Δ| ≤ 3 * stackSpan))
    {m n : Type} [Fintype m] [Fintype n]
    {E : Type} [TopologicalSpace E] {x : Hy E} {W : Hy (E → WOp m n)}
    (hw : Ev (∀ᶠ y in 𝓝 x, (W y).depth ≤ giant 1277)) :
    ScalePrice (-(q0/100)) (shift s Δ) W x := by
  intro z _ nz
  apply (FlightOk.at_plate hs).small h
  filter_upwards [nz,hw] with _ nz d
  obtain ⟨y,hz,dy⟩ := (nz.and_eventually d).exists
  exact (WOp.le_depth hz).trans dy

end

/-! ### The sum of two budgets -/

variable [Device] [Playback] [RedRead] [Pulse]

@[expose] def rawShot : Hy (ℤ → Lane → Fld → ℝ → Shot) :=
  fun i l n t => Pulse.nom i l t + Pulse.var i l n t

@[expose] def pageShot : Hy (ℤ → Lane → ℤ → Fld → ℝ → Shot) :=
  fun i l p n t => (rawShot i l n t).scale (shift (cal.labelStack i) (cal.time p - origin i))

section

variable [Meter] [PulseOk] [Scale] {i : Hy ℤ} {l : Hy Lane} {n : Hy Fld}

lemma raw (job : Job i l) (read : Reads i l 0 n) : Fires i l (-2) (rawShot i l n) := by
  let := job.1.ok.fact
  have f := PulseOk.nom job
  have g := PulseOk.var job n read
  refine ⟨?_, ?_, ?_⟩
  · intro t
    filter_upwards [f.depth t, g.depth t] with _ a b
    exact WOp.depth_add_le a b
  · have bd : Ev (-2 ≤ nomPrice l ∧ -2 ≤ varPrice l) := by
      filter_upwards [show Ev (0 ≤ q0 ∧ q0 ≤ 1) from by upar] with _ h
      unfold nomPrice varPrice
      split <;> constructor <;> linarith only [h]
    intro t
    exact ((f.jet t).mono_cost (by upar [bd])).add ((g.jet t).mono_cost (by upar [bd]))
  · intro t h
    by_cases e : Ev (Pulse.nom i l t ≠ 0)
    · exact f.pin e
    apply g.pin
    filter_upwards [ev_not.mpr e,h] with _ e h
    simpa [rawShot,not_not.mp e] using h

variable {p : Hy ℤ}

lemma page_fires [FlightOk] [DatesOk] (job : Job i l) (read : Reads i l 0 n)
    (hp : Ev (p ∈ pages (dest i))) :
    Fires i l (-3) (pageShot i l p n) := by
  have hi : AliveStack i := job.1
  let := hi.ok.fact
  have f := raw job read
  have d : Ev (∀ t, (rawShot i l n t).depth ≤ pulseDepth) := ev_forall.mpr f.depth
  refine ⟨fun t => by simpa [pageShot] using f.depth t, ?_, ?_⟩
  · intro t
    have sh : Shallow (rawShot i l n) t := ⟨pulseDepth, by upar, d.mono fun g => .of_forall g⟩
    have lo : Ev (pulseDepth ≤ giant 1277) := by upar
    have cheap := little hi.plate (small_shift hi hp) (x := t) (W := rawShot i l n)
      ((d.and lo).mono fun g => .of_forall fun y => (g.1 y).trans g.2)
    unfold pageShot
    refine ((f.jet t).word_scale (v := fun _ => shift (cal.labelStack i) (cal.time p - origin i))
      sh (by upar) ?_ cheap).mono_cost (by upar)
    simp only [sub_self]
    exact Jet.zero
  · intro t h
    apply f.pin
    filter_upwards [h] with _ h
    contrapose! h
    simp [pageShot,h]

end

/-! ### The equation source -/

section

variable {m : Type} [Fintype m]
variable [Scale]
  {s : Hy Plate} {T t : Hy ℝ} {P : Hy (ℝ → Word m)}

omit [Device] [Pulse] [Fintype m] [Scale] in
lemma shallow_bell (s : Hy Plate) (T : Hy ℝ) (sh : Shallow P t) :
    Shallow (fun u => ringUp s T u (P u)) t := by
  simp only [ringUp_apply]
  exact ((Shallow.const (.const Dz.depth) t).mul sh).smul _

omit [Pulse] in
lemma Band.bell [RatesOk] [RedOK] {a q : Hy ℝ} (bq : Band s T t q)
    (sh : Shallow P t) (h : Jet 0 0 a P t) :
    Jet 0 0 (a - 1) (fun u => ringUp s T u (P u)) t := by
  let := bq.ok.fact
  have j : Jet 0 0 0 (fun _ => Dz) t :=
    Jet.const (by simpa using (show ‖Dz‖ ≲[sub] 1 from .const _))
  simp only [ringUp_apply]
  have prod := j.word_mul h (.const _) (.const (.const _) _) sh
  have mix := ((RedOK.geom bq.alive).mixed_jet t).of_le (j := 0) (by upar)
  exact ((mix.mul (bq.lam_typed.jet (.const _)) (.const _)).smul prod (.const _)).mono_cost
    (by upar [bq.le])

end

variable [Low.Program]

lemma source_def [UIdx] (i : ℤ) (l : Lane) (p : ℤ) (n : Fld) :
    source i l p n =
      signal (cal.labelStack i) (cal.time p) (pageShot i l p n) (scalar i l p) := by
  rw [source]; rfl

section

variable [Meter] [PulseOk] [Scale]
  {i p : Hy ℤ} {l : Hy Lane} {n : Hy Fld} {x : Hy (V 4)} {q : Hy ℝ}

lemma source_support (job : Job i l) (read : Reads i l 0 n)
    (nz : Ev (source i l p n x ≠ 0)) :
    Mic ρ (Pulse.mark i l 0) (x 0) := by
  apply (raw job read).pin
  filter_upwards [nz] with _ h
  contrapose! h
  rw [source_def,signal_eq,pageShot,h]
  simp

lemma mute (job : Job i l) (read : Reads i l 0 n)
    (remote : ¬ Mic 0 (Pulse.mark i l 0) (x 0)) :
    Ev (source i l p n =ᶠ[𝓝 x] 0) := by
  let := job.1.ok.fact
  apply Mic.eventuallyEq (p := 0)
  intro y m
  by_contra h
  exact remote (((source_support job read (ev_not.mpr h)).mono (by upar)).trans m.symm.time)

omit [Low.Program] in
lemma mark_start [DeviceOK] (job : Job i l) {t : Hy ℝ} (m : Mic 0 (Pulse.mark i l 0) t) :
    Lim (t - start i) := by
  have h := PulseOk.cycle job t m
  have lim := std_cal_P.level_bound
  have b : Ev (0 ≤ t - start i ∧ t - start i ≤ cal.P) := by
    filter_upwards [h] with _ ht
    obtain ⟨lo,hi⟩ := cal.cycle_eq_iff.mp ht
    rw [Calendar.time_add_one] at hi
    exact ⟨sub_nonneg.mpr lo, sub_le_iff_le_add'.mpr hi.le⟩
  exact (Budget.Bound.of_le (b.mono And.left) (b.mono And.right)).trans lim

end

omit [Playback] [RedRead] [Pulse] [Low.Program] in
lemma space_lim [Scale] {x : Hy (V 4)} (hx : InCh x) : Lim ‖sp x‖ :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hx.inner.lt.mono
    fun h => (norm_le_rad _).trans h.le)).trans (.const _)

section

variable [DeviceOK] [RatesOk] [FlightOk] [DatesOk] [RedOK] [PayloadOk] [Pitch]
  [Meter] [PulseOk] [Scale] {i p : Hy ℤ} {l : Hy Lane} {n : Hy Fld} {x : Hy (V 4)} {q : Hy ℝ}

lemma source_stripe (job : Job i l) (read : Reads i l 0 n) (hp : Ev (p ∈ pages (dest i)))
    (hx : InCh x) (pq : PageExp i p q) :
    Stripe (source i l p n) x q (q*S-100) ∧
    (¬ ‖source i l p n x‖ ≺[powb] 1 → Mic ρ (Pulse.mark i l) x) := by
  let := hx.ok.fact
  by_cases m : Mic 0 (Pulse.mark i l 0) (x 0)
  swap
  · have e := mute (p := p) job read m
    refine ⟨.hush e, fun h => False.elim (h ?_)⟩
    have z : Ev (‖source i l p n x‖ = 0) := e.mono fun g => norm_eq_zero.mpr g.eq_of_nhds
    ugrow [z]
  have hi : AliveStack i := job.1
  have w : Ev (1 - 1.03*δ ≤ q ∧ q ≤ 1 - 0.97*δ) := Pitch.window hi hp pq
  have unit : Ev (0 ≤ q ∧ q ≤ 1) := by upar [w]
  have bq : Band (cal.labelStack i) (cal.time p) (x 0) q :=
    ⟨hi.plate, unit, Pitch.page hi pq (mark_start job m)⟩
  have film := (PayloadOk.good job hp).fine
  have fire := page_fires job read hp
  have sh : Shallow (pageShot i l p n) (x 0) := by
    refine ⟨pulseDepth, by upar, ?_⟩
    have d : Ev (∀ t, (pageShot i l p n t).depth ≤ pulseDepth) := ev_forall.mpr fire.depth
    exact d.mono fun g => .of_forall g
  have sh' := shallow_bell (cal.labelStack i) (cal.time p) sh
  have bell := bq.bell sh (Jet.order_zero_iff.mpr (Jet.order_zero_iff.mp
    ((fire.jet (x 0)).of_le (j := 0) (by upar))))
  have slim := space_lim hx
  let W : Hy (ℝ → Shot) := fun t => ringUp (cal.labelStack i) (cal.time p) t (pageShot i l p n t)
  constructor
  · simp only [source_def, signal_packet]
    exact ⟨bq.packet_cont slim (bell.cd.mono fun c => c.continuousAt) sh'.choose_spec.2,
      (bq.packet_sp (P := W) slim sh'.std bell.val film).mono_cost (by upar)⟩
  intro h
  have nz : Ev (source i l p n x ≠ 0) := by
    by_contra g
    apply h
    have z : Ev (‖source i l p n x‖ = 0) := (ev_not.mpr g).mono fun e => norm_eq_zero.mpr (not_not.mp e)
    ugrow [z]
  simp only [source_def, signal_packet] at h
  have lo : Ev (0.99 * (0.5*α) ≤ q * (0.5*α)) := (ev_and.mpr
    ⟨show Ev (0.99 ≤ q) by upar [w], show Ev (0 ≤ 0.5*α) by upar⟩).mono
      fun e => mul_le_mul_of_nonneg_right e.1 e.2
  exact (Mic.of_eq (PulseOk.center job)).trans (bq.packet_pin (P := W) pq.1 slim sh'.std bell.val
    film (.const _) (by upar) h (by upar [lo]) (source_support job read nz))

lemma solo [FocusTheory] (job : Job i l) (read : Reads i l 0 n)
    (hp : Ev (p ∈ pages (dest i))) (hx : InCh x) (pq : PageExp i p q) :
    Solo (source i l p n) x q := by
  have sx := (source_stripe job read hp hx pq).1
  have w : Ev (1 - 1.03*δ ≤ q ∧ q ≤ 1 - 0.97*δ) := Pitch.window job.1 hp pq
  refine ⟨sx.cont, sx.val, ?_⟩
  intro k a r sa hit fr
  exact Stripe.freq hx.ok pq.1 (by upar [w]) (by ustd [pq.1, show Std YY S by upar])
    (fun y m => (source_stripe job read hp (hx.mic m) pq).1) fr sa hit

end

/-! ### Summing -/

@[expose] def rack : Hy (ℤ → Lane → Fld → Fld) :=
  fun i l n x => ∑ p ∈ pages (dest i), source i l p n x

@[expose] def now : Hy (ℝ → ℤ) := fun t => cal.stackOfCycle (cal.cycle t)

lemma launch_def [UIdx] (n : Fld) (x : V 4) :
    launch n x = ∑ l ∈ active, rack (now (x 0)) l n x := by
  rw [launch]; rfl

section

variable [Scale] {i : Hy ℤ} {l : Hy Lane} {n : Hy Fld} {x : Hy (V 4)}

omit [Playback] [Pulse] [Low.Program] [RedRead] in
lemma disk_reads (d : DiskJet kReader 0 0 n) : Reads i l 0 n :=
  fun _ _ x h _ => d hh x h

variable [Meter] [PulseOk]

lemma rack_mute (job : Job i l) (d : DiskJet kReader 0 0 n)
    (remote : ¬ Mic 0 (Pulse.mark i l 0) (x 0)) :
    Ev (rack i l n x = 0) := by
  have e : Ev (∀ p, source i l p n x = 0) := ev_forall.mpr
    fun _ => (mute job (disk_reads d) remote).mono fun g => g.eq_of_nhds
  exact e.mono fun e => Finset.sum_eq_zero fun p _ => e p

omit [Low.Program] in
lemma now_mark (job : Job i l) {t : Hy ℝ} (m : Mic 0 (Pulse.mark i l 0) t) :
    Ev (now t = i) :=
  (PulseOk.cycle job t m).mono fun e => by rw [now,e,Calendar.stackOfCycle_write]

lemma single (job : Job i l) (d : DiskJet kReader 0 0 n) (m : Mic 0 (Pulse.mark i l 0) (x 0)) :
    Ev (launch n x = rack i l n x) := by
  have e : Ev (∀ s ∈ active, s ≠ l → rack i s n x = 0) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_imp.mpr fun ne => ?_
    have sj : Job i s := ⟨job.1,hs⟩
    exact rack_mute sj d fun mg => ev_not.mp ne (PulseOk.separate sj job (mg.trans m.symm))
  filter_upwards [now_mark job m, e, job.2] with _ idx e act
  rw [launch_def, idx]
  exact Finset.sum_eq_single_of_mem l act e

lemma no_lanes [DeviceOK] (hx : InCh x) (d : DiskJet kReader 0 0 n)
    (h : ¬∃ (i : Hy ℤ) (s : Hy Lane), Job i s ∧ Mic 0 (Pulse.mark i s 0) (x 0)) :
    Ev (launch n =ᶠ[𝓝 x] 0) := by
  let := hx.ok.fact
  apply Mic.eventuallyEq (p := 0)
  intro y m
  simp only [launch_def]
  have e : Ev (∀ s ∈ active, rack (now (y 0)) s n y = 0) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs =>
      have job : Job (now (y 0)) s := ⟨(hx.mic m).alive.year,hs⟩
      rack_mute job d fun r => h ⟨_,_,job,r.trans m.time.symm⟩
  exact e.mono Finset.sum_eq_zero

variable [DeviceOK] [RatesOk] [FlightOk] [DatesOk] [RedOK] [PayloadOk] [Pitch] [FocusTheory]

lemma send (d : DiskJet kReader 0 0 n) (hx : InCh x) : Sending n x := by
  suffices h : Ev (ContinuousAt (launch n) x) ∧
      ‖launch n x‖ ≲[sub] hh ^ (0.999 * (S : ℝ)) ∧
      (¬ ‖launch n x‖ ≺[powb] 1 →
        ∃ (i : Hy ℤ) (s : Hy Lane), Job i s ∧ Mic ρ (Pulse.mark i s) x) from
    ⟨h.1,h.2.1,h.2.2,fun job m => single job d m.time,
     fun job hp => solo job (disk_reads d) hp hx⟩
  by_cases h : ∃ (i : Hy ℤ) (s : Hy Lane), Job i s ∧ Mic 0 (Pulse.mark i s 0) (x 0)
  swap
  · have e := no_lanes hx d h
    have z : Ev (‖launch n x‖ = 0) := e.mono fun g => norm_eq_zero.mpr g.eq_of_nhds
    exact ⟨e.mono (fun g => continuousAt_const.congr_of_eventuallyEq g),
      by ugrow [z], fun g => False.elim (g (by ugrow [z]))⟩
  obtain ⟨i,s,job,m⟩ := h
  let := hx.ok.fact
  have e : Ev (launch n =ᶠ[𝓝 x] rack i s n) :=
    Mic.eventuallyEq (p := 0) fun y g => single job d (m.trans g.time)
  have src (p : Hy ℤ) (hp : Ev (p ∈ pages (dest i))) :
      Ev (ContinuousAt (source i s p n) x) ∧
      ‖source i s p n x‖ ≲[sub] hh ^ (0.999 * (S : ℝ)) ∧
      (¬ ‖source i s p n x‖ ≺[powb] 1 → Mic ρ (Pulse.mark i s) x) := by
    obtain ⟨q,pq⟩ := Pitch.exp job.1 hp
    obtain ⟨stripe, pin⟩ := source_stripe job (disk_reads d) hp hx pq
    refine ⟨stripe.cont, stripe.val.trans (scaleOk.rpow_le ?_),pin⟩
    have w : Ev (1 - 1.03*δ ≤ q ∧ q ≤ 1 - 0.97*δ) := Pitch.window job.1 hp pq
    upar [(show Ev (0.9999 ≤ q) by upar [w]).mono
      (fun g => mul_le_mul_of_nonneg_right g (Nat.cast_nonneg S))]
  have charge {a : Hy ℝ} (h : ∀ p : Hy ℤ, Ev (p ∈ pages (dest i)) →
      ‖source i s p n x‖ ≲[sub] a) : ‖launch n x‖ ≲[sub] a :=
    (Budget.Bound.of_ev_eq (e.mono fun g => congrArg norm g.eq_of_nhds)).trans
      (Budget.Bound.norm_sum_of_card (DatesOk.span (DatesOk.dates job.1).dest_alive).card h)
  refine ⟨?_,charge (fun p hp => (src p hp).2.1), ?_⟩
  · have g : Ev (∀ p ∈ pages (dest i), ContinuousAt (source i s p n) x) :=
      ev_forall.mpr fun p => ev_imp.mpr fun hp => (src p hp).1
    filter_upwards [e,g] with _ e g
    refine ContinuousAt.congr_of_eventuallyEq ?_ e
    exact tendsto_finsetSum _ g
  · intro nz
    refine ⟨i,s,job,?_⟩
    by_contra h
    exact nz (scaleOk.negl_iff.mpr fun a sa => charge fun p hp =>
      scaleOk.negl_iff.mp (by_contra fun g => h ((src p hp).2.2 g)) a sa)

end

lemma sent [DeviceOK] [RatesOk] [FlightOk] [DatesOk] [RedOK] [PayloadOk] [Pitch]
    [Meter] [PulseOk] [FocusTheory] :
    Sent where
  sends := send
  formula job hp := by
    filter_upwards [(PayloadOk.good job hp).mom] with _ m n x
    rw [source]
    exact signal_origin _ _ _ _ _ m x

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Bridge.sent

end
section

open Ultra Param Weyl SmoothBranching.Frame Ultra.Frame Cal Low
open scoped Matrix.Norms.Elementwise

/-! ### Building payloads and moving them to neighboring plates

During replay we need price budgets after combining the packets.
We bundle depth and magnitude into one tag. We can work at a level
for depths, rather than fixing precise depths, because we are
between widely separated giants. Even finite sums preserve these
depths (by taking the maximum).
-/

section

variable {M N I : Type}
variable [Fintype M] [Fintype N] [Scale]

abbrev Length := {k : ℕ // k ≤ YY}

/-- Depth size for writes/transport. -/
@[expose] def brief : Length := ⟨1271, by decide⟩
/-- We also manipulate the true ray messages (very deep words). -/
@[expose] def uncut : Length := ⟨YY, le_rfl⟩

structure Tag (d : Length) (a : Hy ℝ) (X : Hy (WOp M N)) : Prop where
  short : Std d.1 X.depth
  cost : ‖X‖ ≲[sub] hh ^ a

namespace Tag

variable {a b : Hy ℝ} {X Y : Hy (WOp M N)} {d : Length}

lemma shallow (h : Tag d a X) : Std YY X.depth := h.short.mono d.2

lemma congr (h : Tag d a X) (e : Ev (Y = X)) : Tag d a Y :=
  ⟨h.short.congr (e.mono fun g => by rw [g]),
   .trans (.of_ev_eq (e.mono (congrArg norm))) h.cost⟩

lemma sub (h : Tag d a X) (g : Tag d a Y) : Tag d a (X - Y) :=
  ⟨std_word_sub h.short g.short, by vgrow [h.cost,g.cost]⟩

lemma add (h : Tag d a X) (g : Tag d a Y) : Tag d a (X + Y) :=
  ⟨(h.short.map₂ g.short max).of_le (.of_forall (WOp.depth_add_le
    (le_max_left ..) (le_max_right ..))), by vgrow [h.cost,g.cost]⟩

lemma zero : Tag d a (0 : Hy (WOp M N)) :=
  ⟨.const _, by vgrow []⟩

lemma fixed (x : WOp M N) : Tag d 0 x :=
  ⟨.const _, by simpa using (show ‖x‖ ≲[CPU.sub] 1 from .const _)⟩

lemma sum {s : Hy (Finset I)} (hs : ↑s.card ≲[CPU.sub] 1) {f : Hy (I → WOp M N)}
    (h : ∀ i : Hy I, Ev (i ∈ s) → Tag d a (f i)) :
    Tag d a (∑ i ∈ s, f i) := by
  by_cases empty : Ev (s = ∅)
  · exact zero.congr (empty.mono fun e => by rw [e,Finset.sum_empty])
  have sn : Ev s.Nonempty := (ev_not.mpr empty).mono Finset.nonempty_iff_ne_empty.mpr
  have ni : Nonempty I := by
    by_contra dd
    exact ((sn.mono fun ⟨i,_⟩ => dd ⟨i⟩).exists).choose_spec
  obtain ⟨i,g⟩ := ev_exists.mp (show Ev (∃ i ∈ s, ∀ j ∈ s, (f j).depth ≤ (f i).depth)
    from sn.mono fun e => s.exists_max_image _ e)
  exact ⟨(h i (g.mono And.left)).short.of_le (g.mono fun e => WOp.depth_sum_le e.2),
    .norm_sum_of_card hs (fun i hi => (h i hi).cost)⟩

variable [Fact Scale.Ok]

lemma mono (h : Tag d a X) (e : Ev (b ≤ a)) : Tag d b X :=
  ⟨h.short, h.cost.trans (scaleOk.rpow_le e)⟩

lemma mul [Fintype I] {Z : Hy (WOp N I)} (h : Tag d a X) (g : Tag d b Z) :
    Tag d (a+b) (X * Z) :=
  ⟨std_word_mul h.short g.short, cost_word_mul scaleOk h.cost g.cost h.shallow g.shallow⟩

lemma smul {r : Hy ℝ} (h : Tag d a X) (hr : r ≲[CPU.sub] hh ^ b) : Tag d (a+b) (r • X) :=
  ⟨h.short.of_le (.of_forall (WOp.depth_smul ..)), by vgrow [hr,h.cost,scaleOk.pos]⟩

lemma scale {v : Hy (V 3)} (h : Tag d a X) (hv : SpotPrice b v X) :
    Tag d (a+b) (X.scale v) :=
  ⟨by simpa using h.short, cost_word_scale scaleOk h.cost h.shallow hv⟩

lemma moveIn {W : Hy (WOp M TT)} {r : Hy Rates} {t : Hy ℝ}
    (h : Tag d a W) (hv : SpotPrice b (t • r.speed) W) :
    Tag d (a+b) (r.moveIn t W) :=
  ⟨by simpa using h.short, cost_word_moveIn scaleOk h.cost h.shallow hv⟩

lemma move {W : Hy EndW} {r : Hy Rates} {t : Hy ℝ}
    (h : Tag d a W) (hv : SpotPrice b (t • r.speed) W) :
    Tag d (a+b) (r.move t W) :=
  ⟨by simpa using h.short, cost_word_move scaleOk h.cost h.shallow hv⟩

end Tag

lemma Tag.little_price [Device] [Playback] [FlightOk] [DatesOk]
    {a : Hy ℝ} {X : Hy (WOp M N)} (h : Tag brief a X)
    {s : Hy Plate} (hs : AlivePlate s) {i p : Hy ℤ}
    (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i))) :
    SpotPrice (-(q0/100)) ((cal.time p - origin i) • (rates s).speed) X := by
  have d : Ev (X.depth ≤ giant 1277) := (h.short.lt_giant (by decide)).mono le_of_lt
  exact little hs (small_shift hi hp) (d.mono fun g => .of_forall fun _ => g)

end

section
variable [Device] [Playback]

lemma tag_assign [FlightOk] [Scale] {s : Hy Plate} (hs : AlivePlate s) {k : Hy ℤ}
    (hk : AliveStack k) (p : Hy ℤ) : Tag brief 0 (assign s k p) :=
  ⟨(show Std 1271 shiftOrder by upar).of_le (.of_forall (depth_assign ..)),
    by simpa using (FlightOk.at_plate hs).share hk p⟩

variable [Low.Program]

/-- Program row for one page, in page origin. -/
@[expose] def wire : Hy (Plate → ℤ → Lane → ℤ → WOp Unit TT) :=
  fun s i l p =>
    (rates s).moveIn (cal.time p - origin i) (row i l) * assign s (dest i) p

lemma scalar_eq [UIdx] (i : ℤ) (l : Lane) (p : ℤ) : scalar i l p =
    (wire (cal.labelStack i) i l p).act (film (cal.labelStack i)) := rfl

omit [Playback] in
lemma tag_row [ProgramOk] [Scale] {i : Hy ℤ} {l : Hy Lane} (job : Job i l) :
    Tag brief (-10) (row i l) :=
  ⟨(show Std 1271 rowDepth by upar).of_le (ProgramOk.depth job), ProgramOk.cost job⟩

variable [FlightOk] [DatesOk] [ProgramOk]

lemma tag_wire [Scale] {s : Hy Plate} (hs : AlivePlate s) {i p : Hy ℤ} {l : Hy Lane}
    (job : Job i l) (hp : Ev (p ∈ pages (dest i))) :
    Tag brief (-11) (wire s i l p) :=
  letI := hs.ok.fact
  have tr := tag_row job
  ((tr.moveIn (tr.little_price hs job.1 hp)).mul
    (tag_assign hs (DatesOk.dates job.1).dest_alive _)).mono (by upar)

lemma payloadOk [FilmOk] : PayloadOk where
  good job hp :=
    have hs := AliveStack.plate job.1
    have tw := tag_wire hs job hp
    ((FilmOk.good hs).act hs.ok tw.shallow tw.cost).mono hs.ok (by upar)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Bridge.payloadOk

end

/-! ### Comparing a moved emission with the launch -/

variable [Device] [Playback]

@[expose] def carry : Hy (Plate → ℤ → ℤ → (Shell →ₗ[ℝ] Shell)) :=
  fun s i p => {
    toFun := fun W =>
      (rates s).moveIn (cal.time p - origin i) W * assign s (dest i) p
    map_add' := by intros; rw [map_add,WOp.add_mul]
    map_smul' := by intros; rw [map_smul,WOp.smul_mul]; rfl
  }

lemma carry_apply [UIdx] (s : Plate) (i p : ℤ) (W : Shell) :
    carry s i p W = (rates s).moveIn (cal.time p - origin i) W * assign s (dest i) p := rfl

lemma Tag.carry [DatesOk] [FlightOk] [Scale] {s : Hy Plate} (hs : AlivePlate s)
    {i p : Hy ℤ} (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i))) {a : Hy ℝ} {W : Hy Shell}
    (h : Tag brief a W) :
    Tag brief (a - 1) (carry s i p W) := by
  let := hs.ok.fact
  exact ((h.moveIn (h.little_price hs hi hp)).mul
    (tag_assign hs (DatesOk.dates hi).dest_alive _)).mono (by upar)

variable [RedRead]

@[expose] def flash : Hy (Plate → ℤ → ℤ → V 4 → (Shell →ₗ[ℝ] EAlg.Ten ℝ)) :=
  fun s i p x => strike s (cal.time p) (film s) x ∘ₗ carry s i p

lemma flash_apply [UIdx] (s : Plate) (i p : ℤ) (x : V 4) (W : Shell) :
    flash s i p x W = strike s (cal.time p) (film s) x (carry s i p W) := rfl

section

variable [RatesOk] [RedOK] [FilmOk] [Scale] {s : Hy Plate} {x : Hy (V 4)}
  {W : Hy Shell} {T a q : Hy ℝ}

lemma Band.shines (bq : Band s T (x 0) q) (hx : InCh x) (h : Tag brief a W) :
    ‖lamp s T (film s) x W‖ ≲[sub] hh ^ (q*S + a - 20) :=
  (bq.lamp_val (space_lim hx) h.shallow h.cost (FilmOk.good bq.alive).fine).trans
    (hx.ok.rpow_le (by upar))

lemma Band.flares (bq : Band s T (x 0) q) (hx : InCh x) (h : Tag brief a W) :
    ‖strike s T (film s) x W‖ ≲[sub] hh ^ (q*S + a - 30) := by
  let := hx.ok.fact
  have mix := ((RedOK.geom bq.alive).mixed (x 0)).1.mono level_le_sub
  have g : Tag brief (0+a + -q) (ringUp s T (x 0) W) := ((Tag.fixed Dz).mul h).smul
    (by vgrow [mix,bq.amp.1])
  exact (bq.shines hx g).trans (scaleOk.rpow_le (by upar [bq.le]))

lemma Band.flashes [DatesOk] [FlightOk] {i p : Hy ℤ} (bq : Band s (cal.time p) (x 0) q)
    (hx : InCh x) (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i))) (h : Tag brief a W) :
    ‖flash s i p x W‖ ≲[sub] hh ^ (q*S + a - 40) :=
  (bq.flares hx (h.carry bq.alive hi hp)).trans (hx.ok.rpow_le (by upar))

end

lemma Paired.flash_pair [DatesOk] [FlightOk] [RatesOk] [RedOK] [FilmOk] [Scale]
    {s z : Hy Plate} (h : Paired s z) {i p : Hy ℤ} {q a : Hy ℝ}
    (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    {x : Hy (V 4)} (hx : InCh x) (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q)
    {W : Hy Shell} (sa : Std YY a) (hw : Tag brief a W) :
    Together (flash s i p x W) (flash z i p x W) := by
  have d := (DatesOk.dates hi).dest_alive
  have ca : WordClose (assign s (dest i) p) (assign z (dest i) p) :=
    ⟨(tag_assign h.left d p).shallow, (tag_assign h.right d p).shallow,
      moderate hx.ok (tag_assign h.left d p).cost (.const _), h.flight.share d p⟩
  have cw := WordClose.refl hw.shallow (moderate hx.ok hw.cost sa)
  have cc : WordClose (carry s i p W) (carry z i p W) :=
    (cw.moveIn hx.ok ((DatesOk.span d).pages_near hp)
      (RatesOk.bound h.left) (RatesOk.close h.left h.right h.adj)).mul ca
  have prod := (WordClose.refl (.const Dz.depth) (.const ‖Dz‖)).mul cc
  have cs := (h.mixed (x 0)).mul (h.wave bq sq)
  simp only [flash_apply, strike_apply, ringUp_apply]
  refine h.lamp_pair bq sq (space_lim hx) (cs.smul ⟨prod.bound,prod.near⟩)
    (prod.depth.of_le (.of_forall (WOp.depth_smul ..)))
    (prod.depth'.of_le (.of_forall (WOp.depth_smul ..))) (FilmOk.good h.left).fine
    (.const _) (FilmOk.agree h.left h.right h.adj)

variable [Low.Program] [Pulse]

@[expose] def push : Hy (ℤ → Lane → Fld → ℝ → Shell) :=
  fun i l n t => rawShot i l n t * row i l

section

variable [Scale] {i p : Hy ℤ} {l : Hy Lane} {n m : Hy Fld} {x : Hy (V 4)}

lemma source_flash [FilmOk] (hi : AliveStack i) :
    Ev (source i l p n x = flash (cal.labelStack i) i p x (push i l n (x 0))) := by
  filter_upwards [(FilmOk.good hi.plate).mom] with _ mom
  rw [source_def, signal_eq, flash_apply,carry_apply,push,
    Rates.moveIn_mul', WOp.mul_assoc, strike_prod _ _ _ _ mom]
  rfl

omit [Playback] [RedRead] [Low.Program] [Pulse] in
lemma reads_normed {a : Hy ℝ} (ok : Scale.Ok) (r : Reads i l a n) :
    Reads i l 0 ((hh ^ (-a)) • n) := by
  let := ok.fact
  intro t ht y hy e
  exact ((r t ht y hy e).const_smul_cost (.refl (hh ^ (-a)))).mono_cost (by upar)

variable [Meter] [PulseOk] [ProgramOk]

lemma tag_push (job : Job i l) (r : Reads i l 0 n) (t : Hy ℝ) :
    Tag brief (-20) (push i l n t) := by
  let := job.1.ok.fact
  have f := raw job r
  have tag : Tag brief (-2 - ρ) (rawShot i l n t) :=
    ⟨(show Std 1271 pulseDepth by upar).of_le (f.depth t), (f.jet t).val⟩
  exact (tag.mul (tag_row job)).mono (by upar)

lemma tag_variation (job : Job i l) {a : Hy ℝ} (r : Reads i l a (n-m)) (t : Hy ℝ) :
    Tag brief (a-20) (push i l n t - push i l m t) := by
  let := job.1.ok.fact
  have f := PulseOk.var job _ (reads_normed scaleOk r)
  have v : Ev (-2 ≤ varPrice l - ρ) := by
    filter_upwards [show Ev (-2 ≤ -ρ ∧ -2 ≤ -1 - q0/10 - ρ) by upar] with _ h
    unfold varPrice
    split
    · exact h.2
    · simpa using h.1
  have tag : Tag brief (-2) (Pulse.var i l ((hh ^ (-a)) • (n-m)) t) :=
    ⟨(show Std 1271 pulseDepth by upar).of_le (f.depth t), (f.jet t).val.trans (scaleOk.rpow_le v)⟩
  refine (((tag.smul (.refl (hh ^ a))).mul (tag_row job)).mono (by upar)).congr ?_
  filter_upwards [scaleOk.pos] with _ h
  rw [push,push,rawShot,rawShot,map_smul,Pi.smul_apply,smul_smul,←Real.rpow_add h]
  simp only [add_neg_cancel, Real.rpow_zero, one_smul, map_sub, Pi.sub_apply, ←WOp.sub_mul,
    add_sub_add_left_eq_sub]

lemma tether [DatesOk] [FlightOk] [RatesOk] [RedOK] [FilmOk]
    {s : Hy Plate} {q : Hy ℝ}
    (job : Job i l) (hp : Ev (p ∈ pages (dest i)))
    (pair : Paired s (cal.labelStack i)) (hx : InCh x)
    (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q)
    (r : Reads i l 0 n) (both : Reads i l (2*A) (n-m)) :
    ‖flash s i p x (push i l m (x 0)) - source i l p n x‖ ≲[sub] hh ^ (q*S + 1.95*A) := by
  have pair' := pair.flash_pair job.1 hp hx bq sq (.const _) (tag_push job r (x 0))
  have c : Std YY (q*S + 1.95*A) := by ustd [sq, show Std YY S by upar, show Std YY A by upar]
  have v := (bq.flashes hx job.1 hp (tag_variation job both (x 0))).trans
    (hx.ok.rpow_le (show Ev (q*S + 1.95*A ≤ _) by upar))
  simp only [map_sub] at v
  have e : Ev (flash s i p x (push i l m (x 0)) - source i l p n x =
      (flash s i p x (push i l n (x 0)) - flash (cal.labelStack i) i p x (push i l n (x 0))) -
      (flash s i p x (push i l n (x 0)) - flash s i p x (push i l m (x 0)))) :=
    (source_flash job.1).mono fun he => by rw [he,sub_sub_sub_cancel_left]
  refine (Budget.Bound.of_ev_eq (e.mono (congrArg norm))).trans ?_
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))).trans
    ((hx.ok.negl_iff.mp pair'.gap _ c).add v)

end

end

open Ultra Param Cal Low
open scoped Topology Matrix.Norms.Elementwise

/-! ### Billing the emissions to pages -/

variable [Device]

@[expose] def hosts : Hy (ℤ → Finset ℤ) :=
  fun p => (trio p).filter fun k => p ∈ pages k

lemma hosts_mem [UIdx] {k p : ℤ} : k ∈ hosts p ↔ p ∈ pages k :=
  Finset.mem_filter.trans (and_iff_right_of_imp trio_of_mem)

lemma hosts_card [Scale] (p : Hy ℤ) : ↑(hosts p).card ≲[sub] 1 := by
  have size : Ev (↑(hosts p).card ≤ (3 : ℝ)) := .of_forall (by
    intro; norm_cast
    simpa [card_trio] using (show (hosts p).card ≤ (trio p).card from Finset.card_filter_le ..))
  exact (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _)) size).trans (.const _)

lemma host_start [DatesOk] [Scale] {p i : Hy ℤ}
    (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i))) :
    NearTime (start i) (cal.time p) :=
  (DatesOk.dates hi).origin_near.trans ((DatesOk.span (DatesOk.dates hi).dest_alive).pages_near hp)

lemma host_alive [DatesOk] [Scale] {p k : Hy ℤ} (hp : AliveCycle p) (hk : Ev (k ∈ hosts p)) :
    AliveStack (src k) :=
  (DatesOk.dates (DatesOk.trio hp k (hk.mono (fun h => (Finset.mem_filter.mp h).1))).1).src_alive

variable [Playback] [RedRead] [Low.Program] [Pulse]

@[expose] def blast : Hy (ℤ → ℤ → Fld → Fld) :=
  fun i p n x => ∑ l ∈ active, source i l p n x

section

variable [Meter] [PulseOk] [Scale]
  {i p : Hy ℤ} {n : Hy Fld} {x : Hy (V 4)}

lemma blast_pin [DeviceOK] (hi : AliveStack i) (d : DiskJet kReader 0 0 n)
    (nz : Ev (blast i p n x ≠ 0)) :
    Ev (now (x 0) = i) ∧ Lim (x 0 - start i) ∧ Ev (start i ≤ x 0) := by
  let := hi.ok.fact
  have e : Ev (∃ l ∈ active, source i l p n x ≠ 0) :=
    nz.mono fun h => Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l,g⟩ := ev_exists.mp e
  have job : Job i l := ⟨hi,g.mono And.left⟩
  have m := (source_support job (disk_reads d) (g.mono And.right)).mono (q := 0) (by upar)
  exact ⟨now_mark job m, mark_start job m,
    (PulseOk.cycle job _ m).mono fun e => (cal.cycle_eq_iff.mp e).1⟩

lemma billing [DeviceOK] [DatesOk] (d : DiskJet kReader 0 0 n) (hx : InCh x)
    {F : Hy (Finset ℤ)} (ok : ∀ p : Hy ℤ, Ev (p ∈ F) → AliveCycle p)
    (inc : ∀ p : Hy ℤ, NearTime (x 0) (cal.time p) → Ev (p ∈ F)) :
    Ev (launch n x = ∑ p ∈ F, ∑ k ∈ hosts p, blast (src k) p n x) := by
  let i : Hy ℤ := now (x 0)
  have hi : AliveStack i := hx.alive.year
  have all : Ev (∀ p ∈ pages (dest i), p ∉ F → blast i p n x = 0) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_imp.mpr fun pF => by
      by_contra g
      exact ev_not.mp pF (inc p ((NearTime.of_lim hi.ok
        (blast_pin hi d (ev_not.mpr g)).2.1).symm.trans (host_start hi hp)))
  have one : Ev (∀ p ∈ F, ∀ k ∈ hosts p, k ≠ dest i → blast (src k) p n x = 0) :=
    ev_forall.mpr fun p => ev_imp.mpr fun pF =>
    ev_forall.mpr fun k => ev_imp.mpr fun kp => ev_imp.mpr fun off => by
      by_contra g
      have e : Ev (i = src k) := (blast_pin (host_alive (ok p pF) kp) d (ev_not.mpr g)).1
      exact ev_not.mp off (e.mono fun g => by rw [g,dest_src])
  filter_upwards [all,one] with _ all one
  calc
    launch n x = ∑ p ∈ pages (dest i), blast i p n x := by rw [launch]; exact Finset.sum_comm
    _ = ∑ p ∈ F, if p ∈ pages (dest i) then blast i p n x else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subset (fun p h => (Finset.mem_filter.mp h).2)
        (fun p hp g => all p hp (fun e => g (Finset.mem_filter.mpr ⟨e,hp⟩)))).symm
    _ = _ := Finset.sum_congr rfl fun p hp => by
      split
      · rename_i h
        rw [Finset.sum_eq_single_of_mem _ (hosts_mem.mpr h) (one p hp), src_dest]
      · rename_i h
        exact (Finset.sum_eq_zero fun k hk => one p hp k hk (by rintro rfl; exact h (hosts_mem.mp hk))).symm

end

section

omit [Device] [Playback] [RedRead] [Pulse] [Low.Program]

lemma Stripe.sum [Scale] [Fact Scale.Ok] {x : Hy (V 4)} {q a : Hy ℝ}
    {I : Type} [Nonempty I] {s : Hy (Finset I)} {f : Hy (I → Fld)}
    (card : ↑s.card ≲[sub] 1) (h : ∀ i : Hy I, Ev (i ∈ s) → Stripe (f i) x q a) :
    Stripe (fun y => ∑ i ∈ s, f i y) x q a where
  cont := by
    have e : Ev (∀ i ∈ s, ContinuousAt (f i) x) :=
      ev_forall.mpr fun i => ev_imp.mpr fun e => (h i e).cont
    exact e.mono fun g => tendsto_finsetSum _ g
  space := by
    exact (Typed.sum (f := fun i w => f i (tx (x 0) w)) (fun i e => (h i e).space) (b := 0)
      (by simpa)).mono_cost (.of_forall (by intro; simp))

lemma active_card [Scale] : ↑active.card ≲[sub] 1 :=
  ((show Std YY laneN by upar).map₂ (show Std YY laneR by upar)
    (fun m r => ((lanes m r).card : ℝ))).level_bound.mono level_le_sub

end
@[expose] def heat : Hy (ℤ → Fld → ℝ → Shell) :=
  fun i m t => ∑ l ∈ active, push i l m t

variable [Meter] [PulseOk] [DatesOk] [FlightOk] [RatesOk] [RedOK] [Scale]
  {s : Hy Plate} {i p : Hy ℤ} {n m : Hy Fld} {q : Hy ℝ} {x : Hy (V 4)}

lemma blast_stripe [DeviceOK] [PayloadOk] [Pitch]
    (d : DiskJet kReader 0 0 n) (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    (pair : Paired s (cal.labelStack i)) (hx : InCh x)
    (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q) :
    Stripe (blast i p n) x q (q*S-100) := by
  let := hi.ok.fact
  refine Stripe.sum (f := fun l => source i l p n) active_card fun l h => ?_
  have job : Job i l := ⟨hi,h⟩
  by_cases near : Mic 0 (Pulse.mark i l 0) (x 0)
  · refine (source_stripe job (disk_reads d) hp hx ⟨sq,?_⟩).1
    exact ((pair.band bq sq).roll (u := start i) (by
      unfold Lim
      exact (.trans (.of_abs_le (.of_forall (abs_sub_comm _ _).le)) (mark_start job near)))).amp
  · exact .hush (mute job (disk_reads d) near)

lemma blast_heat [FilmOk] [ProgramOk]
    (d : DiskJet kReader 0 0 n) (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    (pair : Paired s (cal.labelStack i)) (hx : InCh x)
    (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q)
    (r : ∀ l : Hy Lane, Job i l → Reads i l (2*A) (n-m)) :
    ‖flash s i p x (heat i m (x 0)) - blast i p n x‖ ≲[sub] hh ^ (q*S + 1.95*A) := by
  simp only [heat,map_sum,blast,← Finset.sum_sub_distrib]
  exact .norm_sum_of_card active_card fun l hl =>
    tether ⟨hi,hl⟩ hp pair hx bq sq (disk_reads d) (r l ⟨hi,hl⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
