module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeShot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeVirtual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Trace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Virtual alignment: preparing the equations

ECouple.2. Reflection of the slot state in virtual coordinates.

* Begin with the plot (`Swatch`) for the reference, after trim. Exact slots,
  and exact even with just the regular part; estimates as in `Shot`.
* Evaluate the slot velocity for another regular metric and setting,
  at slots shifted from the reference by variable ζ. View through
  `snap`, a snapshot at the perturbed event. Reply to two needs:
* At reference need to lift a frame error. See `Swatch.Body.lift`:
  check `Primed` for the reference slot problem, then `spark`.
* Need virtual slots. Take a nudge as in `Virtual`; into `Mirror`.
  Prepare RHS estimates: full Jacobian under control
  even in joint symbol tests (`stock`); tiny RHS at ζ=0 (`error`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER Gauge Set Topology Filter Function
open scoped Accelerate

namespace Meter
variable {E α F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α] [Fintype α]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : ℕ} {m : Meter l} {f g : ℋ (X l → E → F)} {x : ℋ E}

omit [Fintype α] in
private theorem stock_pds {n j : ℕ} (hf : m.Stock n f x)
    (w : List α) (hw : w.length + j ≤ n) :
    m.Stock j (fun q ↦ pds w (f q)) x := by
  induction w generalizing j with
  | nil => exact hf.lower (by simpa using hw)
  | cons i w ih =>
    have hl : w.length + (j + 1) ≤ n := by simpa [← Nat.add_assoc, Nat.add_right_comm] using hw
    exact (ih hl).mobile.pd i

theorem stock_tape {n j : ℕ} (hf : m.Stock (n + j) f x) :
    m.Stock j (fun q ↦ tape n (f q)) x :=
  Watch.Stock.pi fun w ↦ stock_pds hf w.1 (Nat.add_le_add_right w.2 _)

theorem read_tape {n : ℕ} {s : ℋ ℝ} (hf : m.Stock n f x) (hg : m.Stock n g x)
    (he : m.Jet n (f-g) x s) :
    m.Read (fun q y ↦ tape n (f q) y - tape n (g q) y) x s := by
  apply Sym.pi
  rintro ⟨w, hw⟩
  refine (he.view_one w hw).congr ?_
  evt [hf.reg, hg.reg] with hf hg
  filter_upwards [hf, hg] with z hz hz'
  exact (pds_sub w (hz.lower (by exact_mod_cast hw)) (hz'.lower (by exact_mod_cast hw))).symm

omit [Fintype α] in
theorem stock_change {n : ℕ} (hf : m.Stock n f x) (he : m.Jet n (g-f) x 1)
    (eq : Ev (g m.p = f m.p)) : m.Stock n g x := by
  have h : m.Jet n g x 1 := by
    simpa using he.add hf.jet
  exact ⟨h.reg, fun w hw ↦ ⟨h.view_one w hw,
    (hf.clean w hw).tame.congr (eq.mono fun e ↦ by
      change pds w (f m.p) x = _
      rw [← e])⟩⟩

end Meter

variable [Epoch]
attribute [local instance] Setup.ready Setup.ladder Setup.stock

/-- Cached instance to avoid costly typeclass searches. -/
local instance : FiniteDimensional ℝ (Cfg.Trace cfg) := inferInstance

/-! ## Slot velocities -/

namespace Swatch
variable {S : Spool} (P : Swatch S)

/-- Lab event on current ray. -/
def ray (t : ℋ ℝ) : ℋ (X 4) := (P.pose P.p t).event t

/-- Reference regular part (lab), at trimmed desk. -/
def piece : ℋ (X P.n → TenF) :=
  fun q ↦ P.part q ∘ (P.desk q).psi

theorem back_eq [Cur] (q : X P.n) :
    (P.x q).back = (P.desk q).psi :=
  (P.x q).back_trim.symm

theorem piece_eq [Cur] (q : X P.n) :
    (P.x q).piece (P.B q) = P.piece q := by
  rw [Draft.piece, P.back_eq]
  rfl

def anchor : ℋ (X P.n → Cfg cfg) :=
  fun q ↦ (P.x q).anchor (P.B q)

/-- Time and slot shift ζ. -/
abbrev Node := ℝ × Source.Slots cfg

def shift : ℋ (X P.n → Node → Source.Slots cfg) :=
  fun q z ↦ P.slots q z.1 + z.2

/-- Slot velocity as a field on nodes. -/
def vel (f : ℋ (X P.n → Frozen)) (g : ℋ (X P.n → TenF)) :
    ℋ (X P.n → Node → Source.Slots cfg) :=
  fun q z ↦ Source.velocity (f q) (g q) rates z.1 (P.shift q z)

/-- Snapshot at shifted slots. -/
def snap (f : ℋ (X P.n → Frozen)) (g : ℋ (X P.n → TenF)) :
    ℋ (X P.n → Node → Cfg.Trace cfg) :=
  fun q z ↦
    let y := (P.shift q z).pose.event z.1
    (P.shift q z, tape cfg.arity (g q) y, tape cfg.arity (f q).data y)

/-- Events mapping back into the regular zone. -/
abbrev Zoned (y : ℋ (X 4)) := Ev ((P.desk P.p).psi y ∈ S.slow.zone)

/-- Admissible fields: physical jets in stock. One extra order beyond arity;
at the reference event this will allow slot Jacobian estimates. -/
structure Image (y : ℋ (X 4)) (f : ℋ (X P.n → Frozen)) (g : ℋ (X P.n → TenF)) : Prop where
  metric : (P.meter (y 0)).Stock (cfg.arity + 1) g y
  settings : (P.meter (y 0)).Stock (cfg.arity + 1) (fun q ↦ (f q).data) y
  temporal : ordinary.Safe {g | Temporal (unpack g)} (g P.p y)

namespace Body
open StableAttractors.Extensions
variable [Setup] {P} (h : P.Body 10)
include h

variable {y : ℋ (X 4)}

theorem zoned (t : ℋ ℝ) : P.Zoned (P.ray t) := by
  evt [(h.pose t).mem, zone_axis t] with hv hz
  have e : (P.desk P.p).psi (P.ray t) = X.cons t focus :=
    Source.unchart_chart (z := P.pose P.p) (x := X.cons t focus) hv
  rwa [e]

theorem in_tube (hy : P.Zoned y) : Ev (y ∈ tube 1) := by
  evt [(h.pose (y 0)).mem, h.phi_tube (zone_full hy)] with hv ht
  have e : (P.desk P.p).phi ((P.desk P.p).psi y) = y :=
    Source.chart_unchart (z := P.pose P.p) (x := y) hv
  rwa [e] at ht

theorem inverse (hy : P.Zoned y) :
    (P.meter (y 0)).Stride (cfg.arity + 1) (fun q ↦ (P.desk q).psi) y :=
  (h.posed _).psi (tube_dom (h.in_tube hy))

/-- The reference fields themselves are admissible. -/
theorem original (hy : P.Zoned y) : P.Image y (fun _ ↦ f₀) P.piece :=
  ⟨(h.inverse hy).stock (y := (P.desk P.p).psi y) (h.part_stock hy),
    h.settings_stock _ (h.in_tube hy), h.part_temp hy⟩

theorem pace (t : ℋ ℝ) :
    (P.meter t).Pace (cfg.arity + 1) P.shift (t, 0) := by
  have hs := h.slots_pace t
  have r (L : Node →L[ℝ] ℝ) :=
    Meter.Stride.linear (n := cfg.arity + 1) (x := (t, 0)) hs.cap L
  exact ((r (.fst ..)).pace hs).add
    ⟨Meter.Stride.linear hs.cap (ContinuousLinearMap.snd ℝ ℝ (Source.Slots cfg)), Dom.zero⟩

theorem shift_pose (t : ℋ ℝ) :
    ordinary.Safe {z : Source.Pose cfg | z.Valid} (P.shift P.p (t, 0)).pose := by
  simp only [shift, add_zero]
  exact h.pose t

/-- From node to shifted event. -/
theorem step (t : ℋ ℝ) :
    (P.meter t).Stride (cfg.arity + 1)
      (fun q z ↦ (P.shift q z).pose.event z.1) (t, 0) ∧
    Ev ((P.shift P.p (t, 0)).pose.event t = P.ray t) := by
  have hp := ((h.pace t).clm (.fst ..)).clm (.fst ..)
  refine ⟨Meter.event (t := ContinuousLinearMap.fst ℝ ℝ (Source.Slots cfg)) hp (h.shift_pose t),
    Ev.all ?_⟩
  intro
  rw [shift, add_zero]
  rfl

variable {t : ℋ ℝ} {f : ℋ (X P.n → Frozen)} {g : ℋ (X P.n → TenF)}

theorem usable (hi : P.Image (P.ray t) f g) :
    Ev (∀ᶠ z in 𝓝 (P.p, t, (0 : Source.Slots cfg)),
      Source.Usable cfg.arity (f z.1) (g z.1) rates z.2.1 (P.shift z.1 z.2)) := by
  evt [hi.temporal.mem, (h.shift_pose t).mem, (h.step t).2,
    hi.metric.val.view.uc cfg.arity le_top, hi.settings.val.view.uc cfg.arity le_top,
    (h.pace t).drift.uc.continuous] with ht hz e hg hf hc
  change CAt _ (uncurry g) (P.p, P.ray t) at hg
  change CAt _ (uncurry fun q ↦ (f q).data) (P.p, P.ray t) at hf
  rw [← e] at ht hg hf
  have hu : Source.Usable cfg.arity (f P.p) (g P.p) rates t (P.shift P.p (t, 0)) :=
    ⟨Setup.good, hz, ht,
      hg.chain (f := fun y ↦ (P.p, y)) (contDiffAt_const.prodMk contDiffAt_id),
      hf.chain (f := fun y ↦ (P.p, y)) (contDiffAt_const.prodMk contDiffAt_id)⟩
  exact (continuousAt_fst.prodMk (continuousAt_const.prodMk
    (continuousAt_snd.fst.prodMk hc))).eventually (Source.usable_family_ev hu (by simp) hf hg)

theorem snap (hi : P.Image (P.ray t) f g) :
    (P.meter t).Stock 1 (P.snap f g) (t, 0) ∧
    ordinary.Safe (Cfg.arena cfg) (P.snap f g P.p (t, 0)) := by
  obtain ⟨he, id⟩ := h.step t
  have low : 1 ≤ cfg.arity + 1 := by omega
  have hs : (P.meter t).Stock 1 (P.snap f g) (t, 0) :=
    ((h.pace t).stock.lower low).prodMk
      (((he.lower low).stock (Meter.stock_tape hi.metric) id).prodMk
       ((he.lower low).stock (Meter.stock_tape hi.settings) id))
  exact ⟨hs, safe_arena hs.val.safe (h.shift_pose t)
    (hi.temporal.congr (id.mono fun e ↦ congrArg (g P.p) e.symm))⟩

theorem vel (hi : P.Image (P.ray t) f g) :
    (P.meter t).Stock 1 (P.vel f g) (t, 0) := by
  obtain ⟨hs, ha⟩ := h.snap hi
  refine (hs.smooth Cfg.Trace.arena_open (Cfg.Trace.rate_reg Setup.good) ha).congr ?_
  evt [h.usable hi] with hu
  filter_upwards [hu.eventually_nhds] with z hz
  exact ((continuousAt_const.prodMk continuousAt_id).eventually hz).mono
    fun _ ↦ Source.velocity_eq

/-- Velocity inherits size of changes in the fields (counting low physical derivatives). -/
theorem vel_diff {s : ℋ ℝ} (hi : P.Image (P.ray t) f g)
    (hg : (P.meter t).Jet cfg.arity (g - P.piece) (P.ray t) s)
    (hf : (P.meter t).Jet cfg.arity (fun q ↦ (f q).data - f₀.data) (P.ray t) s) :
    (P.meter t).Read (P.vel f g - P.vel (fun _ ↦ f₀) P.piece) (t, 0) s := by
  have ho := h.original (h.zoned t)
  obtain ⟨si, ai⟩ := h.snap hi
  obtain ⟨so, ao⟩ := h.snap ho
  have sd : (P.meter t).Read (P.snap f g - P.snap (fun _ ↦ f₀) P.piece) (t, 0) s := by
    obtain ⟨he, id⟩ := h.step t
    have low : cfg.arity ≤ cfg.arity + 1 := by omega
    have sh : (P.meter t).Read (fun q z ↦ P.shift q z - P.shift q z) (t, 0) s := by
      simp only [sub_self]
      exact Sym.zero
    have dm := Meter.read_tape (hi.metric.lower low) (ho.metric.lower low) hg
    have ds := Meter.read_tape (hi.settings.lower low) (ho.settings.lower low) hf
    exact sh.prodMk ((he.read dm id).prodMk (he.read ds id))
  refine (Sym.compare_smooth sd si.val.view so.val.view Cfg.Trace.arena_open
    ((Cfg.Trace.rate_reg Setup.good).lower le_top) ai.liftFromOrdinary ao.liftFromOrdinary).congr ?_
  evt [h.usable hi, h.usable ho] with i o
  filter_upwards [i, o] with z iz oz
  exact congrArg₂ (· - ·) (Source.velocity_eq iz) (Source.velocity_eq oz)

/-! ## Lift of frame error -/

theorem anchored :
    Ev (∀ t, CAt cfg.arity (uncurry fun q ↦ (P.anchor q).rem) (P.p, X.cons t focus) ∧
      CAt cfg.arity (uncurry fun q ↦ (P.anchor q).frame) (P.p, t) ∧
      ∀ᶠ q in 𝓝 P.p, (P.anchor q).defect rates t = 0 ∧ (P.anchor q).error rates t = 0) := by
  refine Ev.forall_iff.mpr fun t ↦ ?_
  evt [h.seat, (h.part (zone_axis t)).uc cfg.arity le_top,
    (h.slots t).uc cfg.arity le_top] with seat rg rs
  refine ⟨rg, rs.fst, ?_⟩
  filter_upwards [seat t] with q hq
  have e := (hq t le_rfl).2
  have hd := e.exact.slots.fst_val.deriv
  exact ⟨sub_eq_zero.mpr hd,
    (Source.Frame.error_zero e.usable.valid rates _ (temporal e.usable (by room))).mpr hd⟩

omit [Setup] in
theorem inl (t : ℋ ℝ) :
    (P.meter t).Stride 1 (fun _ r ↦ ((r, 0) : Node)) t :=
  Meter.Stride.linear (m := P.meter t) h.ok.one_le
    (ContinuousLinearMap.inl ℝ ℝ (Source.Slots cfg))

/-- No nudge here: base the spark at the (fixed) reference, `Primed` on any spark dial. -/
theorem primed {u : ℋ (ℝ → ℝ)} (hu : K.g.SoftEnv u) (T : ℋ ℝ) :
    (sparkDial K.g S.R u T).Primed rates (fun _ ↦ P.anchor P.p)
      (fun _ ↦ f₀) (fun _ t ↦ (P.slots P.p t).2) := by
  let f : ℋ (ℝ → Cfg.Trace cfg) := fun r ↦ P.snap (fun _ ↦ f₀) P.piece P.p (r, 0)
  have eqn [Cur] :
      (P.anchor P.p).trace f₀ (fun r ↦ (P.slots P.p r).2) = f := by
    simp only [f, Swatch.snap, shift, add_zero]
    rfl
  have ok : (sparkDial K.g S.R u T).Ok := ⟨h.ok.one_le, fun _ ↦ hu⟩
  refine ⟨ok, Setup.good, ?_, bd_box ok ?_, ?_, h.part_stable T⟩
  · evt [h.seat] with s
    exact Eventually.of_forall fun _ t _ ↦ ((s t).self_of_nhds t le_rfl).2.usable
  · intro q t _
    simp only [eqn]
    have ht : K.g.Sym ⊤ f t (fun _ ↦ S.R) 1 :=
      ((h.inl t).stock (h.snap (h.original (h.zoned t))).1).val.view.curryRight (fun _ _ ↦ trivial)
    exact ht.liftRight
  · intro t _
    simp only [eqn]
    exact (h.snap (h.original (h.zoned t))).2

theorem lift {w : ℋ (ℝ → ℝ)} {d : ℋ (ℝ → Source.Frame cfg)}
    (hw : K.g.SoftEnv w) (hd : S.Frame w d) :
    ∃ z : ℋ (Cfg cfg), S.Lift (fun t ↦ trimOut⁻¹ * w t) (P.anchor P.p) d z := by
  -- Make room to spark with only a minor loss, by setting the dial properly.
  let u : ℋ (ℝ → ℝ) := fun t ↦ trimOut⁻¹ * w t
  have hp : Ev (0 < trimOut) := by simp only [chip.output]; exact chip.pos
  have hu : K.g.SoftEnv u := hw.const_mul (hp.mono fun e ↦ inv_pos.mpr e)
  have hl : K.g.Dom (trimOut * S.R ^ cfg.W) 1 := by
    simp only [chip.output]
    exact (chip.pay (j := 0) h.ok (by room) (by norm_num)).trans
      (chip.one le_rfl)
  have ha : Ev ((P.anchor P.p).Aligned rates) :=
    h.anchored.mono fun h ↦ funext fun t ↦ (h t).2.2.self_of_nhds.1
  -- Dial bound on the virtual drive `s • d`.
  have hb (T : ℋ ℝ) : (sparkDial K.g S.R u T).Bd (fun s t ↦ s • d t) trimOut := by
    apply bd_box (h.primed hu T).ok
    intro q t hq
    have he : Ev (u t ≠ 0) := hu.pos.mono fun h ↦ (h t).ne'
    have ds : K.g.Sym ⊤ d t (fun _ ↦ S.R) (trimOut * u t) :=
      (hd t).mono (Dom.of_le (hp.mono fun h ↦ by simp [u, h.ne']))
    simpa only [sub_zero] using! sym_slope (p := 0) (q := q) (c := fun _ ↦ u t) () he (hq ()) ds
  obtain ⟨z, hz⟩ := spark hl ha (h.primed hu) hb
  refine ⟨z, hz.pose, hz.frame, hz.rem, ?_⟩
  -- Verify the lift on a line through any matching plot.
  intro s n c q x b hs hp he
  have hh : (Swatch.mk (S := s) n c q x b).Body 10 :=
    (of_plot hs hp).lower (by norm_num)
  evt [hh.anchored, hz.act, he] with ha ht he
  intro t a
  let line (s : ℝ) := q + s • a
  have hl : line 0 = q := by simp [line]
  have hr : CAt cfg.arity line 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have path {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : X n × E → F} {y} (hg : CAt cfg.arity g (q, y)) :
      CAt cfg.arity (fun z : ℝ × E ↦ g (line z.1, z.2)) (0, y) := by
    rw [← hl] at hg
    exact hg.chain (x := (0, y)) (f := fun z ↦ (line z.1, z.2))
      ((hr.comp (0, y) contDiffAt_fst).prodMk contDiffAt_snd)
  refine ht t (fun s ↦ (x (line s)).anchor (b (line s))) (by rw [hl]; exact he) ?_ ?_ ?_
  · exact path (ha t).2.1
  · exact path (ha t).1
  · exact (show Tendsto line (𝓝 0) (𝓝 q) from hl ▸ hr.continuousAt).eventually
      ((ha t).2.2.mono fun _ h ↦ h.2)

end Body
end Swatch

/-! ## Nudge -/

/-- Nudged proposal for a virtual solve. -/
structure Mirror (S : Spool) extends Swatch S where
  start : ℋ ℝ
  b : ℋ (X n → TenF)
  f : ℋ (X n → Frozen)
  reserve : toSwatch.Body 100
  nudge : S.Nudge pc p start b f

namespace Mirror
open scoped Price
open Swatch

variable {S : Spool} (m : Mirror S)

theorem body : m.Body 10 :=
  m.reserve.lower (by norm_num)

def g : ℋ (X m.n → TenF) :=
  fun q ↦ (m.x q).virtualLab (m.B q) (m.b q)

/-- RHS for the slot correction. -/
def v : ℋ (X m.n → ℝ → Source.Slots cfg → Source.Slots cfg) :=
  fun q ↦ (m.x q).virtualRhs (m.B q) (m.b q) (m.f q)

/-- Initial box width. -/
def width₀ : ℋ ℝ := K.val ^ (-0.0008 : ℝ)

theorem g_sub [Cur] :
    m.g - m.piece = fun q ↦ m.b q ∘ (m.desk q).psi := by
  funext q y
  simp [g, Draft.virtualLab, m.toSwatch.back_eq, piece, Swatch.part]

theorem same : Ev (m.g m.p = m.piece m.p ∧ m.f m.p = f₀) := by
  evt [m.nudge.center] with h
  refine ⟨sub_eq_zero.mp ?_, h.2⟩
  simpa [h.1] using congrFun m.g_sub m.p

variable [Setup]

theorem rate (hs : S.Ok) {n : ℕ} (hn : n ≤ 10 * root) :
    K.Bd 0.0001 (S.R ^ n) := by
  have h := chip.pay (i := 0) (j := -1) hs hn (by norm_num)
  simp only [chip, neg_zero, zero_div, Real.rpow_zero, one_mul, neg_neg, one_div, H_pow] at h
  have : Ladder := inferInstance
  exact (Scale.Bd.of_dom h).mono (by price)

/-- Jet estimate directly from the nudge: through low derivatives still as tiny as
`width₀`; the chart change fits even in the low derivatives. -/
theorem delta {y : ℋ (X 4)} (hy : m.Zoned y) :
    (m.meter (y 0)).Jet (cfg.arity + 1) (m.g - m.piece) y width₀ ∧
    (m.meter (y 0)).Jet (cfg.arity + 1) (fun q ↦ (m.f q).data - f₀.data) y width₀ := by
  have hn : cfg.arity + 1 ≤ 10 * root := by room
  have hs : K.g.Dom (K.val ^ (-0.001 : ℝ) * S.R^(cfg.arity + 1)) width₀ :=
    (((K.pow_mag _).bd.mul (rate m.body.ok hn)).mono (by norm_num :
      (-0.001 : ℝ) + 0.0001 ≤ -0.0008)).dom
  have cap : Ev (1 ≤ (m.meter (y 0)).R) := m.body.ok.one_le
  have hb : (m.meter (y 0)).Jet (cfg.arity + 1) m.b ((m.desk m.p).psi y) width₀ :=
    (Meter.jet cap ((m.nudge.metric ((m.desk m.p).psi y)).lower le_top)).mono hs
  simp only [g_sub]
  exact ⟨(m.body.inverse hy).jet hb, (Meter.jet cap
    ((m.nudge.setting _ (m.body.in_tube hy)).lower le_top)).mono hs⟩

theorem image (t : ℋ ℝ) : m.Image (m.ray t) m.f m.g := by
  have hy := m.body.zoned t
  obtain ⟨hg, hf⟩ := m.delta hy
  have h := m.body.original hy
  have d : K.g.Dom width₀ 1 := by
    simpa using! ((K.pow_mag _).bd.mono (by norm_num : (-0.0008 : ℝ) ≤ 0)).dom
  exact ⟨Meter.stock_change h.metric (hg.mono d) (m.same.mono fun h ↦ h.1),
    Meter.stock_change h.settings (hf.mono d) (m.same.mono fun h ↦ congrArg Frozen.data h.2),
    h.temporal.congr (m.same.mono fun h ↦ congrFun h.1.symm _)⟩

theorem usable : Ev (∀ t, ∀ᶠ z in 𝓝 (m.p, t, (0 : Source.Slots cfg)),
    Source.Usable cfg.arity (m.f z.1) (m.g z.1) rates z.2.1 (m.shift z.1 z.2)) :=
  Ev.forall_iff.mpr fun t ↦ m.body.usable (m.image t)

omit [Setup] in
theorem v_eq [Cur] (q : X m.n) (t : ℝ) (w : Source.Slots cfg) :
    m.v q t w =
      Source.velocity (m.f q) (m.g q) rates t (m.slots q t + w) -
      Source.velocity f₀ (m.piece q) rates t (m.slots q t) := by
  unfold v Draft.virtualRhs
  rw [piece_eq]
  rfl

omit [Setup] in
theorem v_vel [Cur] :
    m.v = fun q t w ↦ m.vel m.f m.g q (t, w) - m.vel (fun _ ↦ f₀) m.piece q (t, 0) := by
  funext q t w
  simp only [v_eq, vel, Swatch.shift, add_zero]

theorem stock (t : ℋ ℝ) :
    (m.meter t).Stock 1 (fun q ↦ uncurry (m.v q)) (t, 0) := by
  have fst : (m.meter t).Stride 1 (fun _ (z : Node) ↦ z.1) (t, 0) :=
    Meter.Stride.linear (m := m.meter t) m.body.ok.one_le
      (ContinuousLinearMap.fst ℝ ℝ (Source.Slots cfg))
  simp only [v_vel]
  have h := m.body.vel (m.body.original (m.body.zoned t))
  exact (m.body.vel (m.image t)).sub (fst.stock ((m.body.inl t).stock h))

theorem error (t : ℋ ℝ) :
    m.AtT (fun q t ↦ m.v q t 0) t width₀ := by
  obtain ⟨g, f⟩ := m.delta (m.body.zoned t)
  have := m.body.vel_diff (m.image t) (g.lower (by omega)) (f.lower (by omega))
  simp only [v_vel]
  exact (m.body.inl t).read this

end Mirror

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom
