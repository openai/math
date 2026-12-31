module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Window
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Slice.SliceImpulse
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Span
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.GaugeEstimate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.TransfersOfClockEstimates


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript.Slice

open Analysis.AsymptoticField Set
open Orr NonlinearStack MovingDomain StressInverse
open PolarPhase (pr)
open scoped Matrix Matrix.Norms.Elementwise FastCol FastMatrix
open Cadence PortEnvironment Material Matrix

variable [Scale]

section

variable [Params]

def mismatch (d : ProbeBudget) (i : Fin 6) (V : Stress) (p : ST) :=
  V p *ᵥ (MovingDomain.frame d.Y p *ᵥ (frameQ i).d)

def energy (d : ProbeBudget) (V : Stress) (p : ST) :=
  Stroke.bill d.days (fun t => d.A (t, p.2)) (fun t => V (t, p.2)) p.1

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Farm] [Badge]

/-- Lane delivery from the three-plane transaction on a slow command:
approximate plane constraint and bill with respect to the actual frame
and strain. Input for ordinary sales. -/
structure Ordinary (d : ProbeBudget) (i : Fin 3) (V : Stress) : Prop where
  reg : RegularOn V d.D
  support {p} : p ∈ d.D → V p ≠ 0 →
    p.1 ∈ d.late ∧ p.2 ∈ d.body ∩ (station (ord i)).patch 0.001
  symm : ∀ p ∈ d.D, (V p)ᵀ = V p
  size : MovingDomain.LineExtensionBound (slowRun d d.omega).sheet V (PolarPhase.pr 551)
  dot : MovingDomain.LineExtensionBound (slowRun d d.omega).sheet
    (MovingDomain.dot V) (PolarPhase.pr 551)
  mismatch : MovingDomain.LineExtensionBound (slowRun d d.omega).sheet
    (mismatch d (ord i) V) (PolarPhase.pr 556)⁻¹
  energy : MovingDomain.LineExtensionBound
    (slowRun d d.omega).sheet (energy d V) (PolarPhase.pr 556)⁻¹

/-- Analogous beacon delivery. No bill needed: a crest will multiply this
mask and enable the corresponding beacon sale. -/
structure Beacon (d : ProbeBudget) (i : Fin 3) (V : Stress) : Prop where
  reg : RegularOn V d.D
  sleeve {p} : p ∈ d.D → V p ≠ 0 →
    p.1 ∈ watch ∧ p.2 ∈ (station (cyan i)).patch 0.001 ∧ 0.74 ≤ chiQ p.2
  symm : ∀ p ∈ d.D, (V p)ᵀ = V p
  trace : ∀ p ∈ d.D, (V p).trace = 0
  size : MovingDomain.LineExtensionBound (fastRun d d.omega).sheet V (PolarPhase.pr 543)
  mismatch : MovingDomain.LineExtensionBound (fastRun d d.omega).sheet
    (mismatch d (cyan i) V) (PolarPhase.pr 556)⁻¹

variable [Return.Baseline]

/-- Slicing a command on the actual desk: the three lanes together refund
the command up to a pose and a cheap receipt. -/
structure Deal (d : ProbeBudget) : Prop where
  ordinary (S) : d.Slow S → ∃ V : Fin 3 → Stress,
    (∀ i, Ordinary d i (V i)) ∧ Motor.Carry d (d.stress S) (∑ i, V i)
  beacon (M w) : Armor d chiQ M → MovingDomain.Inside d.D d.K M →
    RayPacket d w →
    ∃ V : Fin 3 → Stress, (∀ i, Beacon d i (V i)) ∧
      Motor.Carry d (d.stress (pulse w M)) (∑ i, pulse w (V i))

end

/-!
## Tripod geometry
-/

def Triple (g : Fin 3 → Fin 6) : Prop :=
  Function.Injective (fun i => (station (g i)).slot)

omit [Scale] in
lemma ord_triple : Triple ord := by unfold Triple Function.Injective; decide

omit [Scale] in
lemma cyan_triple : Triple cyan := by unfold Triple Function.Injective; decide

private def pole (s : WindingPlacement.Slot) := O2.spin (inj2 (FinalInsertion.row s))

private lemma angle_pole {s t : WindingPlacement.Slot} (ne : s ≠ t) :
    ‖(pole t ⨯₃ pole s) 2‖ = 1 := by
  have h : (s.val : ℝ) - t.val ≠ 0 :=
    sub_ne_zero.mpr fun e => ne (Fin.ext (by exact_mod_cast e))
  have e : (pole t ⨯₃ pole s) 2 =
      fixed (((Real.sqrt (1 + (t.val : ℝ) ^ 2))⁻¹ * (Real.sqrt (1 + (s.val : ℝ) ^ 2))⁻¹) *
        ((s.val : ℝ) - t.val)) := by
    simp [pole, FinalInsertion.row, cross_apply, fixed_mul, fixed_sub]
    ring
  rw [e]
  exact norm_fixed (mul_ne_zero (by positivity) h)

variable [Params] {d : ProbeBudget} {p : Proxy} {b : Base d}

/-- Frame tripod for a group of three lanes. -/
def Proxy.axis (p : Proxy) (i : Fin 6) (z : ST) :=
  p.F z *ᵥ (frameQ i).d

def Proxy.fan (p : Proxy) (group : Fin 3 → Fin 6) : Fan AsymptoticVector3 where
  axis j := p.axis (group j)
  grad := p.D
  normal := p.n

private lemma narrow_watch (b : Base d) {k : Run AsymptoticVector3} (sub : k.sheet.Sub (wide d).sheet)
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {f : ST → Y} {a}
    (h : b.Gilt f a) :
    Watch k (levers d) f a :=
  ⟨h.loan.restrict sub,
    fun _ hv => ((Duty.watch (Duty.tag h)).space _ hv).restrict sub⟩

namespace Mock

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Farm] [FinalInsertion.StationLaw]
variable [HarmonicTransfer.FarApart]

lemma fit (m : Mock b p)
    {g} (t : Triple g) {k : Run AsymptoticVector3} (sub : k.sheet.Sub (wide d).sheet) :
    (p.fan g).Fit k (levers d) (pr 540) := by
  let turn i j := ((frameQ (g j)).d ⨯₃ (frameQ (g i)).d) 2
  have hor i : (frameQ (g i)).d 2 = 0 := rfl
  have s z hz := m.snap (sub.dom (a := z) hz)
  have angle i j (ne : i ≠ j) : ‖turn i j‖ = 1 := angle_pole (fun e => ne (t e))
  have wedge i j z hz : (p.fan g).wedge i j z = turn i j * (p.n z ⬝ᵥ p.n z) :=
    LeadingFrame.axis_wedge (s z hz).det (hor i) (hor j)
  have le : ink ≤ pr 540 := by trop
  refine {
    one_lt := by trop
    axis := ?_
    normal := narrow_watch b sub (m.normal_price.mono le)
    grad := narrow_watch b sub (m.grad.mono le)
    transverse := by
      intro i j ne z hz
      rw [wedge _ _ z hz]
      exact mul_ne_zero (norm_ne_zero_iff.mp ((angle i j ne).trans_ne one_ne_zero))
        (s z hz).square
    angle := ?_
    dual := (m.den.loan.restrict sub).mono le
    dot := by
      intro z hz i
      rw [dotProduct_comm]
      exact ((s z hz).last _).trans (hor i)
    trace := fun z hz => (s z hz).trace
    axis_evolution := ?_
    normal_evolution := by
      intro z hz
      change MovingDomain.dot p.n z = -((p.D z)ᵀ *ᵥ p.n z)
      rw [(s z hz).normal, (s z hz).symm]
  }
  · intro i
    exact narrow_watch b sub ((m.frame.mulVec (.const _)).mono
      (by rw [LeadingFrame.Kindle.norm_axis, mul_one]; exact le))
  · intro i j ne
    have u := (LineExtensionBound.const _ (turn i j)⁻¹).mul (m.den.loan.restrict sub)
    refine (u.mono (by rw [norm_inv, angle i j ne, inv_one, one_mul]; exact le)).congr fun z hz => ?_
    rw [wedge i j z hz, mul_inv]
    rfl
  · intro z hz i
    have dc := (m.frame.cdAt (sub.dom hz) (1, 0)).mulVec
      (HasRegularDerivAlongAt.const (frameQ (g i)).d)
    rw [mulVec_zero, add_zero] at dc
    exact dc.eqn.trans ((s z hz).column _ (hor i))

end Mock

/-! ## Lane delivery estimates -/

section

variable {V M : Stress} {z : ST} {i : Fin 6} {ζ : Signal}

/-- Extend the lane delivery by zero for the actuators. -/
def send (d : ProbeBudget) (ζ : Signal) (V : Stress) :=
  d.yard.indicator (amplify ζ V)

lemma send_eq (hz : z ∈ d.yard) : send d ζ V z = ζ z • V z := indicator_of_mem hz _

lemma of_send (hn : send d ζ V z ≠ 0) : z ∈ d.yard ∧ ζ z ≠ 0 ∧ V z ≠ 0 := by
  have hz := mem_of_indicator_ne_zero hn
  rw [send_eq hz] at hn
  exact ⟨hz, fun he => hn (by rw [he, zero_smul]), fun he => hn (by rw [he, smul_zero])⟩

lemma send_symm (h : ∀ z ∈ d.yard, (V z)ᵀ = V z) :
    (send d ζ V z)ᵀ = send d ζ V z := by
  by_cases hn : send d ζ V z = 0
  · rw [hn, transpose_zero]
  · have hz := (of_send hn).1
    rw [send_eq hz, transpose_smul, h _ hz]

lemma send_trace {ζ : Signal} (h : ∀ z ∈ d.yard, (M z).trace = 0) (z) :
    (send d ζ M z).trace = 0 := by
  by_cases hn : send d ζ M z = 0
  · rw [hn, trace_zero]
  · have hz := (of_send hn).1
    rw [send_eq hz, trace_smul, h _ hz, smul_zero]

lemma send_pulse (d : ProbeBudget) (f : 𝓡 → 𝓡) (ζ : Signal) (M : Stress) :
    pulse f (send d ζ M) = send d ζ (pulse f M) := by
  funext z
  unfold pulse send
  by_cases hz : z ∈ d.yard
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    exact smul_comm ..
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]

section
variable {s : MovingDomain.Sheet ST} {a : ℝ}

lemma Bell.sell (q : Bell d ζ) (hs : s.Sub (wide d).sheet)
    (h : MovingDomain.LineExtensionBound s V a) :
    MovingDomain.LineExtensionBound s (send d ζ V) a :=
  (((q.fee.restrict hs).smul h).mono (by rw [one_mul])).congr fun _ hz => send_eq (hs.dom hz)

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Farm] [FinalInsertion.StationLaw]

/-- The remaining small comparison, with the actual axes, will
be used as a mismatch bound in the clock step. -/
lemma Mock.mismatch [HarmonicTransfer.FarApart] (m : Mock b p) (hs : s.Sub (wide d).sheet)
    (q : Bell d ζ) (h : MovingDomain.LineExtensionBound s V (pr 551))
    (hv : ∀ z ∈ d.yard, V z *ᵥ p.axis i z = 0) :
    MovingDomain.LineExtensionBound s (mismatch d i (send d ζ V)) (pr 556)⁻¹ := by
  have l := (m.axes _ rfl (LeadingFrame.Kindle.norm_axis i).le).restrict hs
  refine (((q.sell hs h).mulVec l).mono (by trop)).congr fun z hz => ?_
  have e := hv z (hs.dom hz)
  unfold Proxy.axis at e
  unfold Slice.mismatch
  beta_reduce
  rw [sub_mulVec, mulVec_sub, send_eq (hs.dom hz), smul_mulVec, smul_mulVec, e, smul_zero, sub_zero]

end

variable [HarmonicTransfer.FarApart]

lemma Bell.roof (q : Bell d ζ) (b : Base d) {a}
    (h : MovingDomain.LineExtensionBound (narrow d).sheet V a)
      (hi : MovingDomain.Inside d.yard (belt d) V) :
    PaidRoof d (send d ζ V) :=
  extend b.c (((q.fee.restrict b.merge).smul h).restrict b.journal)
    (hi.smul _)

omit [HarmonicTransfer.FarApart] in
lemma Bell.send_dot (q : Bell d ζ) {a} (h : b.Dated V a)
    (hz : z ∈ d.yard) :
    MovingDomain.dot (send d ζ V) z = ζ z • MovingDomain.dot V z := by
  have e : EqOn (send d ζ V) (fun z => ζ z • V z) d.yard := fun _ hz => send_eq hz
  have dc := (q.cdAt b hz).smul (h.cdAt hz _)
  rw [zero_smul, zero_add] at dc
  exact (dirDerivWithin_congr_open b.c.open_yard.isOpen hz e _).trans dc.eqn

lemma Bell.dot_sell (q : Bell d ζ) {a} (h : b.Dated V a) :
    MovingDomain.LineExtensionBound (narrow d).sheet (MovingDomain.dot (send d ζ V)) a :=
  (((q.fee.restrict b.merge).smul (Duty.pay_dot h)).mono (by rw [one_mul])).congr
    fun _ => q.send_dot h

omit [HarmonicTransfer.FarApart] in
private lemma Base.derivative (b : Base d) {a} (hz : z ∈ d.yard)
    (h : MovingDomain.LineExtensionBound (narrow d).sheet V a) :
    dirDerivWithin d.days 1 (fun t => (V (t, z.2)).trace) z.1 = (MovingDomain.dot V z).trace := by
  have ok := b.thin.ok
  have dc := (((h.reg ok).regAt (ok.open_dom.mem_nhds hz)).cdat (1, 0)).trace
  have r := (dc.comp (x := z.1) (.prod .id (.const z.2))).eqn
  exact (cds_of_mem_nhds (b.c.open_days.isOpen.mem_nhds hz.1) [1]).trans r

/-- After slicing energy-compatible planes, energy remains compatible
up to the small comparison error. -/
lemma Mock.shape (m : Mock b p) (q : Bell d ζ)
    (eo : ∀ z ∈ d.yard, ζ z * p.χ z = 0) (h : b.Dated V (pr 551))
    (hb : ∀ z ∈ d.yard, Stroke.bill d.days (fun t => p.D (t, z.2))
      (fun t => V (t, z.2)) z.1 = 0) :
    MovingDomain.LineExtensionBound (narrow d).sheet (energy d (send d ζ V)) (pr 556)⁻¹ := by
  have hs := q.sell b.merge h.loan
  have r := ((m.error.restrict b.merge).transpose.matMul hs).trace
  refine ((r.add r).mono (by trop)).congr fun z hz => ?_
  have e := hb z hz
  rw [Stroke.bill, b.derivative hz h.loan] at e
  unfold energy Stroke.bill
  rw [b.derivative hz hs, q.send_dot h hz]
  have eA : d.A z = p.D z + p.χ z • p.wave z + p.error d z := (add_sub_cancel ..).symm
  simp only [Prod.mk.eta, send_eq hz, eA, transpose_add, transpose_smul, Matrix.mul_smul,
    add_mul, smul_mul, smul_smul, eo z hz, zero_smul, trace_add, trace_zero,
    trace_smul, smul_eq_mul]
  linear_combination (ζ z) * e

end

/-! ## Beacon masks and cheap swap bill -/

open Slot in
private lemma pulse_window : Icc low d.high ⊆ phi '' d.dial.window := by
  intro t ht
  refine ⟨psi t, ⟨.inl ?_, .inl ?_⟩, phi_psi _⟩
  · exact (phi_le.mp ht.1).trans' (by norm_num)
  · exact (psi_le.mpr ht.2).trans (sub_le_self _ (half_pos Ports.spacer_pos).le)

variable [HarmonicTransfer.FarApart]

section

variable {f : 𝓡 → 𝓡}

lemma Base.wave (b : Base d) (h : RayPacket d f) :
    MovingDomain.LineExtensionBound (narrow d).time f (pr 544) := by
  have hw := b.c.timing.dial.of_band h.fee
    (fun _ hn => pulse_window (by_contra fun e => hn (h.support _ e)))
  refine LineExtensionBound.restrict (hw.mono (by rw [b.k])) ?_
  exact ⟨fun _ ht => b.c.timing.hours ht.1, fun _ => subset_rfl⟩

lemma Base.lamp (b : Base d) (h : RayPacket d f) :
    b.Tag (fun z => f z.1) (pr 544) := by
  have hw := b.wave h
  refine ⟨hw.comp (narrow d).clock, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  refine ((LineExtensionBound.zero _).mono hw.nonneg).congr fun z hz => ?_
  exact (b.thin.dirDerivWithin_place hz (hw.comp (narrow d).clock) _).trans
    (dirDerivWithin_const (f z.1) _)

lemma Mock.kick_dot (m : Mock b p) {M} (h : b.Dated M (pr 542)) :
    b.Dated (p.kick M) (pr 543) :=
  ((b.trim m.inv).mulVec (m.normal_fee.cross (h.mulVec m.normal_fee)).neg).mono (by trop)

variable [Badge] {M : Stress}

lemma Base.mask (b : Base d) (h : Armor d chiQ M) :
    b.Gilt M (pr 542) := by
  refine (stamp_anchor (h.loan.restrict b.armor) (h.dated.restrict b.armor)
    (fun i => ?_)).mono (by rw [b.k]; trop)
  exact ((h.anchor i).loan.restrict b.armor).mono (by rw [b.k]; trop)

lemma mask_roof (b : Base d) (h : Armor d chiQ M)
    (hi : MovingDomain.Inside d.D d.K M) :
    PaidRoof d M := by
  have r : MovingDomain.Inside d.D d.roof M := fun _ hz hn =>
    ⟨hi hz hn, scan_late b.runway (Watch.watch_scan (h.support hn).1), trivial⟩
  have l := b.c.lineExtensionBound_of_journal ((b.trim (b.mask h)).loan.restrict b.journal)
    (r.weaken inter_subset_right)
  exact ⟨l.reg b.c.sheet, r⟩

/-- Oscillatory plane split: the carry-over is cheap, by parts.
Both the crest primitive price and dot of the slow kick are needed. -/
lemma Mock.cheap
    (m : Mock b p) (h : Armor d chiQ M) (hf : RayPacket d f) :
    MovingDomain.LineExtensionBound (narrow d).sheet (p.swapBill d (pulse f M)) (1 / 2) := by
  have ha := b.c.timing.act_days
  have hi : ∀ t ∈ d.days, ∀ v ∈ (narrow d).time.dir t, ‖v‖ ≤ ‖d.tier.tall‖ :=
    fun _ ht _ hv => (b.c.clock.norm_le ht.1 hv).trans
      ((b.c.span ht.1).trans (by rw [b.k]; trop))
  have k := m.kick_dot (b.trim (b.mask h))
  have timed : Orr.Timed (narrow d) (p.kick M) (pr 543) := ⟨k.loan, Duty.pay_dot k⟩
  have small := hf.primitive b.thin ha ((b.lamp hf).loan.mono (by rw [b.k])) hi
  have e : p.kick (pulse f M) = fun z => f z.1 • p.kick M z := by
    funext z
    unfold Proxy.kick Proxy.torque pulse
    rw [smul_mulVec, map_smul, ← smul_neg, mulVec_smul]
  have bank := b.thin.parts ha (b.wave hf).ni small timed
  refine (m.swapBill_lineExtensionBound (bank.congr ?_)).mono ?_
  · rw [e]; exact fun _ _ => rfl
  · rw [b.k]; trop [smallTwo]

end

/-! ## Q slicing -/

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

/-- Static part of the recipe. -/
structure Stage (b : Base d) (p : Proxy) (mark : Fin 6 → Signal) : Prop extends Mock b p where
  mark_fee (i : Fin 6) : Bell d (mark i)
  off (i : Fin 6) : ∀ z ∈ d.yard, mark i z * p.χ z = 0
  stripe (i : Fin 6) : ∀ z ∈ d.yard, mark i z ≠ 0 → z.2 ∈ (station i).patch 0.001

namespace Stage

variable [Return.Baseline] [StressInverse.Law] {mark : Fin 6 → Signal}
    (s : Stage b p mark) (w : d.World)
include s w

/-- While the impulse transaction for one plane sees a single lane, the total
nonoscillatory swap bill depends only on the sum of the torques. Thus we can
settle this bill on behalf of the whole span. -/
lemma settle (group : Fin 3 → Fin 6) {W : Fin 3 → Stress} {U : Stress}
    (hu : PaidRoof d U) (h : ∀ i, b.Tag (W i) (pr 551))
    (hi : ∀ i, MovingDomain.Inside d.yard (belt d) (W i))
    (ht : EqOn (p.torque U) (p.torque (∑ i, W i)) d.yard)
    (due : Cancel d ((∑ i, W i) + p.swapBill d U - U)) :
    Motor.Carry d (d.stress U) (∑ i, send d (mark (group i)) (W i)) := by
  have o := w.office
  refine Cancel.carry o b.c b.k hu (.sum (fun i => (s.mark_fee _).roof b (h i).loan (hi i))) ?_
  have e := Cancel.sum o (fun i => s.lane w (s.mark_fee (group i)) (s.off _) (h i) (hi i))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at e
  refine (e.add o due).congr (fun z hz => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    s.swapBill_sum h ht hz, send_eq hz, amplify]
  abel

variable [Farm] [FinalInsertion.StationLaw]

/-- Ordinary slicing.

The span target includes a correction which doesn't change the
torque (its normal column is zero). Thus the aggregate swaps of
the resulting planes are precisely the prepaid correction. -/
lemma ordinary {U} (h : d.Slow U) :
    ∃ L : Fin 3 → Stress, (∀ i, Ordinary d i (L i)) ∧
      Motor.Carry d (d.stress U) (∑ i, L i) := by
  let target := U - p.swapBill d U
  have e : (narrow d).sheet = d.paid.sheet := b.c.magazine_sheet
  have ud : b.Dated U (pr 550.2) := by
    apply stamp_anchor
    · rw [e]; exact h.paid.mono (by rw [b.k]; trop)
    · rw [e]; exact h.dot.mono (by rw [b.k]; trop)
    · rw [e]; exact fun i => (h.anchor b.k i).mono (by rw [b.k]; trop)
  have t : b.Dated target (pr 550.5) :=
    (ud.sub (s.swapBill_fee (Duty.tag ud))).mono (by trop)
  have sym (z) (hz : z ∈ d.yard) : (target z)ᵀ = target z := by
    unfold target
    rw [Pi.sub_apply, transpose_sub, h.symm z (b.c.yard_sub hz), Proxy.swapBill_symm]
  have ui := h.inside.mono b.c.yard_sub
  have ti := ui.sub (p.swapBill_inside b ui)
  have zero (x) (hx : x ∈ d.omega) : Silent (narrow d) target x d.act :=
    fun _ ht he => ti.eq_zero ⟨ht, hx⟩ fun hn => ProbeBudget.Climate.before_act he hn.1
  obtain ⟨W, total, r⟩ := spanSlow b.thin b.c.timing.act_days (s.fit ord_triple b.merge)
    (Duty.watch (Duty.tag t)) (Duty.pay_dot t) le_rfl sym zero

  have g (i) : b.Dated (W i) (pr 551) :=
    (stamp ((r i).1.bridge b.thin.ok) (r i).2.1).mono (by trop)
  have gi (i) : MovingDomain.Inside d.yard d.floor (W i) := by
    intro z hz hn
    by_contra he
    exact hn ((r i).2.2 z hz |>.1 fun _ ht hle =>
      ti.eq_zero ⟨ht, hz.2⟩ fun f => he ⟨d.late_upper hle f.1, f.2⟩)
  have gb i := (gi i).weaken (floor_belt b.c)
  refine ⟨fun i => send d (mark (ord i)) (W i), ?_, ?_⟩
  · intro i
    have q := s.mark_fee (ord i)
    have a := (r i).2.2
    exact {
      reg := (q.roof b (g i).loan (gb i)).reg
      support := by
        intro z _ hn
        obtain ⟨hz, hm, hv⟩ := of_send hn
        exact ⟨(gi i hz hv).1, (gi i hz hv).2, s.stripe _ _ hz hm⟩
      symm := fun _ _ => send_symm (fun z hz => (a z hz).2.1)
      size := q.sell b.merge (g i).loan
      dot := q.dot_sell (g i)
      mismatch := s.mismatch b.merge q (g i).loan (fun z hz => (a z hz).2.2.1)
      energy := s.shape q (s.off _) (g i) (fun z hz => (a z hz).2.2.2)
    }
  refine s.settle w ord ?_ (fun i => Duty.tag (g i)) gb ?_ ?_
  · exact ⟨h.loan.reg b.c.sheet, b.c.roof h.inside⟩
  · intro z hz
    obtain ⟨c, k⟩ := total z hz
    rw [Proxy.torque, Proxy.torque, Finset.sum_apply, sub_eq_iff_eq_add'.mp k]
    unfold target
    rw [Pi.sub_apply, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
      Proxy.no_push (s.snap hz), sub_zero, map_add, map_smul, cross_self, smul_zero, add_zero]
  · refine (Cancel.zero w.office).spherical fun z hz => ?_
    obtain ⟨c, k⟩ := total z hz
    refine ⟨c, ?_⟩
    rw [Pi.zero_apply, sub_zero, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, ← k]
    unfold target
    rw [Pi.sub_apply]
    abel

variable [Badge]

/-- Beacon slicing: use the fast span on the mask itself. -/
lemma beacon {M : Stress} {f}
    (h : Armor d chiQ M) (hi : MovingDomain.Inside d.D d.K M) (hf : RayPacket d f) :
    ∃ V : Fin 3 → Stress, (∀ i, Beacon d i (V i)) ∧
      Motor.Carry d (d.stress (pulse f M)) (∑ i, pulse f (V i)) := by
  obtain ⟨W, total, r⟩ := spanFast b.thick (s.fit cyan_triple ⟨subset_rfl, fun _ => subset_rfl⟩)
    (Duty.watch (Duty.tag (b.mask h)))
      (fun z _ => h.symm z) (fun z _ => h.trace z)
  have m := mask_roof b h hi
  have wi i : MovingDomain.Inside d.yard (belt d) (W i) :=
    (to_belt b.c m.inside).of_imp fun z hz => ((r i).2 z hz).1
  have g (i) : MovingDomain.Duty b.thick.ok (ways d) (W i) (pr 543) :=
    ((r i).1.bridge b.thick.ok).mono (by trop)
  have j (i) := b.trim (g i)
  refine ⟨fun i => send d (mark (cyan i)) (W i), ?_, ?_⟩
  · intro i
    have q := s.mark_fee (cyan i)
    have a := (r i).2
    have l := (g i).loan.restrict b.fast
    exact {
      reg := (q.roof b (j i).loan (wi i)).reg
      sleeve := by
        intro z _ hn
        obtain ⟨hz, hm, hv⟩ := of_send hn
        obtain ⟨hz', hh⟩ := h.support (q := z) (fun e => hv ((a z hz).1 e))
        rw [ite_eq_left b.k] at hh
        exact ⟨hz', s.stripe _ _ hz hm, hh⟩
      symm := fun _ _ => send_symm (fun z hz => (a z hz).2.1)
      trace := fun _ _ => send_trace (fun z hz => (a z hz).2.2.2) _
      size := q.sell b.fast l
      mismatch := s.mismatch b.fast q (l.mono (by trop)) (fun z hz => (a z hz).2.2.1)
    }
  have eq : EqOn (∑ i, pulse f (W i)) (pulse f M) d.yard := by
    intro z hz
    simp only [Finset.sum_apply, pulse, ← Finset.smul_sum, total z hz]
  simp only [send_pulse]
  refine s.settle w cyan ?_ (fun i => ((b.lamp hf).smul (j i)).mono (by trop))
    (fun i => (wi i).smul _) ?_ ?_
  · exact ⟨pulse_reg b.c hf m.reg, m.inside.smul _⟩
  · intro z hz
    rw [Proxy.torque, Proxy.torque, eq hz]
  · refine (Cancel.small w.office ((s.cheap h hf).restrict b.journal)).congr fun z hz => ?_
    rw [Pi.sub_apply, Pi.add_apply, eq hz, add_sub_cancel_left]

lemma deal : Deal d where
  ordinary _ := s.ordinary w
  beacon _ _ := s.beacon w

end Stage

end PressureFeedback.ApertureScript.Slice

end

end OAI.MathematicalPhysics.NavierStokes
