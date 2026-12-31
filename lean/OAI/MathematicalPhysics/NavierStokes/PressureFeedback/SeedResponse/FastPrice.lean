module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Record
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponsePrice
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare

/-!
# Cost of fast waves

For the final-cell plays of Record: from the line estimates,
charge both the nominal probe write and its response.
See `Price` for the bookkeeping.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {J : ℕ}

open Stress
open Real (exp)

namespace Reel

variable [p : Params] {d : Reel w J}

/-! ## Cost of coefficients for the response -/

/-- Weight for amplified response, before sowing. -/
def loud (d : Reel w J) (σ : ℝ) := fix σ + d.rise

namespace Valid

variable (h : d.Valid)
include h

theorem loud (σ) : A.GoodWeight w.box (d.loud σ) :=
  A.GoodWeight.add .fix h.weight

theorem log (z : d.Run) : z.fee d.rise ∈ Icc 0 Expo.gain :=
  h.range _ _

variable [Separated p]

theorem wave_cost (i) : Tube 1 0 (d.s.wave i) :=
  fun j => Tube.of_pocket (Pocket.single ((h.ready.solo.wave i j).mono (by separate)))

omit [Scale] h in
private theorem centerRate : Flight.centerFee ≤ ticket := by separate

theorem F_cost (k) : Tube 1 0 (d.b.F k).1 :=
  fun i j => Tube.of_pocket (Pocket.single (((h.center.F_le k).1 i j).mono centerRate))

theorem velocity_cost (k) : Tube 1 0 (d.b.F k).2 :=
  fun i j => Tube.of_pocket (Pocket.single (((h.center.F_le k).2 i j).mono centerRate))

theorem v_cost : Tube 1 0 d.v :=
  fun i => Tube.of_pocket (Pocket.single (((h.center.X_le _).1 i).mono centerRate))

theorem metric_cost : Tube 2 0 (DifferentialLayer.gram d.pre) :=
  ((h.F_cost _).tr.mat (h.F_cost _)).drop_left

theorem beta_cost : Tube 2 0 (DifferentialLayer.beta d.pre) :=
  (((h.F_cost _).tr.mat (h.velocity_cost _)).drop_left.sub
    ((h.velocity_cost _).tr.mat (h.F_cost _)).drop_left :)

theorem angle {a : w.Sym} {n f} (g : Tube n f a) (hf : A.GoodWeight w.box f) (i) :
    Tube (n + 1) f (w.daAngle i a) :=
  (h.ready.solo.amp_da hf g.box i).mono (by
    rw [toll_add, toll_one, add_comm]; gcongr; separate)

theorem angle_cost {u : DifferentialLayer.Vec w.Sym} {n f}
    (g : Tube n f u) (hf : A.GoodWeight w.box f) (i) :
    Tube (n + 1) f (w.daAngle i ∘ u) :=
  fun j => h.angle (g.val j) hf i

theorem curvature_cost : Tube 3 0 d.curvature :=
  h.angle_cost (h.angle_cost h.v_cost .zero _) .zero _

theorem shear_cost : Tube 2 0 d.shear :=
  ((h.F_cost _).act h.v_cost).drop_left

theorem bend_cost : Tube 4 0 d.bend :=
  ((h.F_cost _).act h.curvature_cost).drop_left

theorem jac_cost {u : DifferentialLayer.Vec w.Sym}
    {n f} (g : Tube n f u) (hf : A.GoodWeight w.box f) :
    Tube (n + 2) f (DifferentialLayer.jacobian d.cell.b u) := by
  intro i j
  have t k : Tube (n + 2) f (d.s.wave k j * w.daAngle k (u i)) :=
    (((h.wave_cost k).val j).mul ((h.angle_cost g hf k).val i)).drop_left.pad (by omega)
  change Tube (n + 2) f ((d.s.cell (Fin.last J)).b j (u i))
  rw [h.layout.grad]; exact (t _).add_same (t _)

end Valid

namespace Paid

variable [Separated p] {σ} (h : d.Paid σ)

private theorem entry {a : w.Sym} (g : (Gauge.norm _).B a (σ + Flight.earlyFee)) :
    Tube 1 (fix σ) a :=
  Tube.of_pocket (g.mono
    (show σ + Flight.earlyFee ≤ toll 1 + σ by
      rw [toll_one, add_comm]; gcongr; separate))

include h

theorem dF_cost (k) : Tube 1 (fix σ) (d.early.F k).1 :=
  fun i j => entry ((h.earlyOK.F_le k).1 i j)

theorem dv_cost : Tube 1 (fix σ) d.dv :=
  fun i => entry ((h.earlyOK.X_le _).1 i)

theorem dg_cost (k) : Tube 2 (fix σ) (Cell.linGram (d.b.F k) (d.early.F k)) :=
  ((h.dF_cost k).tr.mat (h.F_cost k)).drop_right.add_same
    ((h.F_cost k).tr.mat (h.dF_cost k)).drop_left

theorem mark_cost : Tube 3 (fix σ) d.mark :=
  ((h.dF_cost _).mat (h.F_cost _).adj).drop_right

end Paid

/-! ## Wave amplitudes on the active lines -/

section
variable {E : Type} [Norm E] {x : E} {a : ℝ}

omit [Scale] in
theorem pocket (h : ‖x‖ ≤ Studio.cost * exp a) : Pocket 1 a x := by
  rw [Pocket, toll_one, Real.exp_add]; exact h

theorem pocketPlus (h : ‖x‖ ≤ Studio.cost * exp a / ‖ShearAmplifier.gain‖) :
    Pocket 1 (a - Expo.gain) x := by
  rw [ShearAmplifier.gain, norm_cpowN, mul_div_assoc, ← Real.exp_sub] at h
  exact pocket h

omit [Scale] in
theorem pocketMinus (h : ‖x‖ ≤ Studio.cost / exp a) : Pocket 1 (-a) x := by
  rw [div_eq_mul_inv, ← Real.exp_neg] at h
  exact pocket h

end

namespace Valid

variable (h : d.Valid) {z : d.Run} (l : z.Live)
include h l

theorem pair :
    (d.duo z.q).Pair (d.film z.q) w.U w.start (d.log z.q) Studio.cost :=
  h.waves z.q ⟨z.base, l⟩

theorem pz : Pocket 1 (z.fee d.rise - Expo.gain) ((d.plusRay z.q).z z.t z.y) :=
  pocketPlus ((h.pair l).pz z.t z.time z.y)

theorem pf : Pocket 1 (z.fee d.rise - Expo.gain) ((d.plusRay z.q).f z.t z.y) :=
  pocketPlus ((h.pair l).pf z.t z.time z.y)

theorem pm : Pocket 1 (-Expo.gain) ((d.plusRay z.q).m z.y) := by
  have g := (h.pair l).pm z.y
  rw [ShearAmplifier.gain, norm_cpowN] at g; exact pocketMinus g

theorem pc : Pocket 1 0 ((d.plusRay z.q).clip z.t) :=
  Pocket.single ((h.pair l).pc z.t z.time)

theorem mz : Pocket 1 0 ((d.minusRay z.q).z z.t z.y) :=
  Pocket.single ((h.pair l).mz z.t z.time z.y)

theorem mv : Pocket 1 (-z.fee d.rise) ((d.minusRay z.q).z z.t z.y).1 :=
  pocketMinus ((h.pair l).mv z.t z.time z.y)

theorem mf : Pocket 1 (-z.fee d.rise) ((d.minusRay z.q).f z.t z.y) :=
  pocketMinus ((h.pair l).mf z.t z.time z.y)

theorem mm : Pocket 1 0 ((d.minusRay z.q).m z.y) :=
  Pocket.single ((h.pair l).mm z.y)

theorem plus_price : Pocket 1 0 (d.plus z.q) :=
  Pocket.single (h.prices _ ⟨z.base, l⟩).1

theorem left_price : Pocket 1 0 (d.left z.q) :=
  (h.plus_price l).complex

theorem minus_price : Pocket 1 0 (d.minus z.q * 2⁻¹) :=
  ((Pocket.single (h.prices _ ⟨z.base, l⟩).2.1).right Pocket.half :)

theorem right_price : Pocket 2 0 (d.right z.q) :=
  ((Pocket.single (h.pair l).amp).left (h.minus_price l).complex :)

omit l in
theorem cheap : z.fee d.rise - Expo.gain ≤ 0 :=
  sub_nonpos.mpr (h.log z).2

theorem writeZ_price : Pocket 3 0 (d.writeZ z.q z.t z.y) :=
  (((h.left_price l).smul_left ((h.pz l).mono h.cheap)).add
    ((h.right_price l).smul_left (h.mz l)) :)

theorem writeF_price : Pocket 3 0 (d.writeF z.q z.t z.y) :=
  (((h.left_price l).left ((h.pf l).mono h.cheap)).add
    ((h.right_price l).left ((h.mf l).mono (neg_nonpos.mpr (h.log z).1))) :)

theorem writeM_price : Pocket 3 0 (d.writeM z.q z.t z.y) :=
  have g : 0 ≤ Expo.gain := (p.B_pos _).le
  (((h.left_price l).left ((h.pm l).mono (neg_nonpos.mpr g))).add
    ((h.right_price l).left (h.mm l)) :)

omit l

theorem nominal_cost : Tube 3 0 (d.nominal w) :=
  Tube.notes h.layout.toOpen h.nominal.dark
    (fun z l => ⟨_, h.nominal.plays z, h.writeZ_price l⟩)

theorem filament_cost : Tube 3 0 d.filament :=
  Tube.active h.layout.toOpen h.nominal.darkContour
    (fun z l x => (h.writeF_price l).via ((h.nominal.contour z).bound x))

theorem launch_cost : Tube 3 0 (d.launch w) :=
  have a := h.writeM.single h.probe h.shows.m_off
  (Tube.active h.layout.toOpen a.dark (f := 0)
    (fun z l x => (h.writeM_price l).via ((h.writeM.note z (.one h.probe)).bound x))).single _

end Valid

namespace Paid

variable {σ} (h : d.Paid σ) {z : d.Run} (l : z.Live)
include h l

theorem actuator_price : Pocket 1 σ (d.actuator z.q) :=
  pocket ((h.prices _ ⟨z.base, l⟩).2.2.trans
    (mul_le_mul_of_nonneg_left h.budget (Real.exp_pos _).le))

theorem pulseM_price : Pocket 2 σ (d.pulseM z.q z.t z.y) :=
  ((Pocket.gain.mul ((h.actuator_price l).right Pocket.half)).complex.mul
    (h.pm l)).mono (by rw [add_comm Expo.gain, add_neg_cancel_right])

omit l

theorem pulse_cost : Tube 2 (fix σ) (d.pulse w) :=
  have a := h.pulseM.single h.probe h.pulse_off
  (Tube.active h.layout.toOpen a.dark (f := fix σ)
    (fun z l x => (h.pulseM_price l).via ((h.pulseM.note z (.one h.probe)).bound x))).single _

end Paid

/-! ## Calibration: how accurately can we predict the amplified wave?

Everything here is still before scaling to seed size, so we're charging one
(`writeZ_price` etc.) and gain really costs G. Actually the pilot/leading
response only costs rise, since it comes with the plus ray.

The key error is the difference in amplified coefficients. This is
where we use calibration; see `cal_price`. Since cheaper than a naive
bound by a gain's worth, we can actually use it to price the pilot
itself (see `level_half`): no need for an independent bound on
the full level formula, as we already have the bound for the amplified
coefficient of the correction.
-/

/-- Envelope at a weight, with tolls. -/
def envelope (n : ℕ) (r : ℝ) := exp (toll n + r)

section
omit [Scale]

theorem tick (n) (r) : Studio.cost * envelope n r = envelope (1 + n) r := by
  rw [envelope, envelope, toll_add, toll_one, add_assoc, Real.exp_add ticket]

theorem ticks (n) (r) : Studio.cost * envelope n r * envelope 1 0 = envelope (1 + (1 + n)) r := by
  have e : envelope 1 0 = Studio.cost := by rw [envelope, add_zero, toll_one]
  rw [tick, e, mul_comm, tick]

end

namespace Paid
variable [Separated p] {σ} (h : d.Paid σ)
include h

theorem test_price (z : d.Run) : Pocket 3 σ (d.test z.q z.t) :=
  h.marks z 0 ▸ h.mark_cost.readM z 0

theorem shift_price (z : d.Run) : Pocket 2 σ (d.shift z.q z.t z.y) := by
  have e : z.readM 0 d.changeG = d.shift z.q z.t z.y := z.path ..
  rw [← e]; exact (h.dg_cost _).readM z 0

variable {z : d.Run} (l : z.Live)
include l

theorem src_price : Pocket 5 σ (d.src z.q z.t z.y) :=
  ((h.shift_price z).act (h.writeZ_price l).fst).neg.mono (add_zero _).le

theorem correction_price :
    Pocket 6 σ (d.correction z.q).coeff ∧ Pocket 6 σ ((d.correction z.q).z z.t z.y) := by
  have b := (h.correction.works _ ⟨z.base, l⟩).bound (envelope 5 σ) (fun t ht y =>
    h.src_price (z := (z.rewind t ht).atY y) l)
  rw [tick] at b
  exact ⟨b.1, b.2 z.t z.time z.y⟩

theorem coeff_price : Pocket 6 σ (d.coeff z.q) :=
  ((h.correction_price l).1.add ((h.actuator_price l).right Pocket.half).complex :)

/-- Metric source calibration. Note we get this before making any
assumption about the size of the sensed coefficient. -/
theorem cal_price :
    Pocket 5 (σ - Expo.gain)
      (d.coeff z.q - ((d.level z.q * 2⁻¹ : 𝓡) : 𝓒)) := by
  let a := d.left z.q
  let b : 𝓒 := (d.minus z.q * 2⁻¹ : 𝓡)
  let W := Stroke.pair w.start d.stop (d.test z.q)
    ((d.film z.q).color (d.minusRay z.q))
  have e (t) (ht : t ∈ w.U) (y) :
      d.dG d.b z.q (d.test z.q) t y = d.shift z.q t y :=
    (h.shift_eq (z := (z.rewind t ht).atY y) l).symm
  have cal : ‖(d.correction z.q).coeff - b * W‖ ≤
      Studio.cost * envelope 3 σ * max ‖a‖ ‖b‖ / ‖ShearAmplifier.gain‖ := by
    apply h.correction.cal _ ⟨z.base, l⟩ a b
    · intro t ht y
      rw [e t ht]; rfl
    · exact fun t ht => h.test_price (z.rewind t ht)
    · intro t ht y
      rw [e t ht]
      exact (h.shift_price ((z.rewind t ht).atY y)).pad (n := 3)
  have k : max ‖a‖ ‖b‖ ≤ envelope 1 0 := max_le (h.left_price l) (h.minus_price l).complex
  have L : d.level z.q = d.actuator z.q + d.minus z.q * W := rfl
  have u : d.coeff z.q - ((d.level z.q * 2⁻¹ : 𝓡) : 𝓒)
      = (d.correction z.q).coeff - b * W := by
    rw [L, coeff, add_mul, map_add, mul_right_comm _ W, map_mul _ _ W]
    rw [add_comm (d.correction z.q).coeff, add_sub_add_left_eq_sub]
  rw [u, Pocket, ← add_sub_assoc, Real.exp_sub]
  rw [ShearAmplifier.gain, norm_cpowN] at cal
  refine cal.trans (div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left k
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans (ticks 3 σ).le

theorem level_half : Pocket 6 σ (d.level z.q * 2⁻¹) := by
  have down : σ - Expo.gain ≤ σ := sub_le_self _ (p.B_pos _).le
  have k := (h.coeff_price l).sub ((h.cal_price l).mono down)
  rw [sub_sub_cancel] at k
  have r := k.real
  rw [cre_ofReal] at r
  exact r

theorem tune_price : Pocket 6 (Expo.gain + σ) (d.tune z.q) :=
  (Pocket.gain.mul (h.level_half l) :)

theorem gap_price : Pocket 5 σ (ShearAmplifier.gain * d.coeff z.q - d.tune z.q) := by
  rw [tune, map_mul, ← mul_sub]
  exact (Pocket.gain.complex.mul (h.cal_price l)).mono (by rw [add_sub_cancel])

theorem error_price :
    Pocket 6 σ (d.back z.q z.t z.y - d.leadZ z.q z.t z.y) := by
  simp only [back, leadZ, Pi.add_apply, Pi.smul_apply, add_sub_assoc, ← sub_smul]
  exact (h.correction_price l).2.add_same
    ((h.gap_price l).smul_right ((h.pz l).mono h.cheap) :)

omit h l [Separated p] in
private theorem combine :
    Expo.gain + σ + (z.fee d.rise - Expo.gain) ≤ z.fee (d.loud σ) := by
  change _ ≤ σ + z.fee d.rise
  exact le_of_eq (by abel)

theorem leadZ_price :
    Pocket 7 (z.fee (d.loud σ)) (d.leadZ z.q z.t z.y) :=
  ((h.tune_price l).complex.smul (h.pz l)).mono combine

theorem leadF_price :
    Pocket 7 (z.fee (d.loud σ)) (d.leadF z.q z.t z.y) :=
  ((h.tune_price l).complex.mul (h.pf l)).mono combine

omit l

theorem lead_cost : Tube 7 (d.loud σ) d.lead :=
  Tube.notes h.layout.toOpen h.lead.dark
    (fun z l => ⟨_, h.lead.plays z, h.leadZ_price l⟩)

theorem thread_cost : Tube 7 (d.loud σ) d.thread :=
  Tube.active h.layout.toOpen h.lead.darkContour
    (fun z l x => (h.leadF_price l).via ((h.lead.contour z).bound x))

theorem error_cost : Tube 6 (fix σ) (d.recall - d.lead) := by
  refine Tube.notes h.layout.toOpen ?_ (fun z l => ⟨_, ?_, h.error_price l⟩)
  · exact ⟨fun i => (h.recall.dark.1 i).sub (h.lead.dark.1 i),
      h.recall.dark.2.sub h.lead.dark.2⟩
  · exact ⟨(h.recall.plays z).1.sub (h.lead.plays z).1,
      (h.recall.plays z).2.sub (h.lead.plays z).2⟩

end Paid

/-! ## Bounds in cell units -/

open FirstVariation

def seed (d : Reel w J) := fix (logSeed d.k)
def thin (d : Reel w J) (σ) := d.seed + fix σ
def high (d : Reel w J) (σ) := d.seed + d.loud σ

theorem thin_good {σ} : A.GoodWeight w.box (d.thin σ) :=
  A.GoodWeight.add .fix .fix

theorem tau_cost : Tube 0 d.seed (A.const d.tau : w.Sym) :=
  Tube.const (Pocket.powN _)

theorem halfVec {n f} {u : DifferentialLayer.Vec w.Sym} (h : Tube n f u) :
    Tube n f ((1 / 2 : ℚ) • u) :=
  fun i => (h.val i).half

namespace Valid
variable (h : d.Valid)
include h

theorem high_good {σ} : A.GoodWeight w.box (d.high σ) :=
  A.GoodWeight.add .fix (h.loud _)

theorem seedZ_cost : Tube 3 d.seed d.seedZ :=
  (tau_cost.smul h.nominal_cost).drop_right

theorem seedF_cost : Tube 3 d.seed d.seedF :=
  (tau_cost.mul h.filament_cost).drop_right

theorem cov_cost : Tube 3 d.seed d.setup.seed.cov :=
  (tau_cost.smul_vec h.launch_cost).drop_right

variable [Separated p]

theorem Q_cost : Tube 3 0 d.Q :=
  (Tube.id.add (h.jac_cost (h.v_cost.primitive .zero) .zero) :)

theorem bias_cost : Tube 3 0 d.bias :=
  (h.metric_cost.act h.v_cost).drop_left.add_same
    (Reel.halfVec (h.beta_cost.act (h.v_cost.primitive .zero)).drop_left)

theorem record_cost {n f Z} (a : Tube n f Z) (hf : A.GoodWeight w.box f) :
    Tube (n + 6) f (d.record Z) := by
  have v := a.vel.primitive hf
  have g := (h.Q_cost.act a.vel).drop_left.add_same
    ((h.jac_cost h.v_cost .zero).act v).drop_left
  have b := a.scalar.add (((h.Q_cost.act v).drop_left).dot h.bias_cost).drop_right
  rw [h.record]
  exact (g.pair b).pad (by omega)

theorem state_cost : Tube 9 d.seed d.setup.seed.state :=
  d.record_seed ▸ h.record_cost h.seedZ_cost .fix

theorem seedOK : SeedOK d.k d.setup.seed where
  X_le := h.state_cost.norm (by rw [add_comm]; gcongr; unfold toll; separate)
  m_le := h.cov_cost.norm (by rw [add_comm]; gcongr; unfold toll; separate)

end Valid

namespace Paid
variable {σ} (h : d.Paid σ)
include h

theorem launchPulse : Tube 2 (d.thin σ) d.setup.pulse :=
  (tau_cost.smul_vec h.pulse_cost :)

variable [Separated p]

theorem pilotZ_cost : Tube 7 (d.high σ) d.pilotZ :=
  (tau_cost.smul h.lead_cost :)

theorem pilotF_cost : Tube 7 (d.high σ) d.pilotF :=
  (tau_cost.mul h.thread_cost :)

theorem driveError : Tube 6 (d.thin σ) (d.driveZ - d.pilotZ) := by
  rw [driveZ, pilotZ, ← smul_sub]
  exact (tau_cost.smul h.error_cost :)

theorem dQ_cost : Tube 3 (fix σ) d.dQ :=
  h.jac_cost (h.dv_cost.primitive .fix) .fix

theorem dBias_cost : Tube 3 (fix σ) d.dBias :=
  (((h.dg_cost _).act h.v_cost).drop_right.add_same
    (h.metric_cost.act h.dv_cost).drop_left).add_same
      (Reel.halfVec (h.beta_cost.act (h.dv_cost.primitive .fix)).drop_left)

theorem kick_cost : Tube 9 (d.thin σ) (d.kick d.seedZ) :=
  have v := h.seedZ_cost.vel.primitive .fix
  have a := (h.dQ_cost.act h.seedZ_cost.vel).add_same
    ((h.jac_cost h.dv_cost .fix).act v)
  have b := ((h.dQ_cost.act v).swap.dot h.bias_cost).drop_right.add_same
    ((h.Q_cost.act v).drop_left.dot h.dBias_cost)
  (a.swap.pair b :)

theorem fast_lead : Tube 13 (d.high σ) d.fast.lead :=
  h.record_cost h.pilotZ_cost h.high_good

theorem fast_gap : Tube 12 (d.thin σ) (d.fast.X - d.fast.lead) := by
  simp only [fast, add_sub_assoc, ← d.record_sub]
  exact (h.kick_cost.add (h.record_cost h.driveError thin_good) :)

theorem fast_state : Tube 13 (d.high σ) d.fast.X := by
  have g : Tube 12 (d.high σ) (d.fast.X - d.fast.lead) :=
    h.fast_gap.lift fun _ _ =>
      add_le_add le_rfl (le_add_of_nonneg_right (h.range _ _).1)
  have b := g.add h.fast_lead
  rw [sub_add_cancel] at b
  exact b

omit h in
private theorem margin : toll 13 + (logSeed d.k + σ) ≤ logSeed d.k + (σ + fee) := by
  rw [add_comm, add_assoc]
  gcongr
  unfold toll; separate

theorem pulse_le : (Gauge.norm _).vec.B d.setup.pulse (logSeed d.k + (σ + fee)) :=
  h.launchPulse.pad.norm margin

theorem err_le :
    (Gauge.norm _).state.B (d.fast.X - d.fast.lead) (logSeed d.k + (σ + fee)) :=
  h.fast_gap.pad.norm margin

theorem X_le :
    (A.amp d.rise).state.B d.fast.X (logSeed d.k + (σ + fee)) :=
  h.fast_state.amp fun t x => by
    change toll 13 + (logSeed d.k + (σ + d.rise t x)) ≤ _
    rw [← add_assoc (logSeed _) σ, ← add_assoc]
    exact add_le_add margin le_rfl

end Paid
end Reel
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
