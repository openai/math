module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.View
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Screening.Synch
import OAI.Analysis.AsymptoticField.PlanarIsometry.Calculus
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.CircularChartInSharpNorm
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Regular
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull

/-!
# Building the stove

For the replay of the second winding **through** from preparation to
the split stage of Paper III:

* `issue`, `align`, `seat`: make a ticket with placement in split-body
  labels. `Issued` fixes its geometric parameters.
* `scene`: the **stove** — placement geometry in these split-body
  labels, with heated domain, moving harmonically. Agrees with pure
  second-winding placement in the hatted disk.

Leave some inputs free/for later here, e.g., stove depth schedule
(the replay clock). Used with the real playback in Step.

See also View; key definitions here:
* `model`: flat label to model room coordinates; thus,
  on importing the hatted disk with `hat`, agrees with
  `splitU` modulo circumference.
* `paint`: model label instantiated in space.
* `SplitAnchored`: second-winding track placement **including** the
  extra anchoring (from split depth). So for placement from
  split depth compose it with `paint`.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Showing

open Analysis.AsymptoticField Set LaunchLabels WindingPlacement Cadence BufferedCylinder LaunchDepth
open Ticket
open scoped FastCol FastVector Matrix Matrix.Norms.Elementwise

/-! ## Turn and stretch calculations -/

section
variable [Scale]

def turn (t : 𝓡) : AsymptoticMatrix 2 2 := Matrix.of fun i j => O2.rotate2 t (asymptoticUnitVec j) i

private lemma turn_mulVec (t) (x) : turn t *ᵥ x = O2.rotate2 t x := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, turn,
      O2.act2_apply, asymptoticUnitVec, sub_eq_add_neg]

private lemma turn_det (t) : (turn t).det = 1 := by
  simp [Matrix.det_fin_two, turn, O2.act2_apply, asymptoticUnitVec]
  rw [add_comm, ← sq, ← sq, O2.sin_sq_add_cos_sq]

private lemma turn_ortho (t) : (turn t)ᵀ * turn t = 1 := by
  ext i j
  change O2.rotate2 t (asymptoticUnitVec i) ⬝ᵥ O2.rotate2 t (asymptoticUnitVec j) = _
  rw [O2.dotProduct_act2]
  simp [asymptoticUnitVec, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma regular_turn : Regular turn := by
  unfold turn
  fun_prop

private lemma jet_turn {P : Set 𝓡} {f : 𝓡 → 𝓡} {z} (h : JetBound P f z 1) :
    JetBound P (turn ∘ f) z 1 := by
  unfold turn Function.comp
  refine .matrix_of (.pi zero_le_one fun i => .pi zero_le_one fun j => ?_)
  simpa only [asymptoticUnitVec, Pi.norm_single, norm_one] using (CJet.rotate2 h
    (.const (asymptoticUnitVec j)) le_rfl).apply i

private lemma det_hat [Ticket] {x : AsymptoticVector3}
    (hL : RegularAt L (x 2)) (hc : RegularAt c (x 2)) :
    (jacobianWithin univ hat x).det = (L (x 2)).det := by
  have step (v) :
      dirDerivWithin univ v hat x =
        mk3 (dirDerivWithin univ (v 2) L (x 2) *ᵥ hor x + L
          (x 2) *ᵥ hor v + dirDerivWithin univ (v 2) c (x 2)) (v 2) := by
    change dirDerivWithin _ _ (fun y : AsymptoticVector3 => mk3
      (cdVia L (y 2) *ᵥ hor y + cdVia c (y 2)) (y 2 + off)) _ = _
    chain_cd
    · exact hL
    · exact hc
    · rw [add_zero, cdVia]
  simp [Matrix.det_fin_three, Matrix.det_fin_two, jacobianWithin_apply,
    step, dirDerivWithin_zero_dir, asymptoticUnitVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]

variable [Ticket]

def model (x : AsymptoticVector3) : AsymptoticVector3 := mk3 (w⁻¹ • hor x) (per⁻¹ * x 2)

@[simp] lemma hor_model (x) : hor (model x) = w⁻¹ • hor x := hor_mk3 ..

@[simp] lemma axial_model (x) : model x 2 = per⁻¹ * x 2 := rfl

private lemma regular_model : Regular model := by unfold model; fun_prop

private lemma det_model (x) : (jacobianWithin univ model x).det = (w ^ 2 * per)⁻¹ := by
  have step (v) : dirDerivWithin univ v model x = model v := by
    unfold model
    chain_cd
    simp
  rw [mul_inv, ← inv_pow]
  simp [Matrix.det_fin_three, jacobianWithin_apply, step, model, asymptoticUnitVec, sq, mul_assoc]

private lemma same_model {x y} (hw : w ≠ 0) (hp : per ≠ 0) :
    Asymptotic.Wind.Same (model x) (model y) ↔ Ticket.Same x y := by
  have ext (x y : AsymptoticVector3) : x = y ↔ hor x = hor y ∧ x 2 = y 2 :=
    ⟨fun h => ⟨congrArg _ h, congrFun h _⟩, fun h => ext_hor h.1 h.2⟩
  rw [Asymptotic.Wind.Same, Ticket.Same, ← exists_and_left]
  apply exists_congr
  intro k
  rw [and_left_comm, ext, Asymptotic.Wind.hor_shift, Asymptotic.Wind.shift_z, hor_model, hor_model,
    axial_model, axial_model, smul_right_inj (inv_ne_zero hw)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  symm
  rw [eq_comm, ← mul_right_inj' (inv_ne_zero hp), mul_add, mul_comm k, inv_mul_cancel_left₀ hp]

private lemma model_small {x v} (h : ‖hor v‖ < ‖w‖) (k : ‖v 2‖ < ‖per‖) :
    ‖model (x + v) - model x‖ < 1 := by
  rw [norm_asymptoticVector3, max_lt_iff]
  simp [smul_add, mul_add, norm_smul]
  have good {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) : b⁻¹ * a < 1 := by
    rw [inv_mul_eq_div, div_lt_one (ha.trans_lt hb)]; exact hb
  exact ⟨good (norm_nonneg _) h, good (norm_nonneg _) k⟩

end

/-! ## Printing tickets in split-body labels -/

section

open Address

variable [Scale] [Address] [Day] [Act] [Cabinet]

/-- Ticket data from split winding, offset rebased modulo its period. -/
class Issued [Ticket] : Prop where
  turn : Ticket.L = Showing.turn ∘ theta
  c : Ticket.c = fun z => w • hor (splitU (mk3 0 z))
  per : Ticket.per = splitK⁻¹
  w : Ticket.w = splitA⁻¹
  off_mem : Ticket.off ∈ Icc 0 Ticket.per
  off : (Ticket.off - f0) * splitK ∈ cInt

section
variable [Ticket] [Issued]

lemma align : Ticket.Align :=
  ⟨by rw [Issued.turn]; exact fun z => turn_mulVec _⟩

private lemma L_ortho (z) : (L z)ᵀ * L z = 1 := by rw [Issued.turn]; exact turn_ortho _

private lemma L_det (z) : (L z).det = 1 := by rw [Issued.turn]; exact turn_det _

end

variable [p : Params] [Hall] [Encore] [Ready₂]

lemma issue (W : RepresentativeSequence ℝ) : ∃ (_ : Ticket), Issued ∧ raw = W := by
  obtain ⟨o, mem, z⟩ := exists_period_lift (inv_pos.mpr Ready₂.split_pos) f0
  let t : Ticket :=
    ⟨turn ∘ theta, fun z => splitA⁻¹ • hor (splitU (mk3 0 z)), o, splitK⁻¹, splitA⁻¹, W⟩
  refine ⟨t, ⟨rfl, rfl, rfl, rfl, mem, ?_⟩, rfl⟩
  rw [div_inv_eq_mul] at z
  change (o - f0) * splitK ∈ cInt
  rw [← neg_sub, neg_mul]
  exact cInt.neg_mem z

variable [Ticket] [Issued]

private lemma w_pos : 0 < w := by rw [Issued.w]; exact inv_pos.mpr Ready₂.split_print.a_pos
private lemma per_pos : 0 < per := by rw [Issued.per]; exact inv_pos.mpr Ready₂.split_pos

private lemma w_norm : ‖w‖ = Real.exp (p.B 800 / 2) := by
  rw [Issued.w, norm_inv, Ready₂.split_print.a_norm, inv_inv, splitDepth, Cadence.delta]
  congr 1; ring

private lemma per_norm : ‖per‖ = Real.exp (-p.B 800) := by
  rw [Issued.per, norm_inv, Ready₂.split_print.k_norm, splitDepth, sq, ← Real.exp_add,
    Real.exp_neg, Cadence.delta]
  congr 2; ring

private lemma dir {z j} (h : phase z ∈ halo j) (x) :
    L z *ᵥ x = O2.rotate2 (fixed (beta j)) x := by rw [align.theta, Ready₂.theta_left h]

private lemma L_regular :
    Regular L := by rw [Issued.turn]; exact regular_turn.after Ready₂.theta_regular

private lemma c_reg : RegularOn c Address.axial := by
  rw [Issued.c]
  exact (RegularOn.const _).smul
    ((Ready₂.split_print.reg.comp (RegOn.mk3 (.const _) .id) (fun _ hz => hz)).clm hor)

private lemma L_jet (z) : JetBound {v | ‖v‖ ≤ ‖per‖} L z 1 := by
  have h : ‖(63 : 𝓡)‖ = 1 := by simp
  rw [Issued.turn, Issued.per, norm_inv, splitK, norm_mul, h, one_mul]
  exact jet_turn (Ready₂.theta_jet z)

private lemma c_jet {z} (hz : z ∈ Address.axial) : JetBound {v | ‖v‖ ≤ ‖per‖} c z ‖w‖ := by
  have h : PositiveOrderJetBound {v | ‖v‖ ≤ ‖per‖}
    (mk3 0) z (window splitDepth (splitDepth ^ 2)⁻¹) := by
    let l := pair3.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝓡 AsymptoticVector2 𝓡)
    refine (PositiveOrderJetBound.refl _ ?_).clm l ?_
    · simp
    · intro x hx
      exact ⟨show ‖hor (mk3 0 x)‖ ≤ splitDepth by simp [splitDepth, Real.exp_nonneg],
        (show ‖x‖ ≤ ‖per‖ from hx).trans_eq
          (by rw [Issued.per, norm_inv, Ready₂.split_print.k_norm])⟩
  rw [Issued.c, ← mul_one ‖w‖]
  exact (JetBound.const _).smul
    ((Ready₂.split_print.jet hz).comp h)

variable [AddressOK] {x y : AsymptoticVector3}
open Filter

private lemma reg : RegularOn hat disk :=
  let t : RegularOn (fun x => x 2) disk := RegularOn.id.apply 2
  RegOn.mk3 (((L_regular.after t).mulVec (RegularOn.id.clm hor)).add
    (c_reg.comp t (fun _ => AddressOK.axis))) (t.add (.const _))

private lemma det (hx : x ∈ disk) : (jacobianWithin univ hat x).det = 1 := by
  rw [det_hat (L_jet _).reg (c_jet (AddressOK.axis hx)).reg, L_det]

private lemma hor_eq (hx : x ∈ disk) : hor (hat x) = w • hor (splitU x) := by
  have h := Ready₂.split_print.horizontal hx (AddressOK.axis hx) rfl
  rw [hor_mk3, sub_zero] at h
  rw [hor_hat, align.theta, Issued.c, sub_eq_iff_eq_add.mp h, smul_add,
    Issued.w, inv_smul_smul₀ Ready₂.split_print.a_pos.ne']

private lemma model_hat (hx : x ∈ disk) :
    model (hat x) = Asymptotic.Wind.shift ((off - f0) * splitK) (splitU x) := by
  apply ext_hor
  · rw [hor_model, hor_eq hx, inv_smul_smul₀ w_pos.ne', Asymptotic.Wind.hor_shift]
  · rw [axial_model, axial_hat, Asymptotic.Wind.shift_z, Ready₂.split_print.axial hx,
      Issued.per, inv_inv]
    ring

private lemma trace (hx : x ∈ disk) : Asymptotic.Wind.Same (splitU x) (model (hat x)) :=
  ⟨_, Issued.off, (model_hat hx).symm⟩

private lemma inj (hx : x ∈ disk) (hy : y ∈ disk) (h : Same (hat x) (hat y)) : x = y :=
  Ready₂.split_print.inj hx hy <| (trace hx).trans
    (((same_model w_pos.ne' per_pos.ne').mpr h).trans (trace hy).symm)

-- Compare Jacobians on the hatted disk (agreement up to constant shift).
private lemma volume : w ^ 2 * per = afterSplit ^ 3 := by
  have nh := AddressOK.region.isOpen.mem_nhds AddressOK.zero
  have e : jacobianWithin univ (model ∘ hat) 0 = jacobianWithin univ splitU 0 := by
    have E : model ∘ hat =ᶠ[nhds 0] fun x => Asymptotic.Wind.shift
      ((off - f0) * splitK) (splitU x) := by
      filter_upwards [nh] using fun _ => model_hat
    rw [jacobianWithin_congr E]
    exact jacobianWithin_add_const ..
  apply_fun Matrix.det at e
  rw [det_jacobianWithin_comp_right (regular_model.regAt univ_mem).diff (det AddressOK.zero),
    det_model] at e
  have h := Ready₂.split_det AddressOK.zero
  rwa [← e, ← div_eq_mul_inv, div_eq_one_iff_eq (mul_pos (sq_pos_of_pos w_pos) per_pos).ne',
    eq_comm] at h

private lemma position {b : Bool} (hx : x ∈ disk)
    (hz : splitU x - Asymptotic.Wind.desk b ∈ Asymptotic.Wind.strip 0.4) :
    |hat x 0 - Asymptotic.Wind.desk b 0 * w| ≤ 0.41 * w ∧ |hat x 1| ≤ 0.41 * w := by
  have h (t d : 𝓡) (ht : |t - d| ≤ 0.4) : |w * t - d * w| ≤ 0.41 * w := by
    rw [mul_comm w, ← sub_mul, abs_mul, abs_of_pos w_pos]
    exact mul_le_mul_of_nonneg_right (ht.trans (by norm_num)) w_pos.le
  rw [show hat x 0 = _ from congrFun (hor_eq hx) 0,
    show hat x 1 = _ from congrFun (hor_eq hx) 1]
  refine ⟨h _ _ hz.1, ?_⟩
  have ez : Asymptotic.Wind.desk b 1 = 0 := by cases b <;> rfl
  simpa only [ez, zero_mul, sub_zero] using! h _ _ hz.2

end

/-! ## Casting in real flat labels -/

section

open Premiere Screening

open VortexWinding

private lemma room (F : Flat) (hw : 0 < F.w) (b : Bool) (x : R3) :
    x ∈ F.room b ↔ |x 0 - Twin.location b 0 * F.w| ≤ F.w ∧ |x 1| ≤ F.w := by
  have e (d t : ℝ) : |F.w⁻¹ * t - d| ≤ 1 ↔ |t - d * F.w| ≤ F.w := by
    rw [← mul_le_mul_iff_left₀ hw, one_mul]
    rw [show ∀ a : ℝ, |a| * F.w = |a * F.w| from fun a => by rw [abs_mul, abs_of_pos hw]]
    rw [sub_mul, mul_comm _ t, mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
  have y : Twin.location b 1 = 0 := by cases b <;> rfl
  change |F.w⁻¹ * x 0 - Twin.location b 0| ≤ 1 ∧ |F.w⁻¹ * x 1 - Twin.location b 1| ≤ 1 ↔ _
  rw [e, e, y, zero_mul, sub_zero]

variable [Scale] [Params] [Address] [Day] [Hall] [Encore] [Act] [Cabinet]
variable [Ticket] [Issued] [AddressOK] [Ready₂]
variable [Roster] [PlanOK] [LaunchDepth.Screening] [Dubbing]

omit [Address] [Ticket] [Issued] [AddressOK] [Ready₂] in
private lemma base_represents : Represents
    (fun i => (n i).T.r) (csqrt splitK) := by
  have h := Dubbing.R0
  rw [PlanOK.cast, show (casting.degree : 𝓡) = 63 from rfl] at h
  exact h

omit [AddressOK] in
private lemma period_represents : Represents (fun i => (n i).T.per) per := by
  have h := base_represents.pow 2
  rw [sq_csqrt Ready₂.split_pos.le] at h
  rw [Issued.per]
  exact h.inv Ready₂.split_pos.ne'

private lemma width_represents : Represents (fun i => (n i).T.w) w := by
  have hd : 0 < afterSplit :=
    (show Odd 3 from ⟨1, rfl⟩).pow_pos_iff.mp (volume ▸ mul_pos (pow_pos w_pos _) per_pos)
  have e : csqrt splitK * csqrt (afterSplit ^ 3) = w := by
    rw [← sq_eq_sq₀ (mul_nonneg (csqrt_nonneg _) (csqrt_nonneg _)) w_pos.le, mul_pow,
      sq_csqrt Ready₂.split_pos.le, sq_csqrt (pow_pos hd _).le, ← volume, Issued.per,
      mul_left_comm, mul_inv_cancel₀ Ready₂.split_pos.ne', mul_one]
  rw [← e]
  refine base_represents.mul
    (show Represents (fun i => (n i).T.d ^ (1.5 : ℝ)) _ from ?_)
  refine (Dubbing.d0.pow 3).csqrt.congr ?_
  filter_upwards [Represents.zero.lt Dubbing.d0 hd] with i hi
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hi.le]
  norm_num; rfl

lemma seat [Premiere] [Cache] [LayerGeneration.Premiere.OK]
    (W : raw = fun i => (n i).T.w) : Seat where
  w_pos := w_pos
  per_pos := per_pos
  w_norm := w_norm
  per_norm := per_norm
  off_mem := Issued.off_mem
  w_represents := W.symm ▸ width_represents
  per_represents := period_represents.congr
    (LayerGeneration.Premiere.OK.relates.mono fun _ h => h.per.symm)
  A := by
    rw [W]
    filter_upwards [LayerGeneration.Premiere.OK.relates,
      Represents.zero.lt width_represents w_pos] with i h hi
    rw [h.A]
    ext x
    rw [room _ hi, show Twin.location false 0 = 0 from rfl, zero_mul, sub_zero]
    rfl
  B := by
    rw [W]
    filter_upwards [LayerGeneration.Premiere.OK.relates,
      Represents.zero.lt width_represents w_pos] with i h hi
    rw [h.B]
    exact Set.ext (room _ hi true)
  ortho := L_ortho
  det := L_det
  dir := dir
  L_regular := L_regular
  c_reg := c_reg
  L_jet := L_jet
  c_jet := c_jet
  reg := reg
  jac := det
  inj := inj
  A_pos := by
    intro x hx hz
    simpa [Asymptotic.Wind.desk] using Showing.position hx (Ready₂.split_rooms false ⟨hx, hz⟩)
  B_pos := fun hx hz => Showing.position (b := true) hx (Ready₂.split_rooms true ⟨hx, hz⟩)
  quiet := fun hx hz => Showing.position (b := true) hx (Ready₂.split_to_right hx hz)

lemma model_rep {X x} (h : VRep X x) :
    VRep (fun i => (n i).T.model (X i)) (model x) := by
  have w := width_represents.inv w_pos.ne'
  have k := period_represents.inv per_pos.ne'
  simp only [Flat.per, inv_inv] at k
  intro j
  fin_cases j
  · exact w.mul (h.comp 0)
  · exact w.mul (h.comp 1)
  · exact k.mul (h.comp 2)

end

/-! ## Stove and tether -/

section

open Asymptotic.Wind Filter Function ChamberPackets.Entry

variable [Scale] [Ticket] [Cabinet]

def heat := Cabinet.kit.w.warm ∘ model
def stoveDom := {x | 0.5 < heat x}
def innerDom := {x | 0.995 < heat x}

private lemma inner_subset : innerDom ⊆ stoveDom :=
  fun _ hx => lt_trans (by norm_num : (0.5 : 𝓡) < 0.995) hx

variable {x y : AsymptoticVector3}

section
variable [Roster] [Stocked]

private lemma open_dom : IsOpen stoveDom :=
  isOpen_lt continuous_const
    (continuousOn_univ.mp (Stocked.valid.ward.warm_regular.after regular_model).continuousOn)

lemma rim_dom (hx : x ∈ stoveDom) : model x ∈ rim :=
  Stocked.valid.ward.rim (lt_trans (by norm_num : (0 : 𝓡) < 0.5) hx)

private lemma heat_eq (h : Asymptotic.Wind.Same (model x) (model y)) : heat y = heat x :=
  Stocked.valid.ward.warm_repeats.on_same h.symm

end

variable [Params] [Day] [Hall] [Encore] [Act]

def paint (x) := afterSplit • ring (model x)

/-- Fit the extra anchoring to the second winding and play from split. -/
structure SplitAnchored (P : Play) : Prop where
  good : ∃ L, P.Good encoreW 1 t2.width L univ
  f (t x) : P.f t x = t2.whole.f t (Encore.deck.anchor afterSplit 0 (zeros Act.extra') x)
  cmd : P.cmd = t2.whole.cmd

variable {P : Play}

/-- Placement geometry for a replay; parametric in depth schedule. -/
def stove (P : Play) (R : 𝓡 → 𝓡) : Stove where
  s := t2.launch
  f := t2.gate nodeF
  R := R
  D := stoveDom
  A := innerDom
  T t := P.f t ∘ paint
  zone _ := {x | ‖x‖ ≤ 1}
  H t := VJet.ceval (t2.whole.cmd t)

omit [Cabinet] [Params] in
private lemma regular : Regular paint :=
  (RegularOn.const _).smul (ring_regular.after regular_model)

section
variable [GridOK]

omit [Cabinet] in
private lemma size_paint (x) : ‖paint x‖ ≤ 1 := by
  rw [paint, norm_smul, GridOK.norm_after, one_mul]
  exact (ring_jet _).bound [] (by simp)

omit [Cabinet] [Ticket] in
lemma split_anchored : ∃ P, SplitAnchored P := by
  have f (Q : Play) (e i t x) : (Q.pre e i).f t x = Q.f t (e x) := rfl
  have cmd (Q : Play) (e i) : (Q.pre e i).cmd = Q.cmd := rfl
  obtain ⟨_, h⟩ := GridOK.timed₂.setup.frame.deck.twin
  have g := h.warp GridOK.fits_extra'.zeros
  have pre := (g.rehearse GridOK.norm_after (-0)).asPrefix
  exact ⟨_, ⟨_, GridOK.timed₂.laws.whole.pre pre⟩, f _ _ _, cmd _ _ _⟩

lemma stove_ok [Roster] [Stocked] (R) : (stove P R).OK :=
  ⟨GridOK.timed₂.laws.launch_lt GridOK.f.lt.le, open_dom, inner_subset⟩
end

variable [Address] [AddressOK] [Ready₂] [Issued]

private lemma position_play [Routes] (p : SplitAnchored P) (R t) (hx : x ∈ Address.disk) :
    (stove P R).T t (hat x) = S₂ 0 t x := by
  rw [S₂, Ready₂.root hx, Routes.routes₂.play_zero]
  change P.f t (paint _) = _
  rw [paint, ← ring_repeats.on_same (trace hx), p.f]

variable [Roster] [Stocked]

private lemma warm {v} (hx : x ∈ Address.disk) (h : ‖hor v‖ < ‖w‖) (k : ‖v 2‖ < ‖per‖) :
    hat x + v ∈ innerDom := by
  have H := Stocked.valid.ward
  have z : Cabinet.kit.w.warm (model (hat x)) = 1 := by
    rw [← H.warm_repeats.on_same (trace hx)]
    exact (Ready₂.split_heart hx).1
  change 0.995 < Cabinet.kit.w.warm (model (hat x + v))
  rw [← sub_lt_sub_iff_left (1 : 𝓡)]
  refine col_lt (by norm_num) ?_
  rw [show 1 - (0.995 : 𝓡) = 1 / 200 by norm_num, norm_div]
  conv_rhs => simp
  conv_lhs => rw [norm_sub_rev, ← z]
  exact (H.warm_regular.lip_unit isOpen_univ (fun _ _ => trivial)
    (fun _ _ => H.warm_jet _)).trans_lt (by rw [mul_one]; exact model_small h k)

private lemma det_paint (hx : x ∈ stoveDom) : (jacobianWithin univ paint x).det = 1 := by
  have e := det_jacobianWithin_smul_left (ring ∘ model) afterSplit x
  rw [det_jacobianWithin_comp_left (ring_det (rim_dom hx)) (regular_model.regAt univ_mem).diff,
    det_model, ← volume] at e
  refine e.trans ?_
  exact mul_inv_cancel₀ (mul_pos (pow_pos w_pos _) per_pos).ne'

-- Factor these fields to avoid expensive unfolding during elaboration.
private lemma temper {P : Play} {W ε T L} (g : P.Good W ε T L univ) :
    RegularOn (uncurry (fun t => P.f t ∘ paint)) (univ ×ˢ stoveDom) ∧
    ∀ t x, x ∈ stoveDom → (jacobianWithin univ (P.f t ∘ paint) x).det = 1 :=
  ⟨g.regular_f.after (.prod (.fst .id) (regular.after (.snd .id))),
   fun t _ hx => det_jacobianWithin_comp_one ((g.atAll t).det _) (det_paint hx)⟩

variable [GridOK] [Routes]

lemma scene (p : SplitAnchored P) (R : 𝓡 → 𝓡) (clock : ∀ t ∈ (stove P R).I,
    ‖R t‖ ≤ R₂ (Track.site t2 0 t) * Act.loom.turns ∧
    R₂ (Track.site t2 0 t) ≤ ‖R t‖ * Act.loom.turns) :
    let _ : View := ⟨stove P R⟩
    View.Scene := by
  intro _
  obtain ⟨_, g⟩ := p.good
  have in_pts (x) : ‖paint x‖ ≤ encoreW := (size_paint _).trans g.workspace
  exact {
    stove := stove_ok _
    s := rfl
    f := rfl
    H := fun _ => rfl
    zone := fun _ => rfl
    clock := fun {_} ht => clock _ ht
    warm := warm
    periodic := by
      intro x y hx h; change 0.5 < heat y
      rwa [heat_eq ((same_model w_pos.ne' per_pos.ne').mpr h)]
    eq_iff := by
      intro x y hx hy t
      change P.f t (paint x) = P.f t (paint y) ↔ _
      rw [(g.atAll t).left.injective.eq_iff, paint, paint, smul_right_inj GridOK.pos_after.ne',
        ring_eq (rim_dom hx) (rim_dom hy), same_model w_pos.ne' per_pos.ne']
    reg := (temper g).1
    size := by
      intro t x hx
      exact (le_max_right _ _).trans (((g.atAll t).norm (paint x)).trans
        (max_eq_left (size_paint _))).le
    det := fun t {x} => (temper g).2 t x
    ode := by
      intro t x _
      have h := (g.atAll t).ode (in_pts x)
      rw [p.cmd] at h
      exact h
    pose := fun t {_} hx => position_play p R t hx
  }

end
end VorticityPreparation.LayerGeneration.Showing

end

end OAI.MathematicalPhysics.NavierStokes
