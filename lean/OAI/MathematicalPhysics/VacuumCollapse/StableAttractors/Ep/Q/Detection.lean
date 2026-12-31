module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Comparison
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCurtain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthPullFormula
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-!
# Detection

Decode a tiny physical signal from readings of actual waves.

* `Antenna`: Lorenz and pure-gauge algebra at a detector; bounded
  inversion via the soft rank test.
* `receiver`: the antenna actually used, from end geometry.
* `detect_signal`: improve the physical component of a traveling
  profile at the center. For this we need rough bounds even on
  gauge modes, but we won't have to improve those.

Then conclude with `Ticket.read` and `dark_ok` (the sharp contract).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price

open Set PS Packet ER Fifth
open Line.Flight.Casting (Re jacPull)
open scoped Matrix.Norms.Elementwise
open scoped Accelerate EstAuto MatrixEst MatrixEntries Auto

attribute [-instance] instTopologicalSpaceMatrix

variable {m n d : ℝ}

/-! ## Polarization at a detector

A local calculation: the two eikonal readings on a Lorenz
polarization determine the physical part. We use the rank test
with inputs that are TT in the detector frame. For the sensor
interpretation see `detect_signal` below.
-/

namespace Antenna

open Complex (I)

variable {ι μ : Type}

def emb : (ι → ℝ) →L[ℝ] Vec ι :=
  .piMap fun _ => Complex.ofRealCLM

lemma emb_apply (x : ι → ℝ) (i) : emb x i = (x i : ℂ) := rfl

lemma mulVec_emb [Fintype μ] (A : Matrix ι μ ℝ) (x : μ → ℝ) :
    (cx A).mulVec (emb x) = emb (A.mulVec x) :=
  funext fun i => (Complex.ofRealHom.map_mulVec A x i).symm

lemma unpacked (x : Vec ι) :
    emb (fun i => (x i).re) + I • emb (fun i => (x i).im) = x := by
  ext i : 1
  change ((x i).re : ℂ) + I * (x i).im = _
  rw [mul_comm, Complex.re_add_im]

lemma pull_emb (A : Mat 4) (x : Ten ℝ) :
    pullSymℂ A (emb x) = emb (pullSym A x) := by
  funext i
  rw [emb_apply]
  apply Complex.ext
  · rw [pullSymℂ_re]; rfl
  · rw [pullSymℂ_im]
    change pullSym A 0 i = 0
    rw [map_zero]
    rfl

lemma pull_real (A : Mat 4) (x : Ten ℂ) :
    Re (pullSymℂ A x) = pullSym A (Re x) :=
  Line.Flight.Casting.Re_jac A x

/-! ### Why the rank test survives the frame change -/

lemma gauge (A : Mat 4) (g : Ten ℝ) (k x : X 4) (i j : Fin 4) :
    unpack (pullSym A (Raw.symJ g k x)) i j =
      A.tp.mv k i * A.tp.mv (Raw.mv g x) j + A.tp.mv k j * A.tp.mv (Raw.mv g x) i := by
  rw [Raw.symJ, map_smul, pullSym_symMul, Raw.symMul, unpack_smul]
  simp only [Pi.smul_apply, unpack_pack, smul_eq_mul]
  norm_num [half]
  ring

def testTensor (j : Bool) : Ten ℝ :=
  if j then (Pi.single s(1, 2) 1) else (Pi.single s(1, 1) 1 - Pi.single s(2, 2) 1)

lemma test_emb (j : Bool) : emb (testTensor j) = Soft.basis j := by
  cases j <;> ext : 1 <;>
    simp [testTensor, Soft.basis, emb_apply, Pi.single_apply, apply_ite Complex.ofReal]

lemma test_pole {u : Ten ℝ} (hu : unpack u = mink 3) (j : Bool) :
    Raw.symC u Soft.pole (testTensor j) = 0 := by
  have ht : Raw.tr u (testTensor j) = 0 := by
    simp only [Raw.tr, hu, mink, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    cases j <;> simp [Fin.sum_univ_four, testTensor, unpack, Pi.single_apply]
  rw [Raw.symC, ht, mul_zero, zero_smul, sub_zero]
  funext i
  simp only [Raw.mv, hu, mink, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases j <;> simp [Fin.sum_univ_four, Soft.pole, testTensor, unpack, Pi.single_apply]

/-- Local detector model: branch frame, change of coordinates, rays for the soft factor.
`A` changes print tangent components to detector components. We store detector
rays by row (Bool); stack readings as a `Pol` vector (0 = false, 1 = true). -/
structure Head where
  G : Glass
  z : Z4
  A : Mat 4
  rays : Bool → Fin 4 → X 4

namespace Head
variable (a : Head)

structure Valid : Prop where
  glass : a.G.Good a.z
  det : a.A.det ≠ 0
  metric : (mink 3).pull a.A = unpack (a.G.g a.z.1)
  cov : ∃ k : ℝ, a.G.cov a.z = k • a.A.tp.mv Soft.pole
  balance (j) : a.rays j 0 + a.rays j 1 = a.rays j 2 + a.rays j 3
  good : Soft.Good a.rays

/-- Two readings on a polarization in detector coordinates. -/
def readout : Ten ℂ →ₗ[ℂ] Pol :=
  LinearMap.pi fun j => {
    toFun := Soft.row Soft.pole (a.rays (decide (j = 1)))
    map_add' := Soft.row_add _ _
    map_smul' := Soft.row_smul _ _ }

/-- Antenna response on all three glass components together. -/
def response : BV →ₗ[ℂ] Pol :=
  a.readout.comp ((jacPull a.A.inv).toLinearMap.comp (cx (a.G.merge a.z)).mulVecLin)

lemma response_apply (w) : a.response w =
    a.readout (pullSymℂ a.A.inv ((cx (a.G.merge a.z)).mulVec w)) := rfl

/-- Response on the physical components. A square matrix. -/
def M : Pol →ₗ[ℂ] Pol :=
  a.response.comp (col .y).toLinearMap

/-- Standard detector polarizations, split into glass components. -/
def test (j : Bool) : BV :=
  emb ((a.G.split a.z).mulVec (pullSym a.A (testTensor j)))

def echo (j : Bool) : Pol :=
  a.readout (Soft.basis j)

/-- Right inverse candidate for `M`, using the two calibrated test signals. -/
def decode (y : Pol) : Pol :=
  (Soft.det Soft.pole a.rays)⁻¹ • (
    (a.echo true 1 * y 0 - a.echo true 0 * y 1) • row .y (a.test false) +
    (a.echo false 0 * y 1 - a.echo false 1 * y 0) • row .y (a.test true))

namespace Valid
variable {a} (ha : Valid a)
include ha

lemma constrained (j : Bool) : row .c (a.test j) = 0 := by
  have hu : unpack (pullSym a.A.tp (a.G.inv a.z.1)) = mink 3 := by
    rw [Glass.inv, unpack_pullSym, invTen_unpack, ← ha.metric, Mat.inv_pull, mink_inv, Mat.tp_inv]
    exact Mat.inv_pull_cancel _ (by simpa using ha.det)
  obtain ⟨k, hk⟩ := ha.cov
  funext i
  rw [row_apply, test, emb_apply, Glass.split_mulVec]
  suffices a.G.components a.z (pullSym a.A (testTensor j)) ∘ BIndex.c = 0 from
    Complex.ofReal_eq_zero.mpr (congrFun this i)
  rw [Glass.components_c, hk, Glass.symC_dil, symC_pullSym, test_pole hu]
  simp

lemma calibration (k : Bool) :
    a.response (a.test k) = a.readout (Soft.basis k) := by
  rw [test, response_apply, mulVec_emb, Matrix.mulVec_mulVec, ha.glass.merge_split,
    Matrix.one_mulVec, pull_emb, pullSym_inv ha.det, test_emb]

lemma gauge_merge (w : X 4) :
    ∃ v, (cx (a.G.merge a.z)).mulVec (col .x (emb w)) =
      emb (Raw.symJ (a.G.g a.z.1) (a.G.cov a.z) v) := by
  refine ⟨(Glass.n a.z)⁻¹ • w, ?_⟩
  have hc : col .x (emb w) = emb (BIndex.build 0 0 w) := by
    funext i
    rcases i with i | i | i <;> simp [emb_apply, col_apply, BIndex.build, BIndex.x]
  have he := ha.glass.split_symJ ((Glass.n a.z)⁻¹ • w)
  rw [smul_inv_smul₀ ha.glass.cone.ne'] at he
  rw [hc, mulVec_emb, ← he, Matrix.mulVec_mulVec, ha.glass.merge_split, Matrix.one_mulVec]

lemma gauge_off (w : X 4) : a.response (col .x (emb w)) = 0 := by
  obtain ⟨v, hv⟩ := ha.gauge_merge w
  obtain ⟨k, hk⟩ := ha.cov
  let r := a.A.inv.tp.mv (Raw.mv (a.G.g a.z.1) v)
  rw [response_apply, hv, pull_emb]
  funext b
  apply Soft.row_gauge (ha.balance _) (ha.good.1 _) (emb (k • r))
  intro i j
  change (↑(unpack (pullSym a.A.inv _) i j) : ℂ) = _
  have he : a.A.inv.tp.mv (a.G.cov a.z) = k • Soft.pole := by
    rw [hk, Mat.tp_inv, Mat.mv_smul, Mat.inv_mv_mv (by simpa using ha.det)]
  rw [gauge, he]
  simp only [emb_apply, Pi.smul_apply, smul_eq_mul, r]
  push_cast
  ring

/-- Pure gauge is muted. -/
lemma mute (w : Vec (Fin 4)) : a.response (col .x w) = 0 := by
  rw [← unpacked w, map_add, map_smul, map_add, map_smul, ha.gauge_off, ha.gauge_off]
  simp

lemma project (w : BV) :
    a.M (row .y w) = a.response w - a.response (col .c (row .c w)) := by
  conv => rhs; lhs; rw [← split_vector w, map_add, map_add, ha.mute]
  rw [add_zero, add_sub_cancel_left]
  rfl

/-- Thus the physical projections of the tests already give the full readings. -/
lemma rank (j : Bool) : a.M (row .y (a.test j)) = a.echo j := by
  rw [ha.project, ha.constrained, map_zero, map_zero, sub_zero, ha.calibration]
  rfl

lemma right_inv (y : Pol) : a.M (a.decode y) = y := by
  have hd : Soft.det Soft.pole a.rays =
      a.echo false 0 * a.echo true 1 - a.echo true 0 * a.echo false 1 := rfl
  funext i
  simp only [decode, map_smul, map_add, Pi.smul_apply, Pi.add_apply, ha.rank, smul_eq_mul]
  rw [inv_mul_eq_iff_eq_mul₀ ha.good.2, hd]
  fin_cases i <;> norm_num <;> ring

lemma inversion (w : BV) :
    row .y w = a.decode (a.response w - a.response (col .c (row .c w))) := by
  have hi : Function.Injective a.M :=
    LinearMap.injective_iff_surjective.mpr (fun y => ⟨_, ha.right_inv y⟩)
  exact hi ((ha.project w).trans (ha.right_inv _).symm)

end Valid
end Head

/-! ### Estimates -/

lemma pull_sym {A : ℋ (X 4 → Mat 4)} {u : ℋ (X 4 → Ten ℂ)} {x : ℋ (X 4)}
    (ha : K.Sym d 0 A x) (hu : K.Sym d m u x) :
    K.Sym d m (fun x => pullSymℂ (A x) (u x)) x := by
  estonly [curtain ha, hu]

lemma pull_complex_bd {A : ℋ (Mat 4)} {u : ℋ (Ten ℂ)} (ha : K.Bd 0 A) (hu : K.Bd m u) :
    K.Bd m (pullSymℂ A u) :=
  (pull_sym (x := 0) (d := 0) (.kconst ha) (.kconst hu)).kval

namespace Head

structure Bounded (a : ℋ Head) : Prop where
  valid : Ev a.Valid
  split : K.Bd 0 (a.G.split a.z)
  merge : K.Bd 0 (cx (a.G.merge a.z))
  a_bd : K.Bd 0 a.A
  inv : K.Bd 0 a.A.inv
  ray (j : Bool) : K.Bd 0 (a.rays j)
  gap (j : Bool) (i : Fin 4) : K.Lo 0 (Soft.pole ⬝ᵥ a.rays j i)
  det : K.Lo 0 (Soft.det Soft.pole a.rays)

namespace Bounded
variable {a : ℋ Head} (ha : Bounded a)
include ha

lemma readout {u : ℋ (Ten ℂ)} (hu : K.Bd m u) :
    K.Bd m (a.readout u) := by
  refine .pi fun k => ?_
  let j := decide (k = 1)
  have leg (i : Fin 4) : K.Bd m (Soft.leg Soft.pole (a.rays j i) u) := by
    unfold Soft.leg Soft.stress unpack
    have hd : K.Lo 0 (Complex.ofReal (Soft.pole ⬝ᵥ a.rays j i)) := by
      simpa [Scale.Lo] using ha.gap j i
    estonly [(ha.ray j).coord i, hd, hu]
  exact (((leg 0).add (leg 1)).sub (leg 2)).sub (leg 3)

lemma readout_inv {u : ℋ (Ten ℂ)} (hu : K.Bd m u) :
    K.Bd m (a.readout (pullSymℂ a.A.inv u)) :=
  ha.readout (pull_complex_bd ha.inv hu)

lemma response {w : ℋ BV} (hw : K.Bd m w) :
    K.Bd m (a.response w) := by
  simp only [response_apply]
  exact ha.readout_inv (by estonly [ha.merge, hw])

lemma test (j : Bool) : K.Bd 0 (a.test j) := by
  unfold Head.test
  estonly [ha.split, pull_bd ha.a_bd (K.const_bd (testTensor j))]

lemma decode {y : ℋ Pol} (hy : K.Bd m y) : K.Bd m (a.decode y) := by
  have he (j : Bool) : K.Bd 0 (a.echo j) := ha.readout (K.const_bd _)
  unfold Head.decode
  estonly [he true, he false, bd_row .y (ha.test true), bd_row .y (ha.test false), ha.det, hy]

/-- Recover the physical bound from constraints and readings. -/
lemma receive {w : ℋ BV} (hc : K.Bd m (row .c w))
    (hr : K.Bd m (a.response w)) : K.Bd m (row .y w) :=
  (ha.decode (hr.sub (ha.response (bd_col .c hc)))).congr
    (ha.valid.mono fun h => (h.inversion w).symm)

end Bounded
end Head
end Antenna

/-! ## At the detector -/

section
variable [Epoch] [Ladder] [Ground]
variable {P : Probe} {i : ℋ ℤ} {f : ℋ LF}

public class Listen : Prop extends Sensor where
  solid (P : Probe) (i : ℋ ℤ) : Sill.Solid (sillAt (detAddr P) i) (tensor g0)

open Antenna

namespace Detect
open scoped VDom

section
variable [Cur] (P : Probe) (i : ℤ)

abbrev finish := (route P).pole probeEnd
abbrev J := printJacobian false (finish P).1
abbrev date := i + probeLag
abbrev sill := sillAt (detAddr P) (date i)
abbrev center := detCenter (date i) P

/-- Receiver for probe `P`, **session** index `i`. -/
def receiver : Head where
  G := nominal
  z := finish P
  A := (sill P i).coframe.mm (J P)
  rays := detRays P

end

section
omit [Ladder]
variable (P i)

lemma hit : Ev (fromPrint false i (finish P).1 = center P i) :=
  (flight P).hit.mono fun h => h i

lemma center_print : Ev (toPrint false i (center P i) = (finish P).1) := by
  evt [hit P i, Photo.data] with h d
  rw [← h, d.to_from]

lemma detJ : Ev ((J P).det ≠ 0) := by
  evt [twin 0, Photo.data] with tw d
  simpa only [d.jac_from] using tw.symm.det (finish P).1

lemma recv_cov :
    Ev (∃ k : ℝ, nominal.cov (finish P) = k • (receiver P i).A.tp.mv Soft.pole) := by
  obtain ⟨k, _, h⟩ := (flight P).incident
  have ht : Ev (printEu false (finish P).1 (finish P).2 = k • (sill P i).cov Kit.ghost) :=
    h.mono fun e => e.2 _
  have he : Kit.ghost.cov = Soft.pole := by
    simp [Kit.ghost, Label.cov]; rfl
  evt [ht, detJ P, FilmKit.data] with ht hd data
  refine ⟨k, ?_⟩
  rw [Sill.cov, he] at ht
  change _ = k • ((sill P i).coframe.mm (J P)).tp.mv _
  rw [Mat.tp_mm, Mat.mm_mv, ← Mat.mv_smul, ← ht]
  unfold J printEu
  rw [Mat.tp_inv, Mat.mv_inv_mv (by simpa using hd), nominal, Glass.cov, data.tensor]

variable [Listen]

omit [Ground] in
lemma solid : Sill.Solid (sill P i) (tensor g0) :=
  Listen.solid P _

omit [Ground] in
lemma frame : Ev (Coframe (tensor g0 (center P i)) (sill P i).coframe) :=
  (solid P i).normal.mono fun h => h.frame

lemma metric : Ev ((mink 3).pull (receiver P i).A = tensor nominal.g (finish P).1) := by
  evt [frame P i, Photo.data, hit P i, FilmKit.data] with n d hx m
  rw [nominal, m.tensor, ← d.pull _ i, pullMetric, d.jac_from, hx]
  exact (Mat.pull_mm _ _ _).trans (congrArg (fun g => g.pull (J P)) n.pull)

omit [Ground] in
lemma law (k : ℋ Bool) : SensorLaw (date i) P k := Sensor.law _ _ _

end

section
variable [Listen] (P i)

lemma valid : Ev (receiver P i).Valid := by
  have hb : Ev (∀ j, detRays P j 0 + detRays P j 1 = detRays P j 2 + detRays P j 3) :=
    Ev.forall_iff.mpr fun j => (law P i j).balance
  have hg : Ev (∀ j k, Soft.pole ⬝ᵥ detRays P j k ≠ 0) :=
    Ev.forall_iff.mpr fun j => Ev.forall_iff.mpr fun k => ((law P i j).gaps k).ne_zero
  have ho : Ev (nominal.Good (finish P)) :=
    let base := (terminal P).base
    base.valid.good_ev (base.time _ (terminal P).patch.near_self)
  evt [ho, frame P i, detJ P, metric P i, recv_cov P i, hb, hg, (law P i true).rank.ne_zero]
    with ho hf hd hm hc hb hg hr
  refine ⟨ho, ?_, hm, hc, hb, hg, hr⟩
  simpa only [receiver, Mat.det_mm] using mul_ne_zero hf.det_pos.ne' hd

lemma bounded : Head.Bounded (receiver P i) := by
  have hJ := Photo.jac_reg false (finish P).1
  refine ⟨valid P i, ?_, ?_, ?_, ?_, fun j => (law P i j).rays,
    fun j k => (law P i j).gaps k, (law P i false).rank⟩
  · simpa only [zero_mul] using! ((terminal P).base.sym_ofPoint Glass.split_ofPoint).bd
  · simpa only [zero_mul] using!
      ((terminal P).base.sym_ofPoint Glass.merge_ofPoint).bd.fixL cxL
  · have hd : ordinary.Dom (receiver P i).A 1 := by
      simp only [receiver, J]
      estonly [(solid P i).coframe, hJ.2.1]
    vdom [hd]
  · have hd : ordinary.Dom (receiver P i).A.inv 1 := by
      simp only [receiver, J, Mat.inv_mm]
      estonly [(solid P i).coframe_inv, hJ.2.2]
    vdom [hd]

end

/-! ### Testing a flight -/

section
variable [Cur] (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex)

/-- Print-coordinate amplitude, including masks, fee and factor 2. -/
def payloadAmp (x : X 4) : Ten ℂ :=
  (fee * mask P x) • (2 : ℝ) • (((route P).amplitude (x 0) : ℂ) •
    (route P).act (lift i f) u ((route P).here x))

/-- Amplitude in the detector test representation, accounting also for phase offset. -/
def carrier (x : X 4) : Ten ℂ :=
  detectOsc P i x • pullSymℂ (jac (toPrint false i) x)
    (payloadAmp P i f u (toPrint false i x))

omit [Ladder] [Ground] in
lemma re_amp (x : X 4) :
    Re (osc ((route P).phi x) • payloadAmp P i f u x) = fee • beam P i f u x := by
  rw [payloadAmp, smul_comm, map_smul, smul_comm (osc _), map_smul,
    smul_comm (osc _), smul_smul _ (osc _), mul_smul]
  rfl

end

omit [Ladder] in
lemma carrier_test (P : Probe) (i : ℋ ℤ) (f : ℋ LF) (u : ℋ (Profile BIndex)) :
    Ev (detTest (date i) P (carrier P i f u) = dressed P i f u) := by
  evt [hit P i] with hc
  funext x
  change Re (osc (detWave P ⬝ᵥ (x - center P i)) • carrier P i f u x) = _
  have he : osc (detWave P ⬝ᵥ (x - center P i)) * detectOsc P i x =
      osc ((route P).phi (toPrint false i x)) := by
    change _ * osc (_ -
      (x - fromPrint false i (finish P).1) ⬝ᵥ detWave P) = _
    rw [hc, osc_add, dotProduct_comm (detWave P), add_sub_cancel]
  rw [carrier, smul_smul, he, ← pullSymℂ_smul, pull_real, re_amp, dressed_eq, map_smul]

omit [Ladder] [Ground] in
lemma here [Cur] (P : Probe) : (route P).here (finish P).1 = (probeEnd, 0) := by
  simp [finish, Route.here, Route.label, Route.pole, Ray.event]

omit [Ladder] in
lemma osc_center (P : Probe) (i : ℋ ℤ) :
    Ev (detectOsc P i (center P i) = 1) := by
  evt [hit P i, center_print P i] with h₁ h₂
  change osc (_ - (_ - fromPrint false i (finish P).1) ⬝ᵥ _) = _
  rw [h₂, h₁, sub_self, zero_dotProduct, sub_zero, Route.phi, here]
  simp [Route.Φ, osc_zero]

omit [Ground] [Ladder] in
lemma end_core : Core probeEnd := .through (Ev.all le_rfl)

lemma mask_high (P : Probe) : Ev (mask P (finish P).1 = 1) := by
  evt [exit_high (a := (finish P).1) (end_core.day P),
    clip_inner Scale.Bd.zero] with he hc
  rw [mask, here]
  exact (congrArg₂ _ he.eq_of_nhds hc).trans (one_mul _)

section
variable [Cur]

def lifted (P : Probe) (i : ℤ) (f : LF) (u : Profile BIndex) :=
  (route P).act (lift i f) u (probeEnd, 0)

def charge (P : Probe) := fee * 2 * (route P).amplitude probeEnd

end

variable {u : ℋ (Profile BIndex)}

lemma charge_lo (P : Probe) : K.Lo (-(qbar * s) + qbar / 2 - slack) (charge P) := by
  unfold charge
  estonly [fee_mag.2, (terminal P).amplitude_lo]

lemma carrier_center (P : Probe) (i : ℋ ℤ) (f : ℋ LF) (u : ℋ (Profile BIndex)) :
    Ev (pullSymℂ (sill P i).coframe.inv (carrier P i f u (center P i)) =
      charge P • pullSymℂ (receiver P i).A.inv (lifted P i f u)) := by
  evt [hit P i, center_print P i, osc_center P i, mask_high P, Photo.data] with hc hh ho hm photo
  rw [carrier, ho, one_smul, hh, payloadAmp, hm, mul_one, here, ← hc, photo.jac_to, ← pullSymℂ_mm]
  change pullSymℂ ((J P).inv.mm _) (_ • (2 : ℝ) •
    (((route P).amplitude probeEnd : ℂ) • lifted P i f u)) =
      _ • pullSymℂ ((sill P i).coframe.mm (J P)).inv _
  rw [Mat.inv_mm, Complex.coe_smul, smul_smul, smul_smul, map_smul]
  rfl

@[price_unfold] def power (m : ℝ) := -(qbar * s) + slack + m
@[price_unfold] def rate := 0.88*qbar

lemma payload_sym (i : ℋ ℤ) (hf : Good f) {x : ℋ (X 4)}
    (pt : Port P x qbar) (hd : Day P (x 0)) (hu : Joint Y (x 0) m u) :
    K.Sym rate (power m) (payloadAmp P i f u) x := by
  unfold payloadAmp
  estonly [fee_mag.1, pt.mask_sym hd, pt.amp,
    pt.label_pull (hu.act (pt.seal_lift i hf) pt.safe)]

lemma carrier_band (hu : Tracks P i f u) (hs : Sup Y m (part u probeEnd)) :
    (detView (date i) P).Band 0 rate (power m) (carrier P i f u) := by
  refine (View.band_zero_bare (d := detView (date i) P) (by price)).mpr ?_
  intro x hx
  change K.Bd (-0.85*qbar) (x - center P i) at hx
  have hb : K.Bd (-0.8*q) (x - fromPrint false i (finish P).1) :=
    (hx.mono (by price)).congr ((hit P i).mono fun h => by rw [h])
  have hspot : Spot (finish P).1 (toPrint false i x) :=
    ((hx.wander_lip fun b _ => Photo.to_reg false i b).mono (by price)).congr
      ((center_print P i).mono fun h => by rw [h])
  have pc : Port P (finish P).1 qbar := ⟨terminal P, by simpa only [here] using origin⟩
  have pt := pc.move hspot
  have ht : K.Bd (-0.03*q) (toPrint false i x 0 - probeEnd) := hspot.time.mono (by price)
  have leg : Leg P probeEnd (toPrint false i x 0) := ⟨pc.safe, pt.safe, by vdom [ht]⟩
  have hp := payload_sym i hu.good pt ((Core.end_near ht).day P)
    (hu.recharge leg hs)
  have hj : K.Wander rate (-rate) (toPrint false i) x :=
    Gauge.Drift.kpay (d := z) (a := -z) (Photo.to_reg ..) (by price) (by price)
  have hg := pull_sym hj.kjac_neg (Zone.comp_sym hj hp)
  change K.Sym rate (power m) _ _
  unfold carrier
  estonly [Geometry.detector P i hb, hg]

/-! ### Principal reading -/

abbrev flux [Cur] (P : Probe) := nominal.flux (finish P)
abbrev merge [Cur] (P : Probe) := cx (nominal.merge (finish P))

lemma flux_mag (P : Probe) : K.Mag (1/2*qbar) (flux P) := (terminal P).base.flux_mag

lemma lift_close (P : Probe) (i : ℋ ℤ) (hf : Good f) :
    K.Bd (-qbar) (lift i f (finish P) - (flux P)⁻¹ • merge P) := by
  have hl : K.Bd (-0.1) (lift i f (finish P) - lift 0 0 (finish P)) :=
    (terminal P).lip_lift i hf _ Cell.center
  have he : K.Bd (-(1/2) * qbar - 0.79*q) (lift 0 0 (finish P) -
      cxL ((flux P)⁻¹ • nominal.merge (finish P))) :=
    ((terminal P).base.lead_lift.error
      (show K.Bd (0.03*q) (1 : ℋ ℝ) from (K.const_bd _).mono (by price))).bd
  refine ((hl.mono (by price)).add (he.mono (by price))).congr ?_
  evt []
  rw [sub_add_sub_cancel, map_smul]
  rfl

lemma lift_approx (hu : Tracks P i f u) (hs : Sup Y m (part u probeEnd)) :
    K.Bd (m - 0.30*q) (flux P • lifted P i f u - (merge P).mulVec (u (probeEnd, 0))) := by
  have hl : K.Bd (-qbar / 2 + m - 0.30*q)
      (lifted P i f u - (lift i f (finish P)).mulVec (u (probeEnd, 0))) :=
    ((hu.partOn (terminal P).safe).renew hs).center_T
      ((terminal P).seal_lift i hu.good).stamp (terminal P).safe origin
  have hb : K.Bd m (u (probeEnd, 0)) := hs _ origin
  have hd : K.Bd (-qbar / 2 + m - 0.30*q)
      ((lift i f (finish P) - (flux P)⁻¹ • merge P).mulVec (u (probeEnd, 0))) := by
    estonly [lift_close P i hu.good, hb]
  refine (((flux_mag P).bd.smul (hl.add hd)).mono (by price)).congr ?_
  evt [(flux_mag P).lo.ne_zero] with he
  rw [Matrix.sub_mulVec, sub_add_sub_cancel, Matrix.smul_mulVec, smul_sub, smul_inv_smul₀ he]

variable [Listen]

/-- Detection estimate on a pair. The quiet tolerance is set *after*
boosting to bus scale in `sensor`. We already have rough controls at
the end, and the constraint component is already small. We get an
improved physical bound at **center**. -/
theorem detect_signal (hu : Tracks P i f u) (hs : Sup Y (n + 0.03*q) (part u probeEnd))
    (hc : K.Bd n (row .c (u (probeEnd, 0))))
    (quiet : ∀ j : Bool, K.Bd (-v - 0.45) (sensor (i + probeLag) P j (dressed P i f u)))
    (lo : -v - 0.448 ≤ n) :
    K.Bd n (row .y (u (probeEnd, 0))) := by
  -- `SensorLaw.lead` sees carrier at the center.
  let d : ℋ Pol := (receiver P i).readout
    (pullSymℂ (sill P i).coframe.inv (carrier P i f u (center P i)))
  have hd : K.Bd (-(qbar * s) - slack + n) d := by
    refine .pi fun k => ?_
    let j := decide (k = 1)
    have hq := (K.pow_mag (-(qbar * s))).bd.smul (quiet j)
    have hl : K.Bd (power (n + 0.03*q) - 0.09*qbar)
        (K.val ^ (-(qbar * s)) • sensor (date i) P j (detTest (date i) P (carrier P i f u)) - d k) :=
      (law P i j).lead (carrier_band hu hs)
    refine ((hq.mono (by price)).sub (hl.mono (by price))).congr ?_
    evt [carrier_test P i f u] with he
    rw [he, sub_sub_cancel]
  -- Undo factors; now see flux times the lifted profile in print coordinates,
  -- via the antenna including the frame change.
  have hl : K.Bd n ((receiver P i).readout
      (pullSymℂ (receiver P i).A.inv (flux P • lifted P i f u))) := by
    refine (((flux_mag P).bd.smul ((charge_lo P).inv.smul hd)).mono (by price)).congr ?_
    evt [carrier_center P i f u, (charge_lo P).ne_zero] with hc hn
    unfold d
    rw [hc, map_smul (pullSymℂ _)]
    simp only [← Complex.coe_smul, map_smul, Complex.ofReal_inv]
    rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hn)]
  -- Replace that by `merge` on the glass components. Apply inversion.
  refine (bounded P i).receive hc ?_
  refine (hl.sub ((bounded P i).readout_inv ((lift_approx hu hs).mono (by price)))).congr ?_
  evt []
  rw [map_sub, map_sub, sub_sub_cancel]
  rfl

end Detect

end

/-! ## Reading the sharp signal -/

variable [Epoch] [Ladder] [Sharp] [Listen]
variable {P : Probe} {i : ℋ ℤ} {h : ℋ TenF}

/-- If readings are cheap, so is the signal `W`. Propagate forward to detection
and then backward along the center. -/
lemma Ticket.read {W : ℋ Pol} {g : ℝ} (hW : Ticket P i h g W)
    (quiet : Quiet P i h) : K.Bd g W := by
  have lo : -v - 0.448 ≤ -v + g := by price [hW.floor]
  have le : dimmed ≤ -v + g := by price
  have u : Filtered P i (input h) (both P i (input h)) dimmed :=
    (Launch.dimmed_wake P false i hW.clean).add (Launch.dimmed_wake P true i hW.clean)
  -- At detection the full profile has the ticket cost (damp gauge).
  have hs := u.detect (by price) (by price) hW.now
  -- Thus improve the cost for the physical profile at center.
  have hc := (u.small (terminal P).safe Detect.end_core _ origin).mono le
  have hd := Detect.detect_signal u.toTracks hs hc
    (fun j => by simpa only [dressed_both] using! quiet j) lo
  -- Thus also at time zero.
  have ok (r : ℋ ℝ) (hr : Ev (r ∈ uIcc probeEnd 0)) : Safe P r ∧ Core r :=
    ⟨(terminal P).safe.segment (launch P false).safe hr,
      Detect.end_core.segment (Core.launch false) hr⟩
  have test : TestedOn .y P Y i (input h) (-v + g) probeEnd 0
      (doubleRay P i (input h)) :=
    fun r hr => (u.test_y (ok r hr).1 (ok r hr).2).mono le
  have now := test.phys_along (fun r hr =>
    u.physical (prev := false) (by price) hW.now (ok r hr).1 (ok r hr).2) (by price) origin hd
  -- Recover `W`.
  refine ((planGain_mag.bd.smul (now.sub hW.center)).mono (by price)).congr (Ev.all ?_)
  intro
  rw [sub_sub_cancel, smul_inv_smul₀ planGain_ne]

public theorem dark_ok : DarkOK where
  nominal P := Dark.nominal P
  triple _ _ _ hp hh quiet _ lo hi sz := (triple_ticket hp hh lo hi sz).read quiet
  edge _ _ _ hp hh quiet now before _ _ test := (test.edge_ticket hh hp before now).read quiet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
