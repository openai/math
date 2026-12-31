module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchCode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Root
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.ThirdRibbonMatchCode
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ScaleGeom.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale

/-!
# Phase, polarization and the ticket codec

At the axis of a ribbon, the leading columns of the indicial
message ansatz are physical polarizations in the limiting null frame.
Prove:

* the axis is regular, and all the coefficient matrices are smooth
  there (in the metric and slots);
* the TT map `Dot.B` of these columns is conformal with nonzero
  scale factor (compare screen-independent deWitt pairings);
* thus we have the gauge lift for free TT data;
* real reconstruction identity for `decode`, and preservation
  of circular data as the background varies (mere proximity
  of these backgrounds wouldn't suffice to control the weak channel).

Then pass to estimates:

* Incoming message and response at one plane (`Invoice`,
  `Reading`). `Envelope` estimates (`Rollup`) assumed.
  Use a `Pitch` to organize costs and weight.
* `Reading.ink_code`: incoming data bounds, including
  extra ℓ for minus in all the plotted variations.
* `Reading.reconstruct`: plotted real reconstruction to
  all orders (also under negligible frame errors),
  for use in matching the signal in the wharf.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch

set_option autoImplicit false

open scoped Accelerate ComplexConjugate Topology

noncomputable section

open scoped Dominance Est EvRW
open ER Ribbon Filter

variable [Epoch]

/-! ## Solid axis data -/

section
open Ribbon.ScaleGeom

attribute [local est] Source.RootCalc.un Source.RootCalc.pk Source.RootCalc.ray

namespace Dot

/-- Covector of the ribbon. -/
def cov (d : Dot) : X 4 := d.2.1.cov d.1
def clock (d : Dot) : ℝ := Ray.clock (unpack d.1) 0 d.2.pose.ray.2
def basis (d : Dot) : BasisData :=
  (unpack d.1, d.raySeed, d.screenSeed 0, d.screenSeed 1)

/-- Same construction as the limiting frame, but with the metric
allowed to vary independently (e.g. sample it at a nearby point). -/
@[expose] public def frameFor (z : Dot × Ten ℝ) : Mat 4 :=
  axFrame (unpack z.2) z.1.raySeed (z.1.screenSeed 0) (z.1.screenSeed 1)

variable {d : Dot}

namespace Solid
variable (h : d.Solid)
include h

lemma pose : d.2.pose.Valid := h.2

lemma rad : 0 < Ray.radicand (unpack d.1) 0 d.2.pose.ray.2 :=
  (Ray.radicand_zero_pos h.1).2 fun e => h.pose.ray_neg.ne (congrFun e 0)

lemma clock_pos : 0 < d.clock := Ray.clock_pos h.1 h.rad

public lemma ray_time : d.raySeed 0 = 1 := by
  simp only [raySeed, Pi.smul_apply, smul_eq_mul, Ray.clock_eq h.1,
    inv_mul_cancel₀ (Ray.vel_pos h.1 h.rad).ne']

lemma ray_lower : Mat.mv (unpack d.1) d.raySeed = d.clock • d.cov := by
  simp only [raySeed, Mat.mv_smul, Ray.mv_vel h.1]
  rfl

lemma orth (i : Fin 2) :
    Mat.bil (unpack d.1) (d.screenSeed i) d.raySeed = 0 := by
  have e : d.screenSeed i ⬝ᵥ d.cov = 0 := by
    have hc := congrFun (Source.Frame.cov_spatial h.2 h.1) i.succ
    rw [screenSeed, dotProduct, Fin.sum_univ_succ]
    simpa [Mat.mv, dotProduct] using! hc
  rw [Mat.bil_eq_dot, h.ray_lower, dotProduct_smul, e, smul_zero]

lemma axis : AxOK (unpack d.1) d.raySeed (d.screenSeed 0) (d.screenSeed 1) := by
  refine ⟨h.1.lorentz.symm, ?_, ?_, h.orth 0, h.orth 1, ?_⟩
  · intro he
    rw [← Mat.mv_zero (unpack d.1)] at he
    have ht := congrFun (Mat.mv_injective h.1.lorentz.det he) 0
    simp [h.ray_time] at ht
  · simp [raySeed, Ray.bil_vel h.1 h.rad.le]
  · refine ⟨h.1.lorentz.symm.pull _, fun x hx => ?_⟩
    have m : (Mat.tp ![d.screenSeed 0, d.screenSeed 1]).mv x =
        X.cons 0 ((jac d.2.pose.fwd Cyl.focus).mv (X.cons 0 x)) := by
      funext i
      cases i using Fin.cases <;>
        simp [screenSeed, Mat.mv, Mat.tp, Fin.sum_univ_succ]
    rw [Mat.pull_bil, m, Mat.bil_slice]
    refine h.1.slice_posDef.pos _ fun he => ?_
    rw [← Mat.mv_zero (jac d.2.pose.fwd Cyl.focus)] at he
    apply hx
    simpa using congrArg X.tail (Mat.mv_injective (h.pose.fwd_det _).ne' he)

lemma smooth_raySeed : CAt ⊤ raySeed d := by
  have f : CAt ⊤ (fun b => (unpack b.1, (0 : ℝ), b.2.pose.ray.2)) d := by
    unfold Source.Slots.pose
    est
    exact h.pose
  exact (f.thenPost (Ray.clock_reg h.1 h.rad)).smul (f.thenPost (Ray.vel_reg h.1 h.rad))

lemma smooth_screenSeed (i : Fin 2) : CAt ⊤ (fun z => screenSeed z i) d := by
  have f : CAt ⊤ (fun z => (z.2.pose, Cyl.focus)) d := by
    unfold Source.Slots.pose
    est
  have j := f.thenPost (h.pose.smooth_jac _)
  unfold screenSeed Mat.tp
  est

public lemma smooth_frameFor : CAt ⊤ frameFor (d, d.1) := by
  have g : CAt ⊤ (fun z : Dot => z.basis.2) d :=
    h.smooth_raySeed.prodMk ((h.smooth_screenSeed 0).prodMk (h.smooth_screenSeed 1))
  have g' := g.comp (f := Prod.fst) (d, d.1) contDiffAt_fst
  have f := (Source.RootCalc.un contDiffAt_snd).prodMk g'
  exact CAt.thenPost f (frame_ax (z := d.basis) h.axis).2.2

lemma smooth_frame : CAt ⊤ frame d :=
  h.smooth_frameFor.comp d (contDiffAt_id.prodMk contDiffAt_fst)

lemma frame_det : d.frame.det ≠ 0 :=
  (frame_ax (z := d.basis) h.axis).2.1

lemma gram : Mat.pull (unpack d.1) d.frame = nullGram :=
  (frame_ax (z := d.basis) h.axis).1

lemma in_frame : inFrame d.frame d.1 = nullTen := by
  rw [inFrame, h.gram]; rfl

lemma eventually : ∀ᶠ z in 𝓝 d, z.Solid := by
  have hg : CAt ⊤ (fun z => unpack z.1) d := by est
  filter_upwards [hg.continuousAt.eventually h.1.eventually,
    continuousAt_snd.fst.fst.eventually h.pose.eventually] with z hg hz
  exact ⟨hg (unpack_swap _), hz⟩

/-- The transported covector points along the first null index. -/
lemma cov_frame :
    d.frame.tp.mv d.cov = Pi.single 0 (-d.clock⁻¹) := by
  have E := congrArg (fun m => m.mv (StableAttractors.axis (X 4) 3)) h.gram
  have col : d.frame.mv (StableAttractors.axis (X 4) 3) = d.raySeed := by
    funext i
    rw [Mat.mv_axis_apply]
    rfl
  rw [Mat.pull, Mat.mm_mv, Mat.mm_mv, col, h.ray_lower, Mat.mv_smul] at E
  rw [← inv_smul_smul₀ h.clock_pos.ne' (d.frame.tp.mv d.cov), E]
  funext i
  rw [Pi.smul_apply, Mat.mv_axis_apply]
  fin_cases i <;> simp [nullGram]

lemma no_defect {a : Ten ℝ} (ha : Raw.symC (invTen d.1) d.cov a = 0) :
    defect (inFrame d.frame a) = 0 := by
  have e := symC_inFrame h.frame_det (invTen d.1) d.cov a
  rw [← invTen_inFrame, h.in_frame, invTen_nullTen, h.cov_frame, symC_axis, ha, Mat.mv_zero,
    neg_neg, smul_eq_zero] at e
  exact e.resolve_left (inv_ne_zero h.clock_pos.ne')

lemma screen : Raw.Screen d.1 d.cov (screenOf d.frame) := by
  apply screen_of_nullFrame h.in_frame
  intro i
  rw [h.cov_frame]
  fin_cases i <;> simp [tx]

end Solid

lemma both (d : Dot) (u : X 2) :
    inFrame d.frame (Source.liftColumn d.1 d.2 u) =
      u 0 • d.lead 0 + u 1 • d.lead 1 := by
  rw [Source.liftColumn, Fin.sum_univ_two, (inFrame_linear _).map_add,
    (inFrame_linear _).map_smul, (inFrame_linear _).map_smul]
  rfl

lemma tt_wave (d : Dot) (u : X 2) :
    tt (inFrame d.frame (Source.liftColumn d.1 d.2 u)) = planeComplex (d.B.mv u) := by
  rw [both, tt_linear.map_add, tt_linear.map_smul, tt_linear.map_smul]
  change _ = Complex.mk (d.B.mv u 0) (d.B.mv u 1)
  apply Complex.ext <;> simp [B, Mat.mv, Fin.sum_univ_two, mul_comm]

namespace Solid
variable (h : d.Solid)
include h

/-- Compare TT inner products in the two screens. -/
lemma conformal (u v : X 2) :
    d.B.mv u ⬝ᵥ d.B.mv v = (d.2.1.density d.1)⁻¹ ^ 2 * (u ⬝ᵥ v) := by
  have hu := invTen_isInv_temporal h.1
  have hn := Source.Frame.pair h.2 h.1
  have sw := Source.symC_liftColumn h.2 h.1
  have old (x : X 2) : Raw.readTT (d.2.1.screen d.1) (Source.liftColumn d.1 d.2 x) =
      (d.2.1.density d.1)⁻¹ • x := by
    simpa [Source.Frame.project, inv_smul_smul₀ (Source.Frame.density_pos h.2 h.1).ne']
      using congrArg ((d.2.1.density d.1)⁻¹ • ·) (Source.project_liftColumn h.2 h.1 x)
  have new (x : X 2) : Raw.readTT (screenOf d.frame) (Source.liftColumn d.1 d.2 x) = d.B.mv x := by
    have E := (readTT_screenOf _ _).trans (d.tt_wave x)
    funext i; fin_cases i
    · exact congrArg Complex.re E
    · exact congrArg Complex.im E
  have a := Raw.deWitt_screen hu hn h.screen (sw u) (sw v)
  have b := Raw.deWitt_screen hu hn (Source.Frame.screen_cov h.2 h.1) (sw u) (sw v)
  rw [new, new] at a
  rw [old, old, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at b
  linear_combination (b - a) / 2

omit h [Epoch] in
lemma plane_similarity {A : Mat 2} {r : ℝ} (hr : 0 < r)
    (h : ∀ x y, A.mv x ⬝ᵥ A.mv y = r * (x ⬝ᵥ y)) :
    A.det ≠ 0 ∧ (0 < A.det → A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0) := by
  rw [show A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 from Matrix.det_fin_two A.toMatrix]
  have h₁ := h ![1, 0] ![1, 0]
  have h₂ := h ![0, 1] ![0, 1]
  have h₃ := h ![1, 0] ![0, 1]
  simp only [Mat.mv, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, mul_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add] at h₁ h₂ h₃
  have he : (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 = r ^ 2 := by
    linear_combination (A 0 1 ^ 2 + A 1 1 ^ 2) * h₁ + r * h₂ -
      (A 0 0 * A 0 1 + A 1 0 * A 1 1) * h₃
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp | hn
  · have a : (A 0 0 - A 1 1) ^ 2 + (A 0 1 - -A 1 0) ^ 2 = 0 := by
      linear_combination h₁ + h₂ - 2 * hp
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at a
    rw [hp]
    exact ⟨hr.ne', fun _ => by simpa only [sq_eq_zero_iff, sub_eq_zero] using a⟩
  · rw [hn]
    exact ⟨(neg_neg_of_pos hr).ne, fun H => ((neg_neg_of_pos hr).not_gt H).elim⟩

lemma scale_pos : 0 < (d.2.1.density d.1)⁻¹ ^ 2 :=
  pow_pos (inv_pos.mpr (Source.Frame.density_pos h.2 h.1)) _

lemma B_det : d.B.det ≠ 0 := (plane_similarity h.scale_pos h.conformal).1

lemma smooth_lead (j : Fin 2) : CAt ⊤ (fun z => lead z j) d := by
  have col : CAt ⊤ (fun z => Source.column z.1 z.2) d := Source.smooth_column h.1 h.2
  unfold lead inFrame
  exact Source.RootCalc.pk (CAt.pull (by est) h.smooth_frame)

lemma smooth_B : CAt ⊤ B d := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have e : CAt ⊤ (fun z => tt (lead z j)) d :=
    (tt_linear.mk' tt).toContinuousLinearMap.contDiff.contDiffAt.comp d (h.smooth_lead j)
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp d e
  · exact Complex.imCLM.contDiff.contDiffAt.comp d e

lemma smooth_inv : CAt ⊤ (fun z => z.B.inv) d := h.smooth_B.matInv h.B_det

lemma smooth_G : CAt ⊤ G d := by
  unfold G Ribbon.gauge
  exact CAt.mm (by est [h.smooth_lead]) h.smooth_inv

public lemma smooth_lift : CAt ⊤ lift d := by
  have g := h.smooth_G
  rw [show lift = _ from funext lift_eq]
  simp only [Complex.mk_eq_add_mul_I]
  est

/-- Locally the transition matrix is complex linear. -/
lemma transition :
    ∀ᶠ z in 𝓝 d, let A := z.B.mm d.B.inv; A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0 := by
  have f : CAt ⊤ (fun z => (z.B.mm d.B.inv).det) d := (h.smooth_B.mm contDiffAt_const).det
  have hp : 0 < (d.B.mm d.B.inv).det := by simp [Mat.mm_inv h.B_det]
  filter_upwards [h.eventually, f.continuousAt.eventually (lt_mem_nhds hp)] with z hz he
  refine (plane_similarity (div_pos hz.scale_pos h.scale_pos) ?_).2 he
  intro x y
  rw [Mat.mm_mv, Mat.mm_mv, hz.conformal]
  have c := h.conformal (d.B.inv.mv x) (d.B.inv.mv y)
  rw [Mat.mv_inv_mv h.B_det, Mat.mv_inv_mv h.B_det] at c
  rw [c, ← mul_assoc, div_mul_cancel₀ _ h.scale_pos.ne']

lemma gauge_wave (u : X 2) :
    Ribbon.gauge (inFrame d.frame (Source.liftColumn d.1 d.2 u)) =
      d.G.mv (d.B.mv u) := by
  rw [G, Mat.mm_mv, Mat.inv_mv_mv h.B_det, both,
    gauge_linear.map_add, gauge_linear.map_smul, gauge_linear.map_smul]
  funext i
  simp [Mat.mv, Fin.sum_univ_two, mul_comm]

lemma wave (u : X 2) :
    inFrame d.frame (Source.liftColumn d.1 d.2 u) =
    onlyTT (planeComplex (d.B.mv u)) + onlyGauge (d.G.mv (d.B.mv u)) := by
  rw [← d.tt_wave, ← h.gauge_wave]
  have e := ten_split (inFrame d.frame (Source.liftColumn d.1 d.2 u))
  rw [h.no_defect (Source.symC_liftColumn h.2 h.1 u), onlyDefect_linear.map_zero, add_zero] at e
  exact e.symm

end Dot.Solid

end

open Source.Radio Packet.Pour

namespace Harmonic

/-! ## Phase conventions -/

/-- Physical value of a pair at negative harmonic. -/
@[expose] public def realWave (z : Pair) (ψ : ℝ) : X 2 :=
  fun j => 2 * (ph (-ψ) * z j).re

section
omit [Epoch]

lemma ph_neg (ψ : ℝ) : ph (-ψ) = conj (ph ψ) := by
  simp [ph, ← Complex.exp_conj]

lemma plus_circular (b : ℂ) : plus (circular b) = b := by
  simp [plus, circular, map_ofNat, ← mul_assoc]

lemma minus_circular (b : ℂ) : minus (circular b) = 0 := by
  apply Complex.ext <;> simp [minus, circular]

lemma realWave_tt (z : Pair) (ψ : ℝ) :
    planeComplex (realWave z ψ) = ph ψ * plus z + ph (-ψ) * minus z := by
  change Complex.mk (realWave z ψ 0) _ = _
  apply Complex.ext <;> simp [realWave, plus, minus, ph_neg] <;> ring

lemma realWave_mul (z : Pair) (a : ℂ) (ψ : ℝ) :
    (a * planeComplex (realWave z ψ)).re =
      (ph ψ * (a * plus z + conj (a * minus z))).re := by
  rw [realWave_tt, ph_neg]
  simp
  ring

lemma realWave_chord (L : X 2 →L[ℝ] X 2) (z : Pair) (ψ : ℝ) :
    realWave (chord L z) ψ = L (realWave z ψ) := by
  change pairCLM (ph (-ψ) • chord L z) = _
  rw [← map_smul, pair_chord]
  rfl

lemma minus_chord {A : Mat 2} (h : A 0 0 = A 1 1 ∧ A 0 1 = -A 1 0)
    (b : ℂ) : minus (chord A.clm (circular b)) = 0 := by
  rw [chord_apply]
  apply Complex.ext <;>
    simp [minus, circular, reCLM, imCLM, Mat.mv, Fin.sum_univ_two, h]
  all_goals ring

@[expose] public section

def pulse (ψ : ℝ) : ℂ × ℂ := (ph ψ, ph (-ψ))

/-- Signal in the frame as a function of amplitudes and two phase factors;
at `pulse ψ` the value is the `Incoming.field` expression. -/
def signal (v : Triple) (p : ℂ × ℂ) : Ten ℝ :=
  onlyTT (p.1 * v.2.1 + p.2 * v.2.2) +
    onlyGauge (fun i => (p.1 * v.1 i).re)

end

lemma tune_apply (l : Four ℂ) (z : Pair) :
    tune l z = (fun i => l i * plus z + conj (l i * minus z), plus z, minus z) := rfl

lemma tune_circular (l : Four ℂ) (b : ℂ) :
    tune l (circular b) = (fun i => l i * b, b, 0) := by
  simp [tune_apply, plus_circular, minus_circular]

end

lemma signal_tune (d : Dot) (z : Pair) (ψ : ℝ) :
    signal (tune d.lift z) (pulse ψ) =
    onlyTT (planeComplex (realWave z ψ)) +
      onlyGauge (d.G.mv (realWave z ψ)) := by
  rw [signal, tune_apply, pulse]
  dsimp only
  rw [← realWave_tt]
  congr 2
  funext i
  rw [← realWave_mul, d.lift_eq, Complex.mul_re]
  change _ * realWave z ψ 0 - _ * realWave z ψ 1 = _
  simp [Mat.mv, Fin.sum_univ_two]

end Harmonic

open Harmonic Packet

namespace Ticket
variable (k : Ticket)

lemma decode_apply (d : Dot) (a : ℝ) (z : Pair) :
    k.decode d a z = tune d.lift (k.sound d a z) := rfl

lemma code_triple [Cur] (d : Dot) (a : ℝ) (m : CMsg) (y : X 3) :
    triple (k.code d a m) y = k.receive d a m y +
      (triple k.inc y - k.receive k.spot 1 k.letter y) := rfl

lemma envelope_zero {y : X 3} (hy : k.inc.b y = 0) : k.envelope y = 0 := by
  rw [envelope, hy, show circular 0 = 0 by funext i; fin_cases i <;> simp [circular],
    map_zero]

/-- Through a change of TT basis (spin cancels). -/
lemma sound_envelope (d : Dot) (a : ℝ) (y : X 3) :
    k.sound d a (k.envelope y) =
      a • chord (d.B.mm k.spot.B.inv).clm (circular (k.inc.b y)) := by
  apply Packet.Pour.split <;>
    simp [sound, envelope, re_chord, im_chord, rotate_add, rotate_zero, Mat.mm_mv]

lemma nominal (h : k.spot.Solid) (hm : k.inc.minus = 0)
    (ha : ∀ y i, k.inc.a y i = k.spot.lift i * k.inc.b y)
    (y : X 3) :
    k.decode k.spot 1 (k.envelope y) = triple k.inc y := by
  have e (z : Pair) : chord (Mat.one 2).clm z = z := by
    apply Packet.Pour.split <;> simp [re_chord, im_chord]
  rw [decode_apply, sound_envelope, one_smul, Mat.mm_inv h.B_det, e, tune_circular, triple, hm]
  rw [funext (ha y)]
  rfl

/-- Even at nearby dots the decoded envelope has zero minus channel. -/
lemma pure (h : k.spot.Solid) :
    ∀ᶠ d in 𝓝 k.spot, ∀ a y, (k.decode d a (k.envelope y)).2.2 = 0 := by
  filter_upwards [h.transition] with d hd a y
  change Harmonic.minus (k.sound d a (k.envelope y)) = 0
  rw [sound_envelope, map_smul, minus_chord hd, smul_zero]

/-- The real incoming signal produced by a message harmonic pair
is exactly the indicial lift of that message. -/
lemma broadcast {d : Dot} (h : d.Solid) (a : ℝ) (z : Pair) (ψ : ℝ) :
    inBase d.frame (signal (k.decode d a z) (pulse ψ)) =
      Source.liftColumn d.1 d.2 (a • Source.rot k.spin (realWave z ψ)) := by
  rw [decode_apply, signal_tune, sound, realWave_chord, ContinuousLinearMap.comp_apply,
    Mat.clm_apply, smul_apply, rotate_eq, ← h.wave,
    inBase_inFrame h.frame_det]

end Ticket

/-!
## Estimates for the ticket codec

Work with one taped incoming distribution, testing at a fixed spatial
point of the launch plane, at reference costs (RI), possibly with
extra plot parameters. `Funded` gives the allowed test directions.
The minus component in this construction needs the extra ℓ gain.
The plot-varying main envelope is circular **exactly** in this
channel; for the remaining terms the budgets suffice.
-/

open Gauge

variable {l : ℋ Kit.Lens} {k : ℋ Ticket}

/-- Position of an estimate on the launch plane. -/
structure Pitch (l : ℋ Kit.Lens) where
  y : ℋ (X 3)
  cross : Ev ((album l).s.Cross (Fin.snoc y (album l).s.lo))
  j : ℕ

namespace Pitch
open scoped Price
variable (x : Pitch l)

abbrev s (_ : Pitch l) : ℋ Span := (album l).s
abbrev Y : ℋ (X 4) := Fin.snoc x.y x.s.lo
abbrev c : ℋ (X 3) := Fin.init (x.s.core RI)
def w : ℋ ℝ := (x.s.rc x.Y * x.s.rh x.Y) ^ x.j
def r (p : ℝ) : ℋ ℝ := (refTest l).inRad p x.Y
abbrev size (p : ℝ) : ℋ ℝ := x.r p * x.w

variable [Ladder]

lemma range :
    K.g.Dom (H.val ^ (-100 : ℝ)) (x.r 2.5) ∧
    K.g.Dom (x.r 2.5) (x.r 1.5) ∧
    K.g.Dom (x.r 1.5) H.val⁻¹ := by
  let T : ℋ ℝ := Shutter.T x.s.r x.s.ℓ (x.Y 0)
  let b (q : ℝ) : ℋ ℝ := x.s.ℓ ^ q * T * RI ^ (10 ^ 8 : ℝ)
  suffices he : Ev (H.val ^ (-100 : ℝ) ≤ x.r 2.5 ∧
      x.r 2.5 ≤ x.r 1.5 ∧ x.r 1.5 ≤ H.val⁻¹) by
    refine ⟨.of_le ?_, .of_le ?_, .of_le ?_⟩ <;> evt [he] <;> price only [he, H.pos]
  change Ev (_ ≤ b 2.5 ∧ b 2.5 ≤ b 1.5 ∧ b 1.5 ≤ H.val⁻¹)
  have hb : Ev (H.val ^ (-0.98 : ℝ) ≤ x.s.ℓ ∧ x.s.ℓ ≤ H.val ^ (-0.80 : ℝ)) :=
    Tariff.waist_bounds (Tariff.lens _)
  have hd : Ev (1 + Shutter.χ 1 0 ≤ H.val) := by dominance only
  evt [hb, hd]
  have ht : T ≤ 1 :=
    Shutter.T_le_one (by constructor <;> price +logs only [hb, H.one_lt]) _ _
  have ht' : x.s.ℓ ^ 30 ≤ T * H.val := by
    unfold T Shutter.T
    price only [hd, Shutter.χ_nonneg x.s.r (x.Y 0), Shutter.χ_nonneg 1 0]
  dsimp only [b]
  price +logs only [H.one_lt, ht, ht', hb]

lemma bound : K.g.Dom (x.r 1.5) 1 := x.range.2.2.trans (by dominance only)

lemma extra : K.g.Dom (x.size 2.5) (x.size 1.5) := x.range.2.1.mul Dom.refl

lemma room : K.g.Dom (H.val ^ (-100 : ℝ) * x.w) (x.size 2.5) := x.range.1.mul Dom.refl

end Pitch

namespace Harmonic
open scoped EstAuto

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)} {m : Mask ι} {b : ℋ ℝ}

section
omit [Epoch]

lemma circular_sym {z : ℋ (E → ℂ)} (h : K.g.Sym ⊤ z x c b m) :
    K.g.Sym ⊤ (fun p => circular (z p)) x c b m := by
  apply Sym.pi
  intro i
  fin_cases i <;>
    simp only [circular, div_eq_mul_inv, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> est

lemma chord_sym {A B : ℋ (E → X 2 →L[ℝ] X 2)} {z : ℋ (E → Pair)}
    (ha : K.g.Sym ⊤ A x c 1 m) (hb : K.g.Sym ⊤ B x c 1 m) (h : K.g.Sym ⊤ z x c b m) :
    K.g.Sym ⊤ (fun p => chord ((A p).comp (B p)) (z p)) x c b m := by
  simp only [chord_apply, ContinuousLinearMap.comp_apply, Complex.mk_eq_add_mul_I]
  est

lemma tune_sym {f : ℋ (E → Four ℂ)} {z : ℋ (E → Pair)}
    (hf : K.g.Sym ⊤ f x c 1 m) (h : K.g.Sym ⊤ z x c b m) :
    K.g.Sym ⊤ (fun p => tune (f p) (z p)) x c b m := by
  simp only [tune_apply, plus, minus, LinearMap.coe_mk, AddHom.coe_mk]
  est

end

lemma decode_sym {d : ℋ (E → Dot)} {a : ℋ (E → ℝ)} {z : ℋ (E → Pair)}
    (hd : K.g.Sym ⊤ d x c 1 m) (hs : K.g.Safe {z : Dot | z.Solid} (d x))
    (ha : K.g.Sym ⊤ a x c 1 m) (hz : K.g.Sym ⊤ z x c b m) :
    K.g.Sym ⊤ (fun p => k.decode (d p) (a p) (z p)) x c b m := by
  simp only [Ticket.decode_apply, Ticket.sound]
  refine tune_sym (hd.smooth (fun _ h => Dot.Solid.smooth_lift h) hs) ?_
  have g := hd.smooth (fun _ h => Dot.Solid.smooth_B h) hs
  refine chord_sym (g.clm Mat.clmEquiv.toContinuousLinearMap) ?_ hz
  exact (ha.smul (Sym.const (dom_rotate _))).mono (by dominance only)

end Harmonic

namespace Invoice
variable (h : Invoice l k)
include h

lemma safe : K.g.Safe {d : Dot | d.Solid} k.spot := h.sound.liftFromOrdinary

lemma envelope (x : Pitch l) :
    K.g.Sym ⊤ k.envelope x.y x.c (x.size 1.5) := by
  unfold Ticket.envelope
  refine chord_sym (Sym.const (dom_rotate _)) ?_ (circular_sym (h.ink.b x.y x.cross x.j).onFiber)
  exact ((Sym.const h.safe.dom).smooth (fun _ h => Dot.Solid.smooth_inv h) h.safe).clm
    Mat.clmEquiv.toContinuousLinearMap

variable [Ladder]

lemma supple : Supple k.s k.envelope 1 := by
  evrw [h.face]
  intro y Y hy j
  let x : Pitch l := ⟨y, hy, j⟩
  exact (h.envelope x).mono (x.bound.mul Dom.refl)

omit [Ladder] in
lemma half : Ev (∀ y : X 3, k.s.r / 2 ≤ |y 0| → k.envelope y = 0) :=
  h.noon.mono fun hn _ hy => Ticket.envelope_zero _ (hn _ hy)

public lemma letter : Put k.parcel k.letter freight := by
  unfold Ticket.letter
  exact (h.roll.wrap_ok h.supple h.half).1

omit [Ladder] in
lemma unwrap_at (x : Pitch l) {f : ℋ CMsg} {a : ℋ ℝ} (hf : Supple k.s f a) :
    K.g.Sym ⊤ f x.y x.c (a * x.w) := by
  evrw [h.face] at hf
  exact hf _ x.cross x.j

lemma nominal (x : Pitch l) (b : ℝ) :
    K.g.Sym ⊤ (unwrap k.s k.seed k.letter - k.envelope) x.y x.c (K.val ^ b * x.w) := by
  unfold Ticket.letter
  exact h.unwrap_at x ((h.roll.wrap_ok h.supple h.half).2 b)

/-- Error added to the ideal receiver output, independent of all plot parameters. -/
lemma noise (x : Pitch l) (b : ℝ) :
    K.g.Sym ⊤ (fun y => triple k.inc y - k.receive k.spot 1 k.letter y)
      x.y x.c (K.val ^ b * x.w) := by
  refine (decode_sym (k := k) (Sym.const h.safe.dom)
    h.safe (Sym.fixed 1) (h.nominal x b)).neg.congr ?_
  have hs := h.sound.mem
  have hm := h.lifted
  evt [hs, hm]
  refine Eventually.of_forall fun y => ?_
  beta_reduce
  rw [Pi.sub_apply, map_sub, Ticket.nominal _ hs hm.1 hm.2, neg_sub, Ticket.receive]

end Invoice

/-! ### Funded variations -/

variable {n : ℕ}

def affine (a : X n) (q : X n) : ℝ := 1 + ∑ i, q i * a i

/-- Unwrap is linear where the messages are regular enough. -/
lemma unwrap_affine (s : Span) (σ : Seed) (u : CMsg) (a : X n) (b : Fin n → CMsg)
    (q : X n) (hu : ∀ z, CAt cfg.moments u z) (hb : ∀ i z, CAt cfg.moments (b i) z)
    (y : X 3) :
    unwrap s σ (u + ∑ i, q i • (a i • u + b i)) y =
      affine a q • unwrap s σ u y + ∑ i, q i • unwrap s σ (b i) y := by
  have sw : u + ∑ i, q i • (a i • u + b i) =
      fun z => (affine a q • u) z + ∑ i, (q i • b i) z := by
    funext z
    simp [affine, add_smul, smul_add, mul_smul, Finset.sum_smul,
      Finset.sum_add_distrib, add_assoc]
  rw [sw]
  let w := List.replicate cfg.moments (0 : Fin 3)
  let z := plane (σ.label (y 0)) (X.tail y)
  have u' : CAt w.length (affine a q • u) z :=
    contDiffAt_const.smul (by simpa [w] using! hu z)
  have b' (i) (_ : i ∈ Finset.univ) : CAt w.length (q i • b i) z :=
    contDiffAt_const.smul (by simpa [w] using! hb i z)
  unfold unwrap
  rw [pds_add w u' (ContDiffAt.sum b'), pds_sum w b']
  simp only [w, z, pds_const_real_smul, Pi.smul_apply, smul_add, Finset.smul_sum,
    smul_comm (ph _) (_ : ℝ)]

/-- The two tiers of bounds for plotted incoming data on this plane
are `Jet` with p=1.5 (any channel) and 2.5 (minus, or for errors). -/
abbrev Pitch.Jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : Pitch l)
    (pc : ℋ (X n)) (f : ℋ (X n × X 3 → E)) (p : ℝ) : Prop :=
  K.g.Sym ⊤ f (0, x.y) (Sum.elim pc x.c) (x.size p) Mask.simple.left

namespace Invoice
variable {pc : ℋ (X n)} {m : ℋ (X n → CMsg)}

omit [Epoch] in
lemma var_sym (hp : ∀ i, Ev (0 < pc i)) (i) :
    K.g.Sym ⊤ (fun q : X n => q i) 0 pc (pc i)⁻¹ Mask.simple := by
  refine (Drift.coord_self i ?_).sym ?_
  · dominance only [hp i]
  · change K.g.Dom (0 : ℋ ℝ) _
    dominance only

omit [Epoch] in
lemma affine_sym (hp : ∀ i, Ev (0 < pc i)) {a : ℋ (X n)}
    (ha : ∀ i, K.g.Dom (a i) (pc i)) :
    K.g.Sym ⊤ (affine a) 0 pc 1 Mask.simple := by
  refine (Sym.fixed 1).add (Sym.sum _ fun i _ =>
    ((var_sym hp i).mul (Sym.const (ha i))).mono ?_)
  dominance only

variable [Ladder]

/-- After unwrapping, up to an error affordable even for the minus price,
the funded message just gives a scalar plot times the ticket envelope. -/
lemma unwrap_split (h : Invoice l k)
    (hp : ∀ i, Ev (0 < pc i)) (hf : Funded k pc m) (x : Pitch l) :
    ∃ α : ℋ (X n → ℝ), K.g.Sym ⊤ α 0 pc 1 Mask.simple ∧
      x.Jet pc (fun z => unwrap k.s k.seed (m z.1) z.2 - α z.1 • k.envelope z.2) 2.5 := by
  obtain ⟨a, b, e, c⟩ := hf
  have ha := affine_sym hp fun i => (c i).1
  refine ⟨_, ha, ?_⟩
  have he : K.g.Sym ⊤ (fun z : X n × X 3 =>
      affine a z.1 • ((unwrap k.s k.seed k.letter) z.2 - k.envelope z.2) +
      ∑ i, z.1 i • unwrap k.s k.seed (b i) z.2)
      (0, x.y) (Sum.elim pc x.c) (H.val ^ (-100 : ℝ) * x.w) Mask.simple.left := by
    apply Sym.add
    · refine (ha.liftLeft.smul ((h.nominal x (-100)).liftRight.mask le_top)).mono ?_
      dominance only
    · refine Sym.sum _ fun i _ => ?_
      have bi := h.unwrap_at x (h.roll.unwrap_ok (c i).2)
      refine ((var_sym hp i).liftLeft.smul (bi.liftRight.mask le_top)).mono ?_
      unfold freight margin
      dominance only
  refine (he.mono x.room).congr ?_
  have hu := h.roll.reg h.letter cfg.moments
  have hb : Ev (∀ i z, CAt cfg.moments (b i) z) :=
    eventually_all.mpr fun i => h.roll.reg (c i).2 cfg.moments
  evt [hu, hb, e]
  refine Eventually.of_forall fun z => ?_
  beta_reduce
  rw [e, unwrap_affine _ _ _ _ _ _ hu hb, smul_sub]
  abel

end Invoice

/-- A funded trial at given cost scale. -/
public structure Reading (l : ℋ Kit.Lens) (k : ℋ Ticket) (pc : ℋ (X n)) (m : ℋ (X n → CMsg))
    (D : ℋ (X n → Dot)) (A : ℋ (X n → ℝ)) : Prop extends Invoice l k where
  anchor : Ev (D 0 = k.spot)
  axis : K.g.Sym ⊤ D 0 pc 1 Mask.simple
  amp : K.g.Sym ⊤ A 0 pc 1 Mask.simple
  pos : ∀ i, Ev (0 < pc i)
  funded : Funded k pc m

namespace Reading

variable {pc : ℋ (X n)} {m : ℋ (X n → CMsg)} {D : ℋ (X n → Dot)}
  {A : ℋ (X n → ℝ)} (h : Reading l k pc m D A)
include h

lemma anchored : ordinary.Safe {d : Dot | d.Solid} (D 0) := h.sound.congr (h.anchor.mono Eq.symm)

public lemma limiting : ∃ d : Dot, d.Solid ∧ Cv (D 0) d := h.anchored.exists_cv

variable [Ladder]

/-- Decode the split above. Again the error is affordable at the minus
price; the principal term has zero minus channel as a germ. -/
lemma code_sym (x : Pitch l) :
    x.Jet pc (fun z => triple (k.code (D z.1) (A z.1) (m z.1)) z.2) 1.5 ∧
    x.Jet pc (fun z => (k.code (D z.1) (A z.1) (m z.1)).minus z.2) 2.5 := by
  obtain ⟨α, hα, hu⟩ := h.unwrap_split h.pos h.funded x
  have dec {z : ℋ (X n × X 3 → Pair)} {p : ℝ} (hz : x.Jet pc z p) :
      x.Jet pc (fun v => k.decode (D v.1) (A v.1) (z v)) p :=
    decode_sym h.axis.liftLeft h.anchored.liftFromOrdinary h.amp.liftLeft hz
  have he : x.Jet pc (fun z =>
      triple (k.code (D z.1) (A z.1) (m z.1)) z.2 -
        α z.1 • k.decode (D z.1) (A z.1) (k.envelope z.2)) 2.5 := by
    have noise := (h.noise x (-100)).mono (Dom.trans (by dominance only) x.room)
    refine ((dec hu).add (noise.liftRight.mask le_top)).congr (.all ?_)
    refine Eventually.of_forall fun z => ?_
    simp only [Ticket.code_triple, Ticket.receive, map_sub, map_smul]
    abel
  constructor
  · have principal := dec (p := 1.5) ((h.envelope x).liftRight.mask le_top)
    refine ((he.mono x.extra).add
      ((hα.liftLeft.smul principal).mono (by dominance only))).congr (.all ?_)
    exact Eventually.of_forall fun z => (sub_add_cancel ..).symm
  · refine he.snd.snd.congr ?_
    have hs := h.sound.mem
    have eq := h.anchor
    have hd := h.axis.uc 0 (by simp)
    evt [hs, eq, hd]
    have ht : Tendsto (fun z : X n × X 3 => D z.1) (𝓝 (0, x.y)) (𝓝 k.spot) := by
      rw [← eq]
      exact hd.continuousAt.tendsto.comp continuousAt_fst
    filter_upwards [ht.eventually (k.pure hs)] with z hz
    simp only [Prod.snd_sub, Prod.smul_snd, hz, smul_zero, sub_zero]
    rfl

omit h in
omit [Ladder] in
lemma inbox {d : Reed n} (hw : Ev ((d.test (rail l)).w (album l).s.lo = pc))
    (hr : Ev (RI ≤ d.R))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X n → X 3 → E)} {p : ℝ}
    (hf : ∀ x : Pitch l, x.Jet pc (fun z => f z.1 z.2) p) :
    (d.test (rail l)).Bdry 0 f (album l).s.lo ((d.test (rail l)).inRad p) := by
  intro y hy j
  let x : Pitch l := ⟨y, hy, j⟩
  refine ((hf x).cost ?_).mono ?_
  · rintro (i | j)
    · evrw [← hw]
      exact Dom.refl
    · change K.g.Dom (x.c j) (Fin.init (x.s.core d.R) j)
      fin_cases j
      · change K.g.Dom RI d.R
        dominance only [hr]
      · exact Dom.refl
      · exact Dom.refl
  · refine Dom.mul ?_ Dom.refl
    refine Dom.mul Dom.refl ?_
    change K.g.Dom (RI ^ (10 ^ 8 : ℝ)) (d.R ^ (10 ^ 8 : ℝ))
    dominance only [hr]

public lemma ink_code {d : Reed n} (hw : Ev ((d.test (rail l)).w (album l).s.lo = pc))
    (hr : Ev (RI ≤ d.R)) :
    (d.test (rail l)).IncomingOK (0 : ℋ (X n))
      (fun q => k.code (D q) (A q) (m q)) :=
  ⟨inbox hw hr (fun x => (h.code_sym x).1.fst),
   inbox hw hr (fun x => (h.code_sym x).1.snd.fst),
   inbox hw hr (fun x => (h.code_sym x).2)⟩

end Reading

/-!
## Reconstruction modulo negligible errors

The physical incoming signal is exactly the indicial lift, up to
negligible error, even when we use a frame which only agrees with
the limiting frame up to negligible error. The signal itself (and
the code triple) is small in ordinary norm by the estimates above
with the weight exponent zero.
-/

public section
omit [Epoch]

variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Agreement to all power orders at symbol price c. Similar bookkeeping
to the Ghost ideal of ScaleGeom.API, here used in plot variables at scale Ep.K. -/
@[expose] def Mist (x : ℋ E) (c : ℋ (ι → ℝ)) (μ : Mask ι) (u v : ℋ (E → F)) : Prop :=
  ∀ b : ℝ, K.g.Sym ⊤ (fun q => u q - v q) x c (K.val ^ b) μ

namespace Mist
variable {x : ℋ E} {c : ℋ (ι → ℝ)} {μ : Mask ι} {u v : ℋ (E → F)}

lemma of_germ (h : Ev (u =ᶠ[𝓝 x] v)) : Mist x c μ u v := by
  intro b
  refine Sym.zero.congr ?_
  exact h.mono fun e => e.mono fun q eq => sub_eq_zero.mpr eq

lemma refl (u : ℋ (E → F)) : Mist x c μ u u := of_germ (.all (.refl ..))

lemma symm (h : Mist x c μ u v) : Mist x c μ v u := by
  intro b
  simpa only [neg_sub] using (h b).neg

lemma trans {w : ℋ (E → F)} (h : Mist x c μ u v) (g : Mist x c μ v w) :
    Mist x c μ u w := by
  intro b
  simpa only [sub_add_sub_cancel] using (h b).add (g b)

lemma prod {w z : ℋ (E → G)} (hu : Mist x c μ u v) (hw : Mist x c μ w z) :
    Mist x c μ (fun q => (u q, w q)) (fun q => (v q, z q)) :=
  fun b => (hu b).prodMk (hw b)

private lemma shift (h : Mist x c μ u v) {a : F} (hv : Cv (v x) a) : Cv (u x) a := by
  have hz : Cv (u x - v x) 0 := cv_zero_iff.mpr (by dominance only [(h (-1)).val])
  simpa using hz.add hv

private lemma transfer (h : Mist x c μ u v)
    (hv : K.g.Sym ⊤ v x c 1 μ) : K.g.Sym ⊤ u x c 1 μ := by
  have he := h 0
  simp only [Real.rpow_zero] at he
  simpa only [sub_add_cancel] using he.add hv

lemma smooth [FiniteDimensional ℝ F] [CompleteSpace G]
    (h : Mist x c μ u v)
    (hv : K.g.Sym ⊤ v x c 1 μ) {a : F} (ha : Cv (v x) a)
    {g : F → G} (hg : CAt ⊤ g a) :
    Mist x c μ (fun q => g (u q)) (fun q => g (v q)) :=
  fun b => (h b).compare_cv (h.transfer hv).drift hv.drift (h.shift ha) ha hg

end Mist
end

namespace Harmonic

def monitor (p : (ℂ × ℂ) × Mat 4 × Triple) : Ten ℝ :=
  inBase p.2.1 (signal p.2.2 p.1)

omit [Epoch]

lemma monitor_reg {p : (ℂ × ℂ) × Mat 4 × Triple} (h : p.2.1.det ≠ 0) :
    CAt ⊤ monitor p := by
  unfold monitor signal inBase inFrame
  rw [← onlyTT_asCLM, ← onlyGauge_asCLM]
  apply Source.RootCalc.pk
  apply CAt.pull
  · apply Source.RootCalc.un
    est
  · exact CAt.matInv (by est) h

end Harmonic

namespace Reading
variable {pc : ℋ (X n)} {m : ℋ (X n → CMsg)} {D : ℋ (X n → Dot)}
  {A : ℋ (X n → ℝ)} (h : Reading l k pc m D A)
include h

lemma frame_sym : K.g.Sym ⊤ (fun q => (D q).frame) 0 pc 1 Mask.simple :=
  h.axis.smooth (fun _ hs => Dot.Solid.smooth_frame hs) h.anchored.liftFromOrdinary

variable [Ladder]

/-- Plotted reconstruction of the indicial lift by the incoming signal.
The supplied frame may have negligible error; one can pass to weaker
costs c here (absorbing the costs in the frame estimate). -/
public lemma reconstruct {y : ℋ (X 3)}
    (hy : Ev ((album l).s.Cross (Fin.snoc y (album l).s.lo)))
    (ψ : ℋ ℝ) {f : ℋ (X n → Mat 4)}
    {c : ℋ (X n)} (hc : ∀ i, K.g.Dom (pc i) (c i))
    (hf : Mist 0 c Mask.simple f (fun q => (D q).frame)) :
    Mist 0 c Mask.simple
      (fun q => inBase (f q) (signal (triple (k.code (D q) (A q) (m q)) y) (pulse ψ)))
      (fun q => Source.liftColumn (D q).1 (D q).2
        (A q • Source.rot k.spin (realWave (unwrap k.s k.seed (m q) y) ψ))) := by
  let x : Pitch l := ⟨y, hy, 0⟩
  let U : ℋ (X n → Triple) := fun q => triple (k.code (D q) (A q) (m q)) y
  let V : ℋ (X n → Triple) := fun q => k.receive (D q) (A q) (m q) y
  have hw : Ev (x.w = 1) := by evt []; exact pow_zero _
  -- Code amplitudes U are small; receiver amplitudes V differ negligibly.
  have hu : K.g.Sym ⊤ U 0 c H.val⁻¹ Mask.simple := by
    refine ((h.code_sym x).1.onBase.cost hc).mono ?_
    unfold Pitch.size
    evrw [hw]
    simp only [mul_one]
    exact x.range.2.2
  have cu : Cv (U 0) 0 := cv_zero_iff.mpr (by dominance only [hu.val])
  have he : Mist 0 c Mask.simple U V := by
    intro b
    have bn := h.noise x b
    refine ((Sym.const bn.val).mono ?_).congr (.all ?_)
    · evrw [hw]
      dominance only
    refine Eventually.of_forall fun q => ?_
    change triple (k.code ..) y - _ = _
    rw [Ticket.code_triple]
    exact add_sub_cancel_left _ _
  have cv := he.symm.shift cu
  have hv := he.symm.transfer (hu.mono (by dominance only))
  obtain ⟨d, hd, cd⟩ := h.limiting
  have cf := cd.post hd.smooth_frame.continuousAt
  have bs : ordinary.Dom (pulse ψ) 1 := Dom.of_le (by
    evt []
    simp [pulse, ph, Prod.norm_def, Complex.norm_exp])
  obtain ⟨s, cs⟩ := bs.exists_cv
  have hs : K.g.Dom (pulse ψ) 1 := by dominance only [bs]
  -- Joint smoothness at limiting data lets us change the frame
  -- and amplitudes in the monitor.
  have hz := (Mist.refl (fun _ => pulse ψ)).prod (hf.prod he)
  refine (hz.smooth ((Sym.const hs).prodMk ((h.frame_sym.cost hc).prodMk hv))
    (cs.prodMk_nhds (cf.prodMk_nhds cv)) (monitor_reg hd.frame_det)).trans (.of_germ ?_)
  -- Now exact reconstruction holds.
  have hk : Ev (D 0).Solid := h.anchored.mem
  have hu := h.axis.uc 0 le_top
  evt [hk, hu]
  filter_upwards [hu.continuousAt.eventually hk.eventually] with q hq
  rw [← Ticket.broadcast _ hq]
  rfl

end Reading

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch
