module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Rays
import Mathlib.Analysis.Calculus.Deriv.Star


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol
open Velocity

section

variable [Scale]

/-!
## Total sensing over a watch and spatial cycle

Integration shorthand and Wrap helpers for calibration.
-/

section

variable {I : Set 𝓡}

namespace Wrap

variable {f g : Cloth 𝓒}

lemma rate (hf : Wrap I f) (hg : Wrap I g) : Wrap I (fun t y => crossRate (f t y) (g t y)) :=
  hf.mapPair hg crossRate (.mul (.const _)
    (NearlyInternalOn.id.fst.star.mul NearlyInternalOn.id.snd).cre)

lemma cMass (h : Wrap I f) : Wrap I (fun t y => cEnergy (f t y)) :=
  h.map (φ := cEnergy) ((NearlyInternalOn.id.cre.pow 2).add (NearlyInternalOn.id.cim.pow 2))

lemma tested {a b} (ha : Wrap I a) (hb : Wrap I b) :
    Wrap I (fun t y => test (a t y) (b t y)) :=
  ha.mapPair hb test (by
    unfold Function.uncurry test dotProduct
    exact .sum fun i _ => (NearlyInternalOn.id.fst.apply i).star.mul
      (NearlyInternalOn.id.snd.apply i))

lemma odot {u v : Cloth AsymptoticVector3} (hu : Wrap I u) (hv : Wrap I v) :
    Wrap I (fun t y => DifferentialLayer.odot (u t y) (v t y)) :=
  hu.mapPair hv DifferentialLayer.odot
    ((NearlyInternalOn.id.fst.vecMulVec NearlyInternalOn.id.snd).add
    (NearlyInternalOn.id.snd.vecMulVec NearlyInternalOn.id.fst))

lemma energyProfile {a v w} (ha : Wrap I a) (hv : Wrap I v) (hw : Wrap I w) (hf : Wrap I f) :
    Wrap I (fun t y => energy (a t y) (v t y) (w t y) (f t y)) :=
  let r := ha.map (φ := (cre ∘ ·)) (.pi fun i => (NearlyInternalOn.id.apply i).cre)
  let i := ha.map (φ := (cim ∘ ·)) (.pi fun i => (NearlyInternalOn.id.apply i).cim)
  ((r.odot r).add (i.odot i)).add (hf.cMass.smul (hv.odot hw))

end Wrap

namespace Scene

variable (s : Scene)

def window := uIcc s.start s.stop

variable {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Average over the final cycle, integrated from start to stop. -/
def total (f : Cloth Y) := intervalIntegral s.start s.stop fun t => intervalIntegral 0 1 (f t)

namespace Ready
variable [p : Params] {s} (h : s.Ready I)
include h

lemma window : s.window ⊆ I := h.ord.uIcc_subset h.start h.stop

variable {f g : Cloth Y} (hf : Wrap I f)
include hf

section
omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

lemma block : NearlyInternalOn (Function.uncurry f) (s.window ×ˢ uIcc 0 1) :=
  hf.ni.mono (prod_mono h.window (subset_univ _))

lemma rowNI {t} (ht : t ∈ s.window) : NearlyInternalOn (f t) (uIcc 0 1) := (h.block hf).holdLeft ht

end

lemma avgNI : NearlyInternalOn (fun t => intervalIntegral 0 1 (f t)) s.window :=
  NearlyInternalOn.intervalIntegral_const (h.block hf)

lemma diff_total (hg : Wrap I g) {C} (cf : ∀ t ∈ I, ∀ y, ‖f t y - g t y‖ ≤ C) :
    ‖s.total f - s.total g‖ ≤ C :=
  Sharp.diff_intervalIntegral (h.avgNI hf) (h.avgNI hg) (h.short _ h.stop _ h.start) fun _ ht =>
    Sharp.diff_intervalIntegral (h.rowNI hf ht) (h.rowNI hg ht)
      (by simp) fun y _ => cf _ (h.window ht) y

lemma add_total (hg : Wrap I g) : s.total f + s.total g = s.total (fun t y => f t y + g t y) :=
  (intervalIntegral_add (h.avgNI hf) (h.avgNI hg)).symm.trans
    (intervalIntegral_congr fun _ ht => (intervalIntegral_add (h.rowNI hf ht) (h.rowNI hg ht)).symm)

omit hf in
lemma scale_total (z : 𝓒) {u : Cloth 𝓡} (hu : Wrap I u) :
    z * ((s.total u : 𝓡) : 𝓒) = s.total (fun t y => z * u t y) := by
  let L := z • Algebra.linearMap 𝓡 𝓒
  exact (intervalIntegral_lm (h.avgNI hu) L).symm.trans
    (intervalIntegral_congr fun _ ht => (intervalIntegral_lm (h.rowNI hu ht) L).symm)

end Ready
end Scene

end

/-!
## The two divergences in calibration

There is a velocity flux in the final-slot angle. Its angle derivative
is minus the vorticity edge times the mass rate. Thus the difference
between the clock-variation term and the displacement work is a sum
of angle and time derivatives. Its integral reduces to the stop
boundary term because the clock variation starts from zero.
-/

namespace Velocity

lemma dEnergy {f : Row} {a I v} (h : HasDerivWithinAt f v I a) :
    HasDerivWithinAt (fun x => cEnergy (f x)) (crossRate (f a) v) I a := by
  have r := cre.hasFDerivAt.comp_hasDerivWithinAt a h
  have i := cim.hasFDerivAt.comp_hasDerivWithinAt a h
  convert! (r.pow 2).add (i.pow 2) using 1
  simp [-RCLike.star_def, crossRate, cre_mul]
  ring

private lemma flux_identity (r v f : Row) (J K D E y : 𝓡)
    (dr : HasDerivAt r (cI * J * r y + cI * K * v y - E * f y) y)
    (dv : HasDerivAt v (cI * J * v y - cI * K * r y) y) :
    HasDerivAt (fun x => crossRate (r x) (D • v x))
      (-E * crossRate (f y) (D • v y)) y := by
  convert! (cre.hasFDerivAt.comp_hasDerivAt y
    (dr.star.mul (dv.const_smul D))).const_mul 2 using 1
  simp only [crossRate, cre_mul, cim_mul, cre_star, cim_star, map_add, map_sub, map_smul,
    smul_eq_mul, Pi.smul_apply, cre_cI, cim_cI, cre_ofReal, cim_ofReal, zero_mul, mul_zero,
    one_mul, zero_add, add_zero, zero_sub, sub_zero]
  ring

namespace Desk

/-- Velocity flux; homogeneous wave. -/
def flux (d : Desk) (f) (y) :=
  crossRate (d.rWave 0 0 f y) (d.s.D • d.vWave 0 0 f y)

lemma Valid.dflux {d : Desk} (hd : d.Valid)
    (z : d.ζ = 0) {f} (lf : Loop f) (y) :
    HasDerivAt (d.flux f) (-d.bed.edge y * crossRate (f y) (d.Y (d.free f) y)) y := by
  obtain ⟨dr, dv⟩ := hd.mixed (b := 0) (h := 0) (.const _) (.const _) lf
  specialize dr y
  specialize dv y
  rw [free, hd.vy (d.builds 0 0 f)]
  apply flux_identity _ _ f (d.p.ν * d.bed.slope d.s y) (d.p.k d.s)
  · simpa [Dz, z, M, dot_zero, Pitch.j, ik, mul_assoc] using dr
  · simpa [Dz, z, N, dot_zero, Pitch.j, ik, mul_assoc] using dv

end Desk
end Velocity

namespace Scene

variable [p : Params] (s : Scene) (M : 𝓡 → AsymptoticMatrix3)

/-- Variation of Q before final shear. -/
def dQ (t) := ((s.pre t).dshape (M t)).Q

/-- Velocity flux of the minus wave. -/
def backFlux (t) := (s.station t).flux (s.mode false t)

/-- Displacement mass squared; `rate` is its time derivative. -/
def mass (t y) := cEnergy (s.mode false t y)
def rate (t y) := crossRate (s.mode false t y) (s.normal false t y)

/-- Clock term minus displacement work. -/
def drift (t y) :=
  s.dQ M t * s.P y * s.edge y * s.mass t y +
    s.W y * s.clock M t * s.backFlux t y

/-- The time primitive (up to an angle derivative). -/
def boundary (t y) :=
  s.clock M t * (s.P y * s.edge y * s.mass t y)

/-- Time derivative term. -/
def along (t y) :=
  s.dQ M t * (s.P y * s.edge y * s.mass t y) +
    s.clock M t * (s.P y * s.edge y * s.rate t y)

namespace Ready
variable {s M} {I} (h : s.Ready I)
include h

lemma dQ_eq {t} (ht : t ∈ I) :
    s.dQ M t =
      -(s.s t).Q ^ 2 * (2 * ((M t *ᵥ (s.pre t).X) ⬝ᵥ (s.pre t).X)) := by
  rw [← show (s.pre t).shape.Q = (s.s t).Q from congrArg PlaneKinematics.Shape.Q (h.shape_pre t ht)]
  rfl

lemma nidQ (hm : NearlyInternalOn M I) : NearlyInternalOn (s.dQ M) I :=
  ((h.niQ.pow 2).neg.mul ((NearlyInternalOn.const 2).mul ((hm.mulVec h.niX).dot h.niX))).congr
    fun _ ht => h.dQ_eq ht

lemma niClock (hm : NearlyInternalOn M I) : NearlyInternalOn (s.clock M) I :=
  ((Wrap.liftT (h.nidQ hm)).prim h.start h.ord).time 0

end Ready

namespace Live
variable {s M} {I} (l : s.Live I)
include l

lemma mass_wrap : Wrap I s.mass :=
  (l.primed.wrap false).cMass

variable [Separated p]

lemma rate_wrap : Wrap I s.rate :=
  (l.primed.wrap false).rate (l.normal_wrap false)

lemma flux_wrap : Wrap I s.backFlux :=
  let k := l.rack_good (harmonic_audible le_rfl).pitch
  let w := k.mix (b := 0) (h := 0) (.const _) (.const _) (l.primed.wrap false)
  w.fst.rate (k.D.smul w.snd)

variable (hm : NearlyInternalOn M I)
include hm

omit [Separated p] in
lemma boundary_wrap : Wrap I (s.boundary M) :=
  .mul (.liftT (l.niClock hm)) (.mul (.liftY (l.loopP.mul l.loopEdge)) l.mass_wrap)

lemma along_wrap : Wrap I (s.along M) :=
  let bed := Wrap.liftY (I := I) (l.loopP.mul l.loopEdge)
  .add (.mul (.liftT (l.nidQ hm)) (bed.mul l.mass_wrap))
    (.mul (.liftT (l.niClock hm)) (bed.mul l.rate_wrap))

lemma drift_wrap : Wrap I (s.drift M) :=
  .add (.mul (.mul (.mul (.liftT (l.nidQ hm)) (.liftY l.loopP)) (.liftY l.loopEdge)) l.mass_wrap)
    (.mul (.mul (.liftY l.loopW) (.liftT (l.niClock hm))) l.flux_wrap)

/-- Integrate in the final-slot angle: the defect is an angle derivative,
of δclock × primitive × velocity flux. -/
lemma drift_avg {t} (ht : t ∈ s.window) :
    intervalIntegral 0 1 (s.drift M t) = intervalIntegral 0 1 (s.along M t) := by
  have i := l.window ht
  have w : Loop (fun y => s.clock M t * (s.P y * s.backFlux t y)) :=
    .mul (.const _) (l.loopP.mul (l.flux_wrap.loop i))
  rw [← sub_eq_zero, ← intervalIntegral_sub (l.rowNI (l.drift_wrap hm) ht)
    (l.rowNI (l.along_wrap hm) ht),
    intervalIntegral_eq_sub (w.ni.mono (subset_univ _))]
  · simpa only [zero_add, sub_eq_zero] using w.periodic 0
  · intro y _
    have f : HasDerivAt (s.backFlux t) (-s.edge y * s.rate t y) y := by
      unfold rate normal
      rw [s.pulse_free]
      exact (l.tariff₁ i).dflux s.zeta ((l.primed.wrap false).loop i) y
    convert! (((l.dP y).mul f).const_mul (s.clock M t)).hasDerivWithinAt using 1
    unfold drift along
    ring

/-- Integrate in time as well as angle. Only stop boundary survives. -/
lemma drift_total : s.total (s.drift M) = intervalIntegral 0 1 (s.boundary M s.stop) := by
  unfold total
  rw [intervalIntegral_congr (fun _ ht => l.drift_avg hm ht),
    intervalIntegral_swap (l.block (l.along_wrap hm))]
  refine intervalIntegral_congr fun y _ => ?_
  rw [intervalIntegral_eq_sub (((l.boundary_wrap hm).time y).mono l.window)]
  · have z : s.clock M s.start = 0 := intervalIntegral_same ..
    rw [boundary, boundary, z, zero_mul, sub_zero]
  · intro t ht
    have c : HasDerivWithinAt (s.clock M) (s.dQ M t) I t :=
      hasDerivWithinAt_intervalIntegral l.ord (l.nidQ hm) l.start (l.window ht)
    exact (c.mul ((dEnergy (l.dmode false (l.window ht) y)).const_mul _)).mono l.window

end Live
end Scene

/-!
## Measure, project, and compute metric work

`signal` is the calibrated reading density after projection.
`stamp` is the desired energy-test density before clipping.
The minus-wave measurement formula is pointwise: exactly the
stamp plus our divergences, up to scaling. We also identify the
totals, for use with arbitrary source and with the forward energy.
-/

namespace Scene
variable [p : Params] (s : Scene)

/-- Tuning reading (per unit angle and time). -/
def signal (g : Source) (t y) :=
  ((harmonic 1).j / s.bridge) * (-test (s.pulse false t y) (g t y))

/-- Minus wave's instantaneous stress. -/
def patch (t y) :=
  energy (act (s.film.F t y) (s.pulse false t y)) (s.film.v t y) (s.film.v'' t y)
    (s.mode false t y)

/-- Stress pairing with the variation before final shear. -/
def stamp (M : 𝓡 → AsymptoticMatrix3) (t y) :=
  ((M t)ᵀ * s.patch t y).trace

/-- Clipped pairing. -/
def card (M : 𝓡 → AsymptoticMatrix3) (t y) := s.clip false t * s.stamp M t y

namespace Live
variable {s} {I} (l : s.Live I) {g : Source} {M : 𝓡 → AsymptoticMatrix3}
include l

lemma bridge_ne : s.bridge ≠ 0 :=
  norm_pos_iff.mp ((inv_pos.mpr (Real.exp_pos _)).trans_le l.primed.bridge.1)

lemma stamp_eq {t} (ht : t ∈ I) (y) :
    s.stamp M t y =
      work (M t) (act (s.film.F t y) (s.pulse false t y)) -
        s.dQ M t * s.P y * s.edge y * s.mass t y := by
  have hq : (s.pre t).shape.Q = (s.s t).Q :=
    congrArg PlaneKinematics.Shape.Q (l.shape_pre t ht)
  rw [stamp, patch, l.speed₀ ht, l.speed₂ ht, energy_eq hq]
  rfl

variable [Separated p]

lemma signal_wrap (wg : Wrap I g) : Wrap I (s.signal g) :=
  .mul (.const _) ((l.pulse_wrap false).tested wg).neg

lemma patch_wrap : Wrap I s.patch :=
  (l.frame_wrap.postAct (l.pulse_wrap false)).energyProfile
    (l.speed_wrap l.loopP) (l.speed_wrap l.loopEdge) (l.primed.wrap false)

lemma card_wrap (hm : NearlyInternalOn M I) : Wrap I (s.card M) :=
  .mul (.liftT (l.primed.clip_ni false))
    ((Wrap.liftT hm).mapPair l.patch_wrap (fun m p => (mᵀ * p).trace)
      (NearlyInternalOn.id.fst.transpose.matMul NearlyInternalOn.id.snd).trace)

/-- Adjoint projection reads the response coefficient. -/
lemma signal_total (wg : Wrap I g) : (s.response g).coeff = s.total (s.signal g) := by
  have ws := l.signal_wrap wg
  change s.coeff 1 _ = _
  rw [Rig.coeff, ite_eq_left rfl, div_eq_iff l.bridge_ne, total, mul_comm _ s.bridge,
    ← intervalIntegral_const_mul (l.avgNI ws) _]
  refine intervalIntegral_congr fun t ht => ?_
  rw [← intervalIntegral_const_mul (l.rowNI ws ht) _, source, noDiv_memory]
  have i := l.window ht
  refine ((l.tariff₁ i).projection ((l.primed.wrap false).loop i)
    ((noDiv_wrap wg).loop i) (fun _ => rfl)).trans (intervalIntegral_congr fun y _ => ?_)
  rw [← s.pulse_free]
  change -(harmonic 1).j * test _ (g t y) = s.bridge * s.signal g t y
  rw [signal, ← mul_assoc, mul_div_cancel₀ _ l.bridge_ne, mul_neg, neg_mul]

/-- Total pairing including clip. -/
lemma card_total :
    Stroke.pair s.start s.stop M (s.film.color (s.ray false)) = s.total (s.card M) := by
  refine intervalIntegral_congr fun t ht => ?_
  let c := s.clip false t
  let E : AsymptoticMatrix3 →ₗ[𝓡] 𝓡 :=
    c • (Matrix.traceLinearMap _ _ _).comp (LinearMap.mulLeft _ (M t)ᵀ)
  change ((M t)ᵀ * (c • intervalIntegral 0 1 (s.patch t))).trace = _
  rw [Matrix.mul_smul, Matrix.trace_smul]
  exact (intervalIntegral_lm (l.rowNI l.patch_wrap ht) E).symm

omit [Separated p] in
/-- The post-metric minus term is exactly stress work plus our divergences. -/
lemma measure (hm : NearlyInternalOn M I) {t} (ht : t ∈ I) (hz : (M t).trace = 0) (y) :
    test (s.pulse false t y) (act (s.dG M t y) (s.pulse false t y)) =
      ((s.stamp M t y + s.drift M t y : 𝓡) : 𝓒) := by
  rw [l.stamp_eq ht, drift, ← add_assoc, sub_add_cancel, s.pulse_spot]
  exact l.test_post (harmonic 1) hm ht hz y (s.fieldSpot false t y)

/-- Pointwise identity for post-metric source, with cross term displayed. -/
lemma signal_eq (hm : NearlyInternalOn M I) {t} (ht : t ∈ I) (hz : (M t).trace = 0)
    (a b : 𝓒) (y)
    (e : g t y = -act (s.dG M t y)
      (a • s.pulse true t y + (s.amp * b) • s.pulse false t y)) :
    s.signal g t y =
      ((harmonic 1).j / s.bridge) * a *
          test (s.pulse false t y) (act (s.dG M t y) (s.pulse true t y)) +
        b * ((s.stamp M t y + s.drift M t y : 𝓡) : 𝓒) := by
  have n : (harmonic 1).j ≠ 0 := (l.tariff₁ ht).toValid.j
  have c : ((harmonic 1).j / s.bridge) * s.amp = 1 := by
    rw [amp]; field_simp [l.bridge_ne]
  rw [signal, e, test_neg, neg_neg, act_add, act_mul, act_mul, test_add, test_smul, test_smul,
    l.measure hm ht hz, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, c, one_mul]

end Live
end Scene

/-!
## Calibrating the controlled correction

Using minus-wave measurement, stop boundary price, clip errors
and cross errors. The two mode weights multiply to inverse gain.
In particular the argument can use only pointwise prices on the
post-metric variation; the integrated comparison is made via
expressions already known NI.
-/

open scoped Prices Estimates Sharp.Rules

@[local trop_rule]
lemma test_fee (a b) : ‖test a b‖ ≤ ‖a‖ * ‖b‖ := by
  unfold test
  have q : ‖star a‖ ≤ ‖a‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (norm_star (a i)).trans_le (norm_le_pi_norm a i)
  trop [q]

attribute [local trop_rule] SeedResponse.norm_cEnergy

namespace Scene.Live
variable [p : Params] [Separated p]
variable {s : Scene} {I} (l : s.Live I)
variable {M : 𝓡 → AsymptoticMatrix3} {D : ℝ} {t : 𝓡}
include l

lemma dQ_fee (ht : t ∈ I) : ‖s.dQ M t‖ ≤ cap 811.7 * ‖M t‖ := by
  rw [l.dQ_eq ht]
  trop [l.Q_fee ht, l.X_fee ht]

lemma clock_fee (hm : NearlyInternalOn M I) (cm : ∀ t ∈ I, ‖M t‖ ≤ D) :
    ‖s.clock M s.stop‖ ≤ cap 811.7 * D :=
  norm_intervalIntegral_le_short ((l.nidQ hm).mono l.window) (l.short _ l.stop _ l.start)
    fun _ ht => (l.dQ_fee (l.window ht)).trans
      (mul_le_mul_of_nonneg_left (cm _ (l.window ht)) (Real.exp_pos _).le)

lemma stamp_fee (ht : t ∈ I) (y) :
    ‖s.stamp M t y‖ ≤ cap 811.9 * ‖M t‖ * (s.weight false t) ^ 2 := by
  rw [l.stamp_eq ht, mass, ← norm_algebraMap' 𝓒 (_ - _), map_sub, ← test_metric]
  trop [l.pulse_fee false ht y, l.frame_fee ht y, l.bed_price y,
    l.dQ_fee (M := M) ht, l.primed.bound false t ht y]

lemma clip_fee (ht : t ∈ I) (y) :
    ‖s.stamp M t y - s.card M t y‖ ≤ cap 811.9 * ‖M t‖ / ‖gain‖ := by
  rw [card]
  obtain ⟨u, c⟩ := l.primed.clip false t ht
  by_cases h : s.clip false t = 1
  · rw [h, one_mul, sub_self]; trop []
  trop [u, c h, l.stamp_fee (M := M) ht y]

variable (hm : NearlyInternalOn M I)
include hm

lemma drift_fee (cm : ∀ t ∈ I, ‖M t‖ ≤ D) :
    ‖s.total (s.drift M)‖ ≤ cap 811.9 * D / ‖gain‖ := by
  rw [l.drift_total hm]
  apply norm_intervalIntegral_le_unit (l.rowNI (l.boundary_wrap hm) right_mem_uIcc)
  intro y _
  unfold boundary mass
  trop [cm _ l.stop, l.clock_fee hm cm, l.bed_price y,
    l.primed.bound false _ l.stop y, l.primed.stop]

/-- The response coefficient reads the minus-wave stress up to cheap errors.
The source assumption `metric` in `Calibrated` matches `signal_eq`. -/
lemma calibration {g : Source} (wg : Wrap I g) (hz : ∀ t ∈ I, (M t).trace = 0) :
    (s.response g).Calibrated s.film I s.start s.stop s.duo g M
      (s.dG M) (cap 812.91) := by
  intro a b metric D pre post
  let target := cap 812 * D * max ‖a‖ ‖b‖ / ‖gain‖
  have err :
      ‖s.total (s.signal g) -
        b * ((s.total (s.card M) + s.total (s.drift M) : 𝓡) : 𝓒)‖ ≤ target := by
    have both := (l.card_wrap hm).add (l.drift_wrap hm)
    rw [l.add_total (l.card_wrap hm) (l.drift_wrap hm), l.scale_total b both]
    refine l.diff_total (l.signal_wrap wg) ((Wrap.const b).mul both.ofReal) fun t ht y => ?_
    -- Pointwise: minus term cancels except for clip error; plus costs little by wave weights.
    rw [l.signal_eq hm ht (hz t ht) a b y (metric t ht y), add_sub_assoc,
      ← mul_sub, ← map_sub, add_sub_add_right_eq_sub]
    trop [l.pulse_fee true ht y, l.pulse_fee false ht y, post t ht y, l.primed.bridge.1,
      (harmonic_audible le_rfl).loud.2, l.clip_fee (M := M) ht y, pre t ht]
  -- Now remove the drift as well.
  change ‖(s.response g).coeff -
    b * Stroke.pair _ _ M (s.film.color (s.ray false))‖ ≤ _
  rw [l.signal_total wg, l.card_total]
  rw [map_add, mul_add, ← sub_sub] at err
  trop [err, l.drift_fee hm pre, pre _ l.start]

end Scene.Live

end

/-!
## The velocity response

From scalar resilience, tuning, and resolvent calculus.
-/

namespace Scene.Live

lemma plays [Scale] [p : Params] [Separated p] {s : Scene} {I}
    (l : s.Live I) : s.Plays I where
  pair := l.pair
  energy h _ ht := l.energy h ht
  beat hn w := l.sounding hn w
  linear _ _ n w b w' := l.take_linear n w b w'
  works := l.works
  cal w _ h := l.calibration h.ni w

end Scene.Live

theorem velocityTheory : VelocityTheory where
  law := {
    tensor := Velocity.tensor
    shear := fun h _ ht => h.shear ht
    tuned := Velocity.tuned
    plays := fun h p => Scene.Live.plays ⟨h, p⟩
    still := fun h c w _ => Velocity.still h c w
  }

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
