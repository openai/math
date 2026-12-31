module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.VelocityResponse

/-!
# The two waves and their tensors; projection onto a wave

Synthesize the resonant rays (in Response's formulas take zero forcing,
use either scalar mode). Instantaneous work formula and tensor
identities; see `tensor` and `test_post`. Finally the adjoint argument
for measuring response to a source against a wave.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol
open Velocity

variable [Scale]

/-!
## Instantaneous work and shape readings

Test the physical work on the complex wave velocity against
a relative deformation variation `M`: this gives the same scalar
as testing the corresponding pulled metric variation against
label velocity. It reads only the transverse Gram variation.
-/

namespace Velocity

/-- Sesquilinear test, conjugating the first input. -/
def test (a b : VecC) := (star a) ⬝ᵥ b

/-- Twice the real part of `a* M a`. -/
def work (M : AsymptoticMatrix3) (a : VecC) :=
  2 * ((M *ᵥ (cre ∘ a)) ⬝ᵥ (cre ∘ a)) + 2 * ((M *ᵥ (cim ∘ a)) ⬝ᵥ (cim ∘ a))

lemma cre_test (a b) : cre (test a b) =
    (cre ∘ a) ⬝ᵥ (cre ∘ b) + (cim ∘ a) ⬝ᵥ (cim ∘ b) := by
  simp [-RCLike.star_def, test, dotProduct, cre_mul, Finset.sum_add_distrib]

lemma cim_test (a b) : cim (test a b) =
    (cre ∘ a) ⬝ᵥ (cim ∘ b) - (cim ∘ a) ⬝ᵥ (cre ∘ b) := by
  simp [-RCLike.star_def, test, dotProduct, cim_mul, sub_eq_add_neg, Finset.sum_add_distrib]

lemma map_act (L : 𝓒 →L[𝓡] 𝓡) (M a) : L ∘ act M a = M *ᵥ (L ∘ a) := by
  ext
  simp [act, Matrix.mulVec, dotProduct, cMat_apply, ← Algebra.smul_def]

lemma test_metric (M F : AsymptoticMatrix3) (a) :
    test a (act (Fᵀ * (M + Mᵀ) * F) a) = (work M (act F a) : 𝓒) := by
  have form (u v : AsymptoticVector3) :
      u ⬝ᵥ ((Fᵀ * (M + Mᵀ) * F) *ᵥ v) =
        (M *ᵥ (F *ᵥ v)) ⬝ᵥ (F *ᵥ u) + (M *ᵥ (F *ᵥ u)) ⬝ᵥ (F *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.add_mulVec, dotProduct_add, dotProduct_comm _ (M *ᵥ _),
      Matrix.dotProduct_mulVec _ Mᵀ, Matrix.vecMul_transpose]
  apply cext
  · simp only [cre_test, cre_ofReal, work, map_act, form, two_mul]
  · simp only [cim_test, cim_ofReal, map_act, form]
    exact sub_eq_zero.mpr (add_comm ..)

open PlaneKinematics Shape in
private lemma dgram_eval {g : Shape} (hg : g.Pos) (h : Shape) (r v : 𝓡) :
    g.dgram h (g.Q * r - g.η * (g.D * v), g.D * v) (g.Q * r - g.η * (g.D * v), g.D * v) =
      h.Q * (-r ^ 2 + v ^ 2) + 2 * g.D * h.η * (r * v) - 2 * (h.D / g.D) * g.Q * v ^ 2 := by
  dsimp only [dgram, bil, dgram11, dgram12, gram11, dgram22, gram12]
  field_simp [hg.1.ne', hg.2.ne']
  ring

private lemma map_u (L : 𝓒 →L[𝓡] 𝓡) (z : Spot) (t : State) (R : GramTriple) : L ∘ z.u t R =
    R.plane.leg (t.Q * L z.r - t.η * (t.D * L z.v), t.D * L z.v) := by
  ext
  simp only [Spot.u, Function.comp_apply, map_add, map_smul, map_sub, GramTriple.leg,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, GramTriple.plane_x, GramTriple.plane_y]
  rw [mul_comm (R.X _), mul_comm (R.Y _)]

/-- Velocity work in the shape variables. This is the quadratic form
of the transverse Gram variation on real and imaginary parts. -/
lemma power {R : GramTriple} (hr : R.Valid) {t : State} (hs : R.shape = t.1)
    {M : AsymptoticMatrix3} (hm : M.trace = 0) (z : Spot) :
    work M (z.u t R) = z.flux t (R.dshape M) := by
  simp only [work, map_u]
  rw [two_mul, ← hr.dgram hm, two_mul, ← hr.dgram hm, Spot.flux]
  dsimp only [State.Q, State.η, State.D, starRingEnd_apply]
  rw [← hs, dgram_eval hr.shape_pos, dgram_eval hr.shape_pos, cre_mul]
  simp only [cEnergy, cre_star, cim_star]
  ring

private lemma self (M : AsymptoticMatrix3) (u : AsymptoticVector3) :
    (Mᵀ * DifferentialLayer.odot u u).trace = 2 * ((M *ᵥ u) ⬝ᵥ u) := by
  rw [Stroke.trace_pair_odot, Matrix.add_mulVec, dotProduct_add,
    dotProduct_comm u (M *ᵥ u), Matrix.dotProduct_mulVec u Mᵀ, Matrix.vecMul_transpose, two_mul]

private lemma scaled (M : AsymptoticMatrix3) (u : AsymptoticVector3) (a b : 𝓡) :
    (Mᵀ * DifferentialLayer.odot (a • u) (b • u)).trace = a * b * (2 * ((M *ᵥ u) ⬝ᵥ u)) := by
  rw [Stroke.trace_pair_odot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    ← Stroke.trace_pair_odot, self, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Stress pairing: velocity work and a displacement correction. -/
lemma energy_eq {R : GramTriple} {Q} (hq : R.shape.Q = Q) (M : AsymptoticMatrix3) (u : VecC)
    (P W' : 𝓡) (f : 𝓒) :
    (Mᵀ * energy u ((P * Q) • R.X) ((W' * Q) • R.X) f).trace =
      work M u - (R.dshape M).Q * P * W' * cEnergy f := by
  subst Q
  have e : (R.dshape M).Q = -(R.shape.Q) ^ 2 * (2 * ((M *ᵥ R.X) ⬝ᵥ R.X)) := rfl
  rw [e, energy, mul_add, mul_add, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_add, self, self, Matrix.trace_smul, scaled, smul_eq_mul, work]
  ring

private lemma symmetric (u v : AsymptoticVector3) :
    (DifferentialLayer.odot u v)ᵀ = DifferentialLayer.odot u v := by
  simp [DifferentialLayer.odot, add_comm]

private lemma axial {d u v : AsymptoticVector3} (hu : u ⬝ᵥ d = 0) (hv : v ⬝ᵥ d = 0) :
    DifferentialLayer.odot u v *ᵥ d = 0 := by
  rw [DifferentialLayer.odot, Matrix.add_mulVec, GramTriple.outer_mulVec, GramTriple.outer_mulVec,
    hu, hv, zero_smul, zero_smul, zero_add]

/-- The tensor is symmetric transverse, and paired with a trace-free variation
reads exactly the spot load against its shape variation. -/
lemma tensor (z : Spot) {R : GramTriple} {t : State} (hr : R.Valid) (hs : R.shape = t.1) :
    (z.tensor t R)ᵀ = z.tensor t R ∧ z.tensor t R *ᵥ R.d = 0 ∧
    ∀ M : AsymptoticMatrix3, M.trace = 0 →
      (Mᵀ * z.tensor t R).trace = z.load t (R.dshape M) := by
  rw [Spot.tensor, smul_smul, smul_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp [energy, symmetric]
  · have p (a) : R.plane.leg a ⬝ᵥ R.d = 0 := by
      simp [GramTriple.leg, add_dotProduct, smul_dotProduct, hr.X_d, hr.Y_d]
    have q (a : 𝓡) : (a • R.X) ⬝ᵥ R.d = 0 := by rw [smul_dotProduct, hr.X_d, smul_zero]
    rw [energy, map_u, map_u, Matrix.add_mulVec, Matrix.add_mulVec,
      axial (p _) (p _), axial (p _) (p _), Matrix.smul_mulVec, axial (q _) (q _)]
    simp
  · intro M hm
    have hq : R.shape.Q = t.Q := congrArg PlaneKinematics.Shape.Q hs
    rw [energy_eq hq, power hr hs hm, Spot.load]

/-!
## Work through a shear

Use the same wave spot at pre- and post-shear shapes and triads.
The physical velocity is the same, since Y and η shear together;
the shape reading increments by just a term from shifting δη. -/

/-- Shift the η-coordinate, leaving the clock (unused) unchanged. -/
def after (t : State) (d : 𝓡) : State := (t.1.shift d, t.T)

/-- Real cross term (will also serve as a mass rate and as a flux in y). -/
def crossRate (z w : 𝓒) := 2 * cre (star z * w)

lemma flux_after (z : Spot) (t : State) (d : 𝓡) (h : PlaneKinematics.Shape) (δ) :
    z.flux (after t d) (h.shift δ) =
      z.flux t h + δ * crossRate z.r (t.D • z.v) := by
  rw [crossRate, mul_smul_comm, map_smul, smul_eq_mul]
  dsimp only [Spot.flux, State.D, State.Q, after, PlaneKinematics.Shape.shift,
    PlaneKinematics.Shape.Q, PlaneKinematics.Shape.η,
    PlaneKinematics.Shape.D, starRingEnd_apply]
  ring

lemma u_leg (z : Spot) (t : State) (R : GramTriple) :
    z.u t R = (t.Q • z.r) • cVec R.X + (t.D • z.v) • cVec (R.Y - t.η • R.X) := by
  ext
  simp only [Spot.u, cVec_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [Algebra.smul_def, map_sub, map_mul]
  ring

lemma u_after (z : Spot) (t : State) {d : 𝓡} {R R' : GramTriple}
    (hx : R'.X = R.X) (hy : R'.Y = R.Y + d • R.X) :
    z.u (after t d) R' = z.u t R := by
  have e : (after t d).η = t.η + d := rfl
  rw [u_leg, hx, hy, e, add_smul, add_sub_add_right_eq_sub, u_leg]
  rfl

end Velocity

namespace Scene.Ready
variable [Params] {s : Scene} {I} (h : s.Ready I) (p : Pitch) {t : 𝓡}
include h

/-- Label formula gives exactly this physical wave velocity. -/
lemma wave_speed (ht : t ∈ I) (y) (z : Spot) :
    act (s.film.F t y) (((s.desk p t).leg y).velocity z.r z.v 0) =
      z.u (s.s t) (s.pre t) := by
  rw [← u_after _ _ (h.post_X ..) (h.post_Y ht y), u_leg]
  have l := h.leg p ht y
  change act ((s.desk p t).leg y).F _ = _
  simp only [Leg.velocity, dot_zero, add_zero, smul_zero, zero_smul, act_add, act_mul,
    act_cVec, l.FA, l.FB]
  rfl

/-- Metric variation against a probe:
Eulerian work, plus the shear-clock variation term. -/
lemma test_post {M : 𝓡 → AsymptoticMatrix3}
    (hn : NearlyInternalOn M I) (ht : t ∈ I) (hz : (M t).trace = 0)
    (y) (z : Spot) :
    let a := ((s.desk p t).leg y).velocity z.r z.v 0
    test a (act (s.dG M t y) a) = ((
      work (M t) (act (s.film.F t y) a)
        + (s.W y * s.clock M t) * crossRate z.r ((s.s t).D • z.v)
      : 𝓡) : 𝓒) := by
  dsimp only [Scene.dG]
  rw [test_metric]
  congr 1
  have hz' : ((s.stroke y).carry s.start M t).trace = 0 :=
    ((h.stroke y).trace_carry h.start hn ht).trans hz
  have l := h.leg p ht y
  have hs : (s.post t y).shape = (after (s.s t) ((s.s t).T * s.W y)).1 := l.shape
  have hv : (s.post t y).Valid := l.t
  rw [h.wave_speed p ht y z, power (h.pre_valid ht) (h.shape_pre t ht) hz,
    ← u_after _ _ (h.post_X ..) (h.post_Y ht y), power hv hs hz', h.dshape hn ht, flux_after]

end Scene.Ready

/-!
## Synthesized rays

On unforced scalar modes the response formulas give the two
waves (seed included), and their energy tensors agree pointwise
with the geometry computed from the ports. Here also prove
their required bounds and the clip cut.
-/

section

namespace Velocity.Desk
variable (d : Desk)

/-- Pure wave velocity of a contour. -/
def free (f) := d.vel 0 0 f

lemma Valid.curl {d : Desk} (hd : d.Valid) {f} (lf : Loop f) (y) :
    Dz d.ζ (fun x => SeedResponse.dot d.tri.x (act (d.leg x).G (d.free f x))) y
      (d.p.j * SeedResponse.dot d.tri.y (act (d.leg y).G (d.free f y)) - d.bed.edge y * f y) := by
  have e := (hd.curl_iff (d.builds 0 0 f)).mp
    (hd.mixed (.const 0) (.const 0) lf).1 y
  rw [← funext (hd.rx (d.builds 0 0 f))] at e
  simpa [Desk.resid, free] using e

end Velocity.Desk

open scoped Estimates Prices Sharp.Rules
variable [p : Params]

namespace Velocity.Prices

@[scoped trop_rule]
lemma gain_rule (r : Rig) (t) : Trop.Trigger (r.gainAt t)
    (1 ≤ r.gainAt t ∧ r.gainAt t ≤ ‖gain‖) := by
  rw [norm_gain]
  exact Estimates.rise_range _ _

@[scoped trop_rule]
lemma plus_rule (r : Rig) (t) : r.weight true t = r.gainAt t / ‖gain‖ := rfl

@[scoped trop_rule]
lemma minus_rule (r : Rig) (t) : r.weight false t = (r.gainAt t)⁻¹ := rfl

end Velocity.Prices

open scoped Velocity.Prices

namespace Scene
variable (s : Scene)

/-- Label velocity in a ray. -/
def pulse (h) (t y) := ((s.ray h).z t y).1

/-- Transverse component in label coordinates. -/
def normal (h) (t y) := SeedResponse.dot s.tri.ky (s.pulse h t y)

abbrev station (t) := s.desk (harmonic 1) t

lemma pulse_free (h t) : s.pulse h t = (s.station t).free (s.mode h t) := by
  unfold pulse ray play
  rw [zero_memory]
  rfl

/-- The spot using the velocity formulas instead of the bare scalar resolvents. -/
def fieldSpot (h : Bool) (t y : 𝓡) : Spot :=
  ((s.station t).mix 0 0 (s.mode h t) y, (s.point h t y).2)

lemma pulse_spot (h t y) :
    s.pulse h t y =
      ((s.desk (harmonic 1) t).leg y).velocity (s.fieldSpot h t y).r (s.fieldSpot h t y).v 0 := by
  rw [pulse_free]
  rfl

namespace Live
variable {s} {I} (l : s.Live I) {t : 𝓡} [Separated p]
include l

lemma tariff₁ (ht : t ∈ I) : (s.station t).Tariff :=
  l.tariff (harmonic_audible le_rfl) ht

lemma pure (h) : s.Script I 1 0 (s.mode h) := by
  refine ⟨l.ready, le_rfl, .const _, l.primed.wrap h, by simp, ?_⟩
  intro t ht y
  refine (l.primed.eqn h t ht y).trans (congrArg _ (intervalIntegral_congr fun _ hu => ?_))
  rw [l.source_zero (harmonic_audible le_rfl).pitch
    (l.ord.uIcc_subset l.start ht hu), Pi.zero_apply, add_zero]

lemma pulse_wrap (h) : Wrap I (s.pulse h) := (l.pure h).voice_wrap

lemma normal_wrap (h) : Wrap I (s.normal h) :=
  .mixed (.const _) (l.pulse_wrap h)

lemma wave (h) : s.film.Wave I s.start (s.ray h) := by
  have g := l.pure h
  intro t ht y
  have k := g.beat ht y
  rw [show ((0 : Lag) t y).1 = 0 from rfl, zero_add, fundamental] at k
  refine ⟨k, g.Y ht y, ?_⟩
  have dv := (l.tariff₁ ht).curl ((l.primed.wrap h).loop ht) y
  rw [Dz, show (s.station t).ζ = 0 from s.zeta, zero_mul, sub_zero,
    ← s.pulse_free] at dv
  rw [← fundamental]
  exact dv

/-- Contour displacement increases at the transverse velocity. -/
lemma dmode (h) (ht : t ∈ I) (y) :
    HasDerivWithinAt (fun u => s.mode h u y) (s.normal h t y) I t :=
  ((hasDerivWithinAt_intervalIntegral l.ord ((l.normal_wrap h).time y) l.start ht).const_add
    (s.mode h s.start y)).congr
    (fun _ hu => (l.pure h).contour hu y) ((l.pure h).contour ht y)

lemma spot_eq (h) (ht : t ∈ I) (y) : s.fieldSpot h t y = s.point h t y := by
  simp only [fieldSpot, Desk.mix, Desk.port, (l.tariff₁ ht).direct_zero (.inl rfl),
    (l.tariff₁ ht).direct_zero (.inr rfl), zero_sub]
  rfl

/-- The synthesized wave energy gives the tensor of the predicted spot. -/
lemma energy (h) (ht : t ∈ I) (y) :
    SeedResponse.energy (act (s.film.F t y) (s.pulse h t y)) (s.film.v t y) (s.film.v'' t y)
      (s.mode h t y) = (s.point h t y).tensor (s.s t) (s.pre t) := by
  rw [s.pulse_spot, l.wave_speed _ ht, l.spot_eq h ht,
    l.speed₀ ht, l.speed₂ ht, Spot.tensor, smul_smul, smul_smul]
  rfl

lemma pulse_fee (h) (ht : t ∈ I) (y) :
    ‖s.pulse h t y‖ ≤ cap 811.83 * s.weight h t := by
  have cf := l.primed.bound h t ht
  have w : 0 ≤ s.weight h t := by cases h <;> trop []
  rw [s.pulse_free]
  exact ((l.tariff₁ ht).velocity_fee (b := 0) (h := 0) (by intro; simp; trop [w])
    (by intro; simp; trop [w]) (.const _) (.const _) ((l.primed.wrap h).loop ht) cf y).trans
    (by trop [w])

/-- To price pressure one also needs the launch. On the increasing ray this still
gives the desired weight-price; on the decreasing ray use `pulse_fee` for velocity. -/
lemma pair_fee (h) (ht : t ∈ I) (y) :
    ‖(s.ray h).z t y‖ ≤ cap 811.83 * max (s.weight h t) (s.weight h s.start) := by
  let W := max (s.weight h t) (s.weight h s.start)
  let C := cap 811.72 * W
  have w : 0 ≤ W := by dsimp [W]; cases h <;> trop []
  have pos : 0 ≤ C := mul_nonneg (Real.exp_pos _).le w
  refine ((l.pure h).play_fee ht (C := C) ?_ ?_ ?_ ?_ y).trans (by trop [w])
  · intro; simpa using pos
  · rw [zero_memory]; intro; simpa using pos
  · exact fun x => (l.primed.bound h t ht x).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.exp_pos _).le)
  · exact fun x => (l.primed.bound h _ l.start x).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.exp_pos _).le)

lemma launch_fee (h y) : ‖(s.ray h).m y‖ ≤ cap 811.83 * s.weight h s.start :=
  (l.seat_fee (l.primed.wrap h) (l.primed.bound h _ l.start) y).trans (by cases h <;> trop [])

lemma amp_fee : ‖s.amp‖ ≤ cap 801 := by
  rw [amp]
  trop [l.primed.bridge.2, (harmonic_audible le_rfl).loud]

lemma pair :
    s.duo.Pair s.film I s.start (fun t => Real.log (s.gainAt t)) (cap 811.9) := by
  have exp (x) : Real.exp (Real.log (s.gainAt x)) = s.gainAt x :=
    Real.exp_log (by trop [])
  constructor
  · exact l.wave true
  · exact l.wave false
  · exact fun x hx y => (l.pair_fee true hx y).trans (by trop [exp x, l.primed.start])
  · exact fun x hx y => (l.primed.bound true x hx y).trans (by trop [exp x])
  · exact fun y => (l.launch_fee true y).trans (by trop [l.primed.start])
  · exact fun x hx y => (l.pair_fee false hx y).trans (by trop [])
  · exact fun x hx y => (l.pulse_fee false hx y).trans (by trop [exp x])
  · exact fun x hx y => (l.primed.bound false x hx y).trans (by trop [exp x])
  · exact fun y => (l.launch_fee false y).trans (by trop [])
  · exact fun x hx => (l.primed.clip true x hx).1.trans (by trop [])
  · intro x hx ne
    rw [← Real.exp_le_exp, exp]
    trop [(l.primed.clip true x hx).2 ne]
  · exact l.amp_fee.trans (by trop [])

end Live
end Scene

end

/-!
## Velocity projection identity

Against a free wave, projecting the displacement source by the
charge pairing is equivalent to testing the original momentum input
against velocity (divergence input zero). This uses the two port
resolvents as exact adjoints of one another.
-/

namespace Velocity

lemma test_add (a b c) : test a (b + c) = test a b + test a c := dotProduct_add ..

lemma test_smul (a z b) : test a (z • b) = z * test a b := dotProduct_smul ..

lemma test_neg (a b) : test a (-b) = -test a b := dotProduct_neg ..

lemma test_leg (l : Leg) (r v b) :
    test (l.velocity r v 0) b = l.Q * star r * SeedResponse.dot l.A b +
      l.D * star v * SeedResponse.dot l.B b := by
  simp only [test, Leg.velocity, dot_zero, add_zero, smul_zero, zero_smul, star_add,
    star_smul, star_cVec, add_dotProduct, smul_dotProduct]
  simp only [Algebra.smul_def]
  rfl

namespace Desk
variable (d : Desk)

/-- Before moving the resolvent: wave charge times the resolvent response in this slot. -/
def input (f : Row) (b : Ink) (σ : 𝓡) (y) :=
  star (d.bed.charge f y) * d.direct b 0 σ y

/-- After moving the resolvent: opposite wave resolvent times the input message. -/
def output (f : Row) (b : Ink) (σ : 𝓡) (y) :=
  star (d.res (-σ) (d.bed.charge f) y) * d.message b 0 σ y

def combine (p m : Row) (y) :=
  (d.s.D * cI / 2) * (p y + m y)

lemma input_eq (f b y) :
    d.combine (d.input f b 1) (d.input f b (-1)) y =
      star (d.bed.charge f y) * d.source b 0 y := by
  simp only [combine, input, source, amplitudes, Algebra.smul_def]
  ring

namespace Valid
variable {d} (hd : d.Valid) {f : Row} {b : Ink}
include hd

lemma output_eq (hb : ∀ y, (b y).2 = 0) (y) :
    d.combine (d.output f b 1) (d.output f b (-1)) y =
      -d.p.j * test (d.free f y) (b y).1 := by
  rw [free, Desk.vel, show ((0 : Ink) y).1 = 0 by rfl, test_leg]
  let u := d.res 1 (d.bed.charge f) y
  let v := d.res (-1) (d.bed.charge f) y
  simp [-RCLike.star_def, combine, output, Desk.message, M, N, hb, mix, port,
    hd.direct_zero (.inl rfl), hd.direct_zero (.inr rfl), amplitudes]
  -- In terms of u,v. To match the A leg use k = ν Q/D.
  have e : d.s.D * (cI * cI) * d.ik = -(d.p.j * d.s.Q) := by
    have n : (d.s.D : 𝓒) ≠ 0 := (hd.leg y).cdn
    rw [cI_mul_cI, d.ik_eq, map_div₀]
    field_simp
  rw [show (d.leg y).Q = d.s.Q from rfl, show (d.leg y).D = d.s.D from rfl]
  linear_combination (star v - star u) / 2 * SeedResponse.dot (d.leg y).A (b y).1 * e

variable (lf : Loop f) (lb : Loop b)
include lf lb

private lemma transfer {σ} (s : sign σ) :
    NearlyInternal (d.input f b σ) ∧ NearlyInternal (d.output f b σ) ∧
      intervalIntegral 0 1 (d.input f b σ) = intervalIntegral 0 1 (d.output f b σ) := by
  have ns : sign (-σ) := by rcases s with rfl | rfl <;> simp [sign]
  have m := hd.message lb (h := 0) (.const _) σ
  have c := hd.charge lf
  have a := hd.law ns
  have e := a.adj c m
  rw [neg_neg] at e
  exact ⟨c.ni.star.mul ((hd.law s).loop m).ni,
    (a.loop c).ni.star.mul m.ni, e.symm⟩

/-- Project the source against a contour (free velocity, i.e., zero forcing). -/
lemma projection (hb : ∀ y, (b y).2 = 0) :
    d.bed.pair f (d.source b 0) = intervalIntegral 0 1
      (fun y => -d.p.j * test (d.free f y) (b y).1) := by
  have ic {p m} (hp : NearlyInternal p) (hm : NearlyInternal m) :
      intervalIntegral 0 1 (d.combine p m) = (d.s.D * cI / 2) *
        (intervalIntegral 0 1 p + intervalIntegral 0 1 m) := by
    have np := hp.mono (subset_univ (uIcc 0 1))
    have nm := hm.mono (subset_univ (uIcc 0 1))
    rw [← intervalIntegral_add np nm]
    exact intervalIntegral_const_mul (np.add nm) _
  have p := hd.transfer lf lb (.inl rfl)
  have m := hd.transfer lf lb (.inr rfl)
  calc d.bed.pair _ _
      = intervalIntegral 0 1 (d.combine (d.input f b 1) (d.input f b (-1))) :=
        intervalIntegral_congr fun _ _ => (d.input_eq ..).symm
    _ = intervalIntegral 0 1 (d.combine (d.output f b 1) (d.output f b (-1))) := by
      rw [ic p.1 m.1, ic p.2.1 m.2.1, p.2.2, m.2.2]
    _ = _ := intervalIntegral_congr fun _ _ => hd.output_eq hb _

end Valid
end Desk

end Velocity

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
