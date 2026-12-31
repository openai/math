module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Panels
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Binding
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Realizes
public import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.LiftingToModelOperators
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Visits
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Wind for the pressure and calibration rigs

Assemble the atmospheric extension steps.

* `Vent.choose`: extend regular and singular inputs (cf. Paper III §RW.e).
* `gusts`: at active label samples, an extension of proxy data
  reads exactly the prescribed Col wind. This needs core agreement
  and clearance during singular observation; no singular charge
  is needed before then.
* `atmosphere`:
  * the baseline's coefficient lines;
  * the geometric agreement, including that the singular source
    does **not** contribute on the closed reading ball;
  * all solver and model bills for the tests. These winds (including
    their discrepancies) use no rough-part cost. The base atmosphere
    is admitted thanks to its sharply discounted difference with
    nominal. For pressure the physical change wind itself may be
    taken as model wind; for calibration a panel wind models itself
    or models a turn wind.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl
open Analysis.AsymptoticField ChamberPackets IV LayerGeneration Experiment

open scoped FastCol FastVector FastRealJet ContDiff
open Set Filter Topology _root_.MeasureTheory
open AmbientField (Louver P)
open AmbientField.Basin (high)

/-!
## Choosing the pressure extensions

One velocity operator deals with both families:

* Use the same regular, singular and pole-filling formulas as in
  the atmosphere extensions of Paper IV. Note conversion from the
  parent velocity unit of the singular coefficients.
* The spout takes care of spatial variation and the pole cutoff.
  Here it gives a Lipschitz family of time-dependent maps from
  coefficient pairs to the (Banach) velocity space.
* `primitive` uses this family as the test in the weak accuracy of
  the coefficient proxy. We can then pay the spatial variation
  *after* temporal integration, just on the resulting element of
  velocity space.
-/

namespace Vent

section
variable [Params] [Scale]

def position (i : ℕ) (t : ℝ) : AmbientField.Raw.Position := (1, FrameRegistration.Raw.center i t)

def drift (i : ℕ) : AmbientField.Basin.high.Raw i →ₗ[ℝ] VF :=
    ⟨⟨fun v => v, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable [AmbientField.Louver]

/-- Periodic extensions via the spout, in Gevrey velocity norm. -/
public def operator (i : ℕ) (t : ℝ) : Ports₂ →L[ℝ] AmbientField.Basin.high.Raw i :=
  let w := Louver.spout i
  (w.reg .wide AmbientField.Basin.high).comp (ContinuousLinearMap.fst ..) +
  (w.pole (position i t)).comp ((index i).n⁻¹ • ContinuousLinearMap.snd ℝ Port Port)

theorem formula (i t g) :
    operator i t g = (Louver.spout i).reg .wide AmbientField.Basin.high g.1 +
      (Louver.spout i).pole (position i t) ((index i).n⁻¹ • g.2) :=
  rfl

public class Valid [Vent] : Prop where
  read (i t g) : duct i t g = operator i t g

def piping (i : ℕ) : Duct := fun t => (drift i).comp (operator i t).toLinearMap
end

public theorem choose : WStep (AmbientField.Louver) (Vent : Valid) := by
  filter_upwards with _
  intro _ _
  let v : Vent := ⟨piping⟩
  exact ⟨v, ⟨fun _ _ _ => rfl⟩⟩

variable [p : Params] [Scale]

variable [AmbientField.Louver]

/-- Operator estimates, in the high velocity space. We do not freeze
the center before cavity; the raw spout is uniformly charged even so. -/
structure Vanes (i : ℕ) : Prop where
  size (t) : ‖operator i t‖ ≤ PhysicalCascade.big 550 i
  lip (t s) : ‖operator i t - operator i s‖ ≤ PhysicalCascade.big 550 i * |t - s|

variable {i : ℕ}

omit [AmbientField.Louver] in
lemma axis (t s : ℝ) :
    ‖position i t - position i s‖ ≤ dist ((index i).pole t) ((index i).pole s) := by
  rw [dist_eq_norm, Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖(1 : ℝ) - 1‖ ≤ _
    rw [sub_self, norm_zero]; exact norm_nonneg _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact PiLp.norm_apply_le ((index i).pole t - (index i).pole s)

lemma vanes [Separated p] [Funded i]
    (h : (Louver.spout i).Good) (hn : 2 ≤ (index i).n)
    (hc : ∀ t s, dist ((index i).pole t) ((index i).pole s) ≤ PhysicalCascade.big 546 i * dist t s) :
    Vanes i := by
  have hB := (scalePower_pos (p.B 550) i).le
  constructor
  · intro t
    refine ContinuousLinearMap.opNorm_le_bound _ hB (fun g => ?_)
    rw [formula]
    bank [h.reg_fee .wide AmbientField.Basin.high, h.pole_fee (position i t), hn, Prod.norm_def g]
  intro t s
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (abs_nonneg _)) (fun g => ?_)
  rw [sub_apply, formula, formula, add_sub_add_left_eq_sub, ← sub_apply]
  have lip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.motion.smooth.differentiable one_ne_zero z) (fun z _ => h.motion.fee z)
    (Set.mem_univ (position i s)) (Set.mem_univ (position i t))
  refine (ContinuousLinearMap.le_of_opNorm_le _ lip _).trans ?_
  have ax := (axis t s).trans (hc t s)
  rw [Real.dist_eq] at ax
  bank [ax, hn, Prod.norm_def g, abs_nonneg (t - s)]

end Vent

namespace Rig

/-- Agreement on the core, even in the filling annulus. -/
def Unfolded [Params] {u : Index} (R : Rig u) :=
  ∀ t g x, ‖x‖ ≤ R.B.R → R.duct t g x =
    R.B.regular g.1 x + g.2.fill (2 * R.B.r) ((R.B.n / R.B.R) • (x - R.B.o t))

end Rig

namespace Vent

open AmbientField.Raw (rim)

variable [p : Params] [Scale] [AmbientField.Louver]

lemma unfolded {i : ℕ} (h : (Louver.spout i).Good)
    (R : Rig (index i)) (hv : ∀ t g, R.duct t g = operator i t g) :
    R.Unfolded := by
  intro t g x hx
  have hm : ‖x‖ ≤ rim i * R.B.R :=
    hx.trans (le_mul_of_one_le_left (scalePower_pos ..).le
    (one_le_scalePower (p.S_pos _).le i))
  rewrite [hv, formula, SolX.add_apply,
    (h.per_reg .wide AmbientField.Basin.high g.1).core hm]
  refine congrArg (R.B.regular g.1 x + ·) ?_
  rewrite [(h.per_pole _).core ?_ hm]
  swap; · show |(1 : ℝ) - 1| ≤ _; norm_num
  have hr : 2 * R.B.r = FrameRegistration.Raw.unitFill i := mul_div_cancel₀ _ (by norm_num)
  rewrite [hr]
  dsimp only [AmbientField.Raw.fitted]
  rewrite [show WithLp.toLp 2 (position i t).2 = R.B.o t from rfl,
    show (position i t).1 = 1 from rfl, show FrameRegistration.Raw.rc i = R.B.R from rfl,
    show Age.R.n i = R.B.n from rfl, show (index i).n = R.B.n from rfl]
  rewrite [div_one, one_smul, smul_smul, ← div_eq_inv_mul, VJet.fill, map_smul, smul_inv_smul₀]
  · rfl
  · exact (Age.R.good _).pos.ne'

end Vent

namespace Vent

variable [p : Params] [Scale] {i : ℕ}

abbrev loss (i k) := SolX.fee k (AmbientField.Basin.high.radius i)

lemma bc (v : AmbientField.Basin.high.Raw i) {M : ℝ} (h : ‖v‖ ≤ M) (k) :
    bcNorm k v ≤ loss i k * M := by
  calc
    _ = ‖v.toSol k‖ := (SolX.norm_eq _).symm
    _ ≤ loss i k * ‖v‖ := v.norm_toSol_gev (scalePower_pos ..) _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (SolX.fee_pos ..).le

variable [AmbientField.Louver]

def breeze (i : ℕ) (g : ℝ → Ports₂) : VX.Field :=
  fun t => operator i t (g t)

lemma sol (i g t) : coordDivergence (breeze i g t) = 0 :=
  funext (operator i t (g t)).div

namespace Vanes

lemma cheap (v : Vanes i) (t) {c} {M : ℝ} (h : ‖c‖ ≤ M) :
    ‖operator i t c‖ ≤ PhysicalCascade.big 550 i * M :=
  ((operator i t).le_opNorm c).trans (mul_le_mul (v.size t) h (norm_nonneg _) (scalePower_pos ..).le)

lemma continuous (v : Vanes i) : Continuous (operator i) := by
  apply LipschitzWith.continuous (K := ⟨PhysicalCascade.big 550 i, (scalePower_pos ..).le⟩)
  exact LipschitzWith.of_dist_le_mul fun s t => by rw [dist_eq_norm, Real.dist_eq]; exact v.lip s t

variable {g f : ℝ → Ports₂}

lemma climate (v : Vanes i)
    (hm : AEStronglyMeasurable g volume) {M} (hb : ∀ t, ‖g t‖ ≤ M) (I k) :
    MeasPer k (AmbientField.P i) (breeze i g) I := by
  refine ⟨fun t _ => ⟨contDiff_infty.mp (operator i t (g t)).smooth k, (operator i t (g t)).per⟩,
    ⟨_, fun t _ => bc _ (v.cheap t (hb t)) k⟩, fun x => ?_⟩
  have app := (v.continuous.comp (continuous_fst (Y := Ports₂))).clm_apply continuous_snd
  exact (((SolX.eval x).continuous.comp app).comp_aestronglyMeasurable
    (aestronglyMeasurable_id.prodMk hm)).restrict

lemma regular (v : Vanes i) (hc : Continuous g) (a b) :
    CxRPer ∞ (AmbientField.P i) (breeze i g) (Icc a b) := by
  let q t := operator i t (g t)
  have qc : Continuous q := v.continuous.clm_apply hc
  let w := Cad.mk _ ((IsCad.clamp a b).map qc)
  refine ((SmTime.ofGev (scalePower_pos ..) 0 w).cxr.mono
    (subset_univ (Icc a b))).congr fun t ht => ?_
  change ⇑(q t) = ⇑(q (min b (max a t)))
  rw [max_eq_right ht.1, min_eq_right ht.2]

variable [Separated p]

lemma operator_jet_bound [Funded i] (v : Vanes i) (t c k) :
    JetBoundOn k 2 (PhysicalCascade.big 510 i)⁻¹ (operator i t c) univ
      (PhysicalCascade.big 550 i * ‖c‖) :=
  ((operator i t c).gevOn k |>.shrink (by bank [])).weaken (v.cheap t le_rfl)

lemma norm [Funded i] (v : Vanes i) (t c) :
    bcNorm 4 (operator i t c) ≤ PhysicalCascade.big 556 i * ‖c‖ := by
  refine (bc _ (v.cheap t le_rfl) _).trans ?_
  rw [loss, SolX.fee, show Nat.factorial 4 = 24 from rfl]
  norm_num
  bank []

/-- The moving Lipschitz test, into the velocity space.
The Bochner discrepancy pays the spatial norm after integration. -/
lemma primitive [Funded i] (v : Vanes i) {s t}
    (h : Weak (PhysicalCascade.big 995 i) (PhysicalCascade.big 1001 i)⁻¹ s t g f) :
    bcNorm 1 (fun x => ∫ a in s..t, breeze i f a x - breeze i g a x)
      ≤ (PhysicalCascade.big 998 i ^ 20)⁻¹ := by
  have : CompleteSpace (AmbientField.Basin.high.Raw i) := SolX.complete (scalePower_pos ..) _
  obtain ⟨hg, hf, hdiff⟩ := h (operator i)
    (fun a _ => by bank [v.size a]) (fun a _ b _ => by bank [v.lip a b])
  have raw : (fun x => ∫ a in s..t, breeze i f a x - breeze i g a x) =
      ⇑(∫ a in s..t, operator i a (f a) - operator i a (g a)) :=
    funext fun x => (SolX.eval x).intervalIntegral_comp_comm (hf.sub hg)
  rw [norm_sub_rev, ← intervalIntegral.integral_sub hf hg] at hdiff
  rewrite [raw]
  refine (bc _ hdiff 1).trans ?_
  simp only [loss, SolX.fee, Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
  bank []

lemma proxy [Funded i] (v : Vanes i) (s : VX.Schedule)
    (hs : s.I ⊆ Icc 0 (index i).E) (hl : s.L = AmbientField.P i)
    (h : WeakProxy (index i) g f) :
    ChamberPersistence.Proxy (bills i) s (breeze i g) ((bills i).a 998) (breeze i f) := by
  constructor
  · rw [hl]; exact v.regular h.continuous _ _
  · intro t _ x
    have cheap := v.cheap t (M := PhysicalCascade.big 691 i) (h.bound t)
    refine ((operator i t (f t)).norm_apply_le x).trans (cheap.trans ?_)
    show _ ≤ PhysicalCascade.big 955 i
    bank []
  · refine ⟨le_rfl, ?_⟩
    show PhysicalCascade.big 998 i ≤ Real.exp (PhysicalCascade.big 700 i ^ ((1 : ℚ) : ℝ))
    rw [Rat.cast_one, Real.rpow_one]
    bank []
  · exact fun t ht => v.primitive (h.weak _ (hs ⟨le_rfl, ht.1.trans ht.2⟩) t (hs ht))

end Vanes
end Vent

/-! ## Temporal proxy crossing -/

section
wvariable Scenery Cage.Cloud Cache Premiere Width FourierSynthesis.Machine
wvariable ReturnCalibration.Coupon ReturnCalibration.Coins AmbientField.TrajectoryColumnBounds Anchor Vent Opening

lemma span {i} (h : (rig i).Layout) : (rig i).s.I ⊆ Icc 0 (index i).E :=
  fun _ ht => ⟨le_trans (by norm_num) (h.early.trans ht.1), ht.2.trans_eq h.span.2.2.1⟩

wvariable Vent.Valid

lemma release (i g) : (rig i).wind g = Vent.breeze i g :=
  funext fun _ => Vent.Valid.read ..

end

section
open PressureFeedback Slot
open AmbientField.Vent (reg pole)
open VX.Theater (scene)

variable [Params] [Scale]

abbrev position (t : 𝓡) : AmbientField.Position := (1, center t)

lemma clear {t y} (hy : AmbientField.TrajectoryColumnBounds.clearance t y) (ht : 1 ≤ t) :
    AmbientField.Vent.clear (position t) y := by
  rewrite [AmbientField.Vent.clear, position, one_smul, norm_smul,
    ← div_lt_iff₀' (norm_pos_iff.mpr Nscl_pos.ne'), div_right_comm, ← norm_div]
  exact hy ht

variable [AmbientField.Vent] [LocalProgram.Clock]
variable {g f : RepresentativeSequence (ℝ → Ports₂)} {H J : Ports.Line} {m : ℝ}

abbrev current (H J : Ports.Line) (t : 𝓡) : AmbientField.Basin.high.Vel :=
  reg .wide AmbientField.Basin.high
    (H t) + pole (position t) (J t)

lemma match_current [HarmonicTransfer.FarApart] [HarmCol] [AmbientField.Vent.Law]
    (a : Tuning g f H J m) {t y} (hy : ‖y‖ ≤ 1) (hc : AmbientField.TrajectoryColumnBounds.clearance t y) :
    AmbientField.Basin.high.hear (current H J t) y =
      (PressureCalendar.wideWind H + PressureCalendar.singWind J) (t, y) := by
  rw [current, AmbientField.Basin.hear_add, Pi.add_apply, AmbientField.direct_read _ hy,
    AmbientField.sing_read _ _ hy]
  · rfl
  · exact or_iff_not_imp_right.mpr fun h => clear hc (a.supportJ h).1.le

variable [AmbientField.Louver] [Louver.Tracks]

lemma represents_current (a : Tuning g f H J m) {T t} (ht : Represents T t) :
    Represents (fun i => Vent.operator i (T i) (f i (T i))) (current H J t) := by
  have hl : Represents (fun i => Vent.position i (T i)) (position t) :=
    ⟨Represents.one, represents_pole ht⟩
  exact ((Louver.Tracks.reg _ _).rep (a.repH ht)).add
    (Louver.Tracks.pole hl (a.repJ ht))

variable [HarmCol] [HarmonicTransfer.FarApart] [AmbientField.Vent.Law]
wvariable Vent.Valid Geometry

lemma wind (a : Tuning g f H J m)
    (faces : PressureCalendar.Faces scene
      (.air (PressureCalendar.wideWind H + PressureCalendar.singWind J))) :
    Cargo.Invitation.Winds scene Scenery.f
      (.air (PressureCalendar.wideWind H + PressureCalendar.singWind J))
      (fun i => (rig i).wind (f i)) := by
  intro T t Y ht x hx y hy
  have hs : ‖y‖ ≤ 1 ∧ AmbientField.TrajectoryColumnBounds.clearance t y :=
    Geometry.active (Geometry.within ht) x hx _
  have h : VRep (fun i => (rig i).wind (f i) (T i) (Y i))
    (AmbientField.Basin.high.hear (current H J t) y) := by
    simp_rw [release]
    exact AmbientField.Basin.high.represents_hear (represents_current a ht.1) hy
  rw [match_current a hs.1 hs.2] at h
  constructor
  · intro he
    rw [← faces.front t y he]
    exact h
  · exact fun _ => h

end

public theorem gusts [HarmCol] :
    WStep (HarmonicTransfer.FarApart Vent.Valid Louver.Oiled Geometry LocalProgram.Clock
      AmbientField.Vent.Law Louver.Tracks)
      (: Blowing) := by
  filter_upwards
  intros
  constructor
  intro g f H J m a faces
  refine ⟨?_, wind a faces⟩
  filter_upwards [eventually_funded, Geometry.layout, Louver.Oiled.good, a.proxy]
    with i _ h hv hp
  rw [release, release]
  exact (Vent.vanes hv (index i).two_n h.pole_lip).proxy _ (span h) h.length hp

/-! ## Spatial agreements -/

open AmbientField.Print (Roll)

namespace Rig.Layout

variable [p : Params] [Scale] {i : ℕ} {R : Rig (index i)}

lemma npos : 0 < R.B.n := (Age.R.good _).pos

lemma layer {t x} (l : R.Layout) (hx : x ∈ R.B.layer t) :
    ‖x‖ ≤ R.B.R ∧ 2 * R.B.aperture < ‖x - R.B.o t‖ := by
  rw [← dist_eq_norm]
  exact ⟨hx.1.le.trans (half_le_self l.size.radius.le),
    (mul_le_mul_of_nonneg_right (by norm_num) R.aperture_pos.le).trans_lt hx.2⟩

lemma little (l : R.Layout) : R.B.aperture ≤ R.B.R / 2 := by
  unfold Bench.aperture
  gcongr
  · exact l.size.radius.le
  · exact mul_le_of_le_one_left l.size.radius.le (l.size.aperture.2.trans (by norm_num))
  · exact l.size.n_ge

lemma near {t x} (l : R.Layout) (ht : t ∈ R.B.obs)
    (hx : x ∈ Metric.closedBall (R.B.o t) R.B.aperture) : ‖x‖ ≤ R.B.R := by
  refine (norm_le_norm_add_norm_sub (R.B.o t) _).trans ?_
  rw [norm_sub_rev, ← dist_eq_norm]
  refine (add_le_add (l.size.o_size t ht) (hx.trans l.little)).trans ?_
  linarith only [l.size.radius]

lemma factor (l : R.Layout) (y : R3) :
    ‖(R.B.n / R.B.R) • y‖ = R.B.r * (‖y‖ / R.B.aperture) := by
  rw [norm_smul, Real.norm_of_nonneg (div_pos npos l.size.radius).le, Bench.aperture]
  field_simp [npos.ne', R.ratio_pos.ne', l.size.radius.ne']

lemma wide (l : R.Layout) (u : R.Unfolded) : R.Wide := by
  intro t _ h x hx
  rw [u _ _ _ (hx.trans (half_le_self l.size.radius.le))]
  simp only [VJet.fill, map_zero, add_zero]

variable [HarmFrame]

lemma away (l : R.Layout) (u : R.Unfolded) (t g)
    {x} (hx : x ∈ R.B.layer t) :
    R.duct t g x = R.B.regular g.1 x + R.B.exterior g.2 t x := by
  rw [u _ _ _ (l.layer hx).1, VJet.fill_outer _ (mul_pos (by norm_num) R.ratio_pos)]
  · rfl
  rw [l.factor, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ R.aperture_pos).mpr (l.layer hx).2.le) R.ratio_pos.le

lemma ball (l : R.Layout) (u : R.Unfolded) {t} (ht : t ∈ R.B.obs)
    (g) {x} (hx : x ∈ Metric.closedBall (R.B.o t) R.B.aperture) :
    R.duct t g x = R.B.regular g.1 x := by
  rw [u _ _ _ (l.near ht hx), VJet.fill_zero _ (mul_pos (by norm_num) R.ratio_pos), add_zero]
  rw [l.factor, mul_div_cancel_left₀ _ (by norm_num), ← dist_eq_norm]
  exact mul_le_of_le_one_right R.ratio_pos.le ((div_le_one R.aperture_pos).mpr hx)

end Rig.Layout

/-! ## Solver and model tests -/

namespace Rig.Layout

variable [p : Params] [Scale] {i : ℕ} {R : Rig (index i)}
variable (l : R.Layout)
include l

lemma length_pos : 0 < R.s.L := l.length.trans_gt (scalePower_pos ..)

lemma before : R.s.a ≤ AmbientField.untilTime i := by
  refine l.span.1.trans ?_
  show 0.30 - 8 * (PhysicalCascade.cash 208 i)⁻¹ ≤ _
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num)
    (inv_pos_of_pos (scalePower_pos ..)).le) _

lemma wake : R.s.I ⊆ PhysicalCascade.wakes i :=
  fun _ ht => ⟨l.early.trans ht.1, ht.2.trans_eq l.span.2.2.1⟩

variable {w : VX.Field} {m : ℝ}

lemma regular (h : Roll i w m) : CxRPer ∞ R.s.L w R.s.I :=
  CxPer.cxRPer ⟨cxOn_of_contDiff h.smooth, fun _ _ => by rw [l.length]; exact h.per _⟩
    l.length_pos isCompact_Icc

lemma times : R.B.times = R.s.I := by
  show Icc R.s.a (index i).E = Icc R.s.a R.s.b
  rw [l.span.2.2.1]

/-- During observation the narrow port is silent. Like disturbance
winds, the baseline is an incident potential field on the layer. -/
lemma layer_pot [HarmFrame] [HarmTheory] (u : R.Unfolded)
    (τ : R.Tapered) {t} (ht : t ∈ R.B.obs) : IsPotentialOn (R.H t) (R.B.layer t) := by
  obtain ⟨_, g, -, -, spec⟩ := τ
  have ht' : t ∈ R.s.I := l.times ▸
    show t ∈ R.B.times from ⟨l.size.early.le.trans ht.1, ht.2⟩
  obtain ⟨e, off, -⟩ := spec t ht'
  rw [e, off ht.1, map_zero, zero_add]
  intro x hx
  have h : IsPotentialAt (fun y =>
      R.B.regular (g t).2.1 y + R.B.exterior (g t).2.2 t y) x := by
    refine (IsPotentialAt.comp_smul (VJet.pot_eval _ _)).add ?_
    unfold Bench.exterior
    simp_rw [sub_eq_neg_add]
    refine IsPotentialAt.comp_add_left (IsPotentialAt.comp_smul (VJet.pot_outer _ ?_))
    rw [← sub_eq_neg_add]
    refine smul_ne_zero (div_pos npos l.size.radius).ne' (norm_pos_iff.mp ?_)
    exact (mul_pos (by norm_num) R.aperture_pos).trans (l.layer hx).2
  have op : IsOpen (R.B.layer t) :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  apply h.congr
  filter_upwards [op.mem_nhds hx] with y hy using l.away u t _ hy

variable [Separated p]

/-- The constructed wind admits a bound at the full radius of construction. -/
lemma gevreyBound (h : Roll i w m) {a} (ha : m ≤ a) :
    ChamberPersistence.GevreyBound (PhysicalCascade.big 510 i) R.s w a :=
  fun _ ht k => ((h.price k (l.wake ht)).shrink
    (inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) _))).weaken ha

/-- The same bound holds at the smaller radius used to test model winds. -/
lemma gevreyBound_at_test_scale (h : Roll i w m) {a} (ha : m ≤ a) :
    ChamberPersistence.GevreyBound (PhysicalCascade.big 700 i) R.s w a :=
  (l.gevreyBound h ha).shrink
    (inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) _))

section
variable [AmbientField.Louver] [Funded i]

lemma input (v : Vent.Vanes i) {g} (h : R.Inputs g) :
    ChamberPersistence.TestWind (index i).bank R.s (Vent.breeze i g) := by
  refine ⟨fun k => ?_, fun t _ k => ?_⟩
  · rw [l.length]
    exact v.climate h.measurable h.bound _ k
  · have bound : ‖g t‖ ≤ ((PhysicalCascade.big 690 i) ^ (1.0001 : ℝ)) ^ (0.65 : ℝ) := h.bound t
    change JetBoundOn _ _ (PhysicalCascade.big 700 i)⁻¹ _ _ (PhysicalCascade.big 859 i)
    exact ((v.operator_jet_bound t _ k).shrink (by bank [])).weaken (by bank [bound])

lemma setup [HarmFrame] [HarmTheory]
    (hv : ∀ t g, R.B.extend t g = Vent.operator i t g)
    (v : Vent.Vanes i) (u : R.Unfolded)
    (h : Roll i R.H m)
    (τ : R.Tapered)
    (hw : R.B.Seed R.omega) : R.B.Setup (index i).old where
  toSize := l.size
  field_smooth := by
    rw [l.times]
    exact fun t ht => ((l.regular h).slice t ht).smooth
  ext_smooth _ _ g := by
    rw [hv]
    exact (Vent.operator _ _ g).smooth
  field := by
    rw [l.times]
    exact ((l.regular h).of_le (nat_le_infty _)).measPer l.length_pos measurableSet_Icc
  sol t _ := congrFun (h.sol t)
  layer _ ht := l.layer_pot u τ ht
  seed := hw
  ext g := by
    simp_rw [hv]
    rw [show R.B.L = _ from l.length]
    exact v.climate (g := fun _ => g) aestronglyMeasurable_const (fun _ => le_rfl) _ _
  ext_sol _ _ g := by
    rw [hv]
    exact (Vent.operator _ _ g).div
  ext_size _ _ g := by
    rw [hv]
    exact v.norm _ g
  ext_layer t _ g _ := l.away u t g
  ext_ball _ ht g _ := l.ball u ht g

end

abbrev tilt (i : ℕ) (w) := Roll i w (PhysicalCascade.big 858.5 i)
abbrev tiny (i : ℕ) (w) := Roll i w (scalePower (-p.B 1002) i)

lemma test (h : tilt i w) : ChamberPersistence.TestWind (index i).bank R.s w :=
  ⟨ChamberPersistence.climate l.length_pos (l.regular h),
    l.gevreyBound_at_test_scale h (scalePower_mono (by separate) _)⟩

variable [(index i).bank.Ready]

lemma cost {k : ℕ} (h : tiny i w) :
    ChamberPersistence.Cost R.s R.c R.f k w (VX.small (ChamberPersistence.W (index i).bank)) := by
  refine ChamberPersistence.Cost.of_gevreyBound (l.gevreyBound_at_test_scale h ?_)
    (ChamberPersistence.climate l.length_pos (l.regular h)) ChamberPersistence.small_nonneg
  show _ ≤ (scalePower (p.B 1000 * p.S 969) ^ 1000)⁻¹ i
  rw [← scalePower_mul_natCast, ← scalePower_neg]
  exact scalePower_mono (by push_cast; separate) _

lemma reusable (h : tilt i w) : R.Reusable w :=
  fun _ => (l.test h).proxy (l.regular h)

abbrev Forecast (R : Rig (index i)) :=
  ChamberPersistence.Weather R.s R.c R.f (R.testLoad 0).A

lemma forecast (h : Roll i R.H m) (hd : tiny i (R.H - R.s.H)) : Forecast R where
  toProper := ⟨.const _, .const _, ChamberPersistence.climate l.length_pos
    (l.regular h), fun t _ => h.sol t⟩
  ambient := l.cost hd
  visc _ _ := by
    change |(index i).bank.V⁻¹ ^ 2 * _ - 1| ≤ _
    have hv : (index i).bank.V ≠ 0 := (scalePower_pos ..).ne'
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hv), sub_self, abs_zero]
    exact ChamberPersistence.small_nonneg
  speed _ _ := by
    change |(1 : ℝ) - 1| ≤ _
    rw [sub_self, abs_zero]
    exact ChamberPersistence.small_nonneg

omit l [Separated p] in
lemma both (base : Forecast R)
    (hw : ChamberPersistence.TestWind (index i).bank R.s w) (sol : ∀ t, coordDivergence (w t) = 0) :
    R.Tested w w :=
  ⟨⟨base, hw.variation (fun t _ => sol t), .zero⟩, hw.target⟩

lemma pair {w'} (base : Forecast R) (h : tilt i w) (h' : tilt i w')
    (hd : tiny i (w - w')) : R.Tested w w' :=
  let same := both base (l.test h) h.sol
  ⟨same.1, l.test h', same.2.visc, same.2.speed, l.cost hd⟩

end Rig.Layout

/-! ## Extension of the baseline -/

section

open AmbientField.Raw (rim)
open FrameRegistration.Raw (rm)
open scoped ExactCash

variable [p : Params] [Scale]
wvariable HarmonicTransfer.FarApart Geometry

open ReturnCalibration (Pillar)
open Main.Downbeat (Prepares)
open AmbientField.TrajectoryColumnBounds (Taper)
wvariable Taper ReturnCalibration.Pillar
  Vent.Valid Louver.Oiled Prepares

lemma tapered : Ev i, (rig i).Tapered := by
  filter_upwards [Taper.exact_lines Pillar.stamp,
    eventually_funded, Louver.Oiled.good,
    Geometry.layout] with i lines _ hv l
  obtain ⟨g, hg, hw, hn, hs⟩ := lines
  let N := (Louver.spout i).reg .narrow AmbientField.Basin.high
  refine ⟨(Vent.drift i).comp N.toLinearMap,
    fun t => ((g t).1, (g t).2.1, (index i).n • (g t).2.2),
    fun h => ?_, hg.fst.prodMk (hg.snd.fst.prodMk (hg.snd.snd.const_smul _)), ?_⟩
  · rw [l.length]
    exact ⟨⟨(N h).smooth, (N h).per⟩, funext (N h).div⟩
  intro t ht
  have gap : ((index i).e 210)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_scalePower (p.S_pos _).le i)
  have cut : 0.30 + 0.2 * ((index i).e 210)⁻¹ ≤ 1 := by linarith only [gap]
  refine ⟨?_, fun h => hn t (cut.trans h), fun h => ?_, fun a h y hy x hx => ?_⟩
  · refine (hw t (by rw [Prepares.stop_eq]; exact ht.1)).trans ?_
    have read : ∀ p, (rig i).duct t p = Vent.operator i t p := Vent.Valid.read i t
    rw [read, Vent.formula]
    dsimp only
    rewrite [inv_smul_smul₀ (show (index i).n ≠ 0 from (Age.R.good _).pos.ne'), add_assoc]
    rfl
  · simp only [hs t h.le, smul_zero]
  · refine (hv.per_reg .narrow AmbientField.Basin.high h).core ?_
    show ‖x‖ ≤ rim i * rm i
    refine (norm_le_norm_add_norm_sub y x).trans ?_
    rw [norm_sub_rev, ← dist_eq_norm]
    rw [← add_halves (rim i * rm i)]
    refine add_le_add (l.narrow t ht (le_of_not_ge fun h => a (hn t h)) y hy) (hx.trans ?_)
    bank []

end

/-! ## Collecting the bills -/

section

variable [p : Params] [Scale]
wvariable HarmonicTransfer.FarApart Geometry ReturnCalibration.Pillar AmbientField.TrajectoryColumnBounds.Prices

open ReturnCalibration (Pillar)
open AmbientField.TrajectoryColumnBounds (Prices)

lemma weather (ready : Ev i, (index i).bank.Ready) :
    Ev i, Rig.Layout.Forecast (rig i) := by
  filter_upwards [ready, Geometry.layout,
    (Prices.arm Pillar.stamp).roll,
      Prices.sharp.roll] with i _ l h hd
  exact l.forecast h hd

lemma panels (ready : Ev i, (index i).bank.Ready) : PanelAir := by
  constructor
  · intro d
    filter_upwards [ready, Geometry.layout, weather ready, (Prices.sleeve d).roll]
      with i _ l b h
    exact ⟨Rig.Layout.both b (l.test h) h.sol, l.reusable h⟩
  · intro d
    filter_upwards [ready, Geometry.layout, weather ready, (Prices.tangent d).roll,
      (Prices.sleeve d).roll, (Prices.saving d).roll,
        Prices.dawn d] with i _ l b h h' hd dawn
    exact ⟨l.pair b h h' hd, fun _ ht => dawn _ (ht.trans l.before)⟩
  · intro d
    filter_upwards [Geometry.layout, (Prices.sleeve d).roll, (Prices.saving d).roll]
      with i l h hd
    exact ⟨l.gevreyBound h le_rfl, l.gevreyBound hd (by rw [scalePower_neg]; exact le_rfl)⟩

wvariable AmbientField.TrajectoryColumnBounds.Taper Main.Downbeat.Prepares
wvariable Visits Vent.Valid Louver.Oiled

lemma outside [HarmFrame] [HarmTheory] (ready : Ev i, (index i).bank.Ready) : Outdoor := by
  constructor
  filter_upwards [eventually_funded, ready, Geometry.layout,
    Visits.slots, Louver.Oiled.good,
    weather ready, (Prices.arm Pillar.stamp).roll,
      Prices.match_arm Pillar.stamp,
    tapered, Prices.sharp.roll] with i _ _ l s hv b h match_ taper tiny
  have v := Vent.vanes hv (index i).two_n l.pole_lip
  have read : ∀ t g, (rig i).duct t g = Vent.operator i t g := Vent.Valid.read i
  have u := Vent.unfolded hv (rig i) read
  refine ⟨l.setup read v u h taper s.seed, l.wide u, taper,
    fun _ ht => match_ _ (ht.trans l.before), ?_,
    fun t g k => by rw [read]; exact v.operator_jet_bound t g k,
    l.gevreyBound tiny (by rw [scalePower_neg]; exact le_rfl)⟩
  intro g hg
  change (rig i).Tested ((rig i).wind g) ((rig i).wind g)
  rw [release]
  exact Rig.Layout.both b (l.input v hg) (Vent.sol i g)

end

public theorem atmosphere [HarmFrame] [HarmTheory] :
    WStep (HarmonicTransfer.FarApart Vent.Valid Louver.Oiled Geometry Visits
      ReturnCalibration.Pillar AmbientField.TrajectoryColumnBounds.Prices
      AmbientField.TrajectoryColumnBounds.Taper Main.Downbeat.Prepares) (Outdoor : PanelAir) := by
  filter_upwards [provided_ready] with _ ready
  intros
  exact ⟨outside ready, panels ready⟩

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
