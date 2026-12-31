module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.AtmosphereStages
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Basic

/-!
# Atmosphere report

The modeled maps. Viscosity numbers and visibility are relayed
directly; only the cavity has the extra rate factor. The wall (already
including its visibility multiplier) is added as a velocity **after**
taking account of the rate. In writing eras the weather report gives
the discrepancy from the paid seed.

* `Rig` holds the static settings. The baselines are the regular jet
  to subtract, including both the polynomial of the seed velocity
  and the tiny fixed correction from calibration. `seed` here is the
  Main velocity pulse itself; the Minus one is not needed in these
  relative formulas.
* `Report` gives pointwise and tangent formulas. The narrow velocity
  uses the smaller aperture; thus, for example, a high-degree
  discrepancy covered by suppression needn't be fed to a wide
  extension at all during narrow phases. The transition to wide
  (`mix`) runs just after .30; it doesn't affect any layer formula.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open FrameRegistration (Fields FieldsAt Tm stepFee)

open Basin

/-!
## Atmosphere extension operators

Velocities are in intrinsic chamber coordinates. For the regular
input there are three apertures; the VJet is delivered already
normalized at the appropriate aperture (velocity units unchanged).
For the singular input the VJet is at the child radius Rc. The
singularity is filled at child radius Rc / e1170; see the cavity
agreement clause.

These operators act directly on velocity spaces (Basin). Their
`hear` evaluation gives periodized velocities. We also
use unperiodized, bounded-support ('flat') images. Each version
has a core agreement clause. We record sharp jet widths
and estimates useful on smooth path families. The singular
operator depends on dilation and offset (affecting position
and amplitude); the velocity here is *before* multiplying by the
time-speed factor. It has an arbitrary smooth continuation through
inadmissible dilations.
-/

inductive Aperture
  | minus
  | narrow
  | wide
deriving DecidableEq

abbrev rMinus : 𝓡 := HarmonicTransfer.Rc / cpowN (p.S 1048)
abbrev resizeMinus : FieldsAt →L[𝓡] FieldsAt := VJet.cscale (rMinus / HarmonicTransfer.Rc)

@[reducible] def Aperture.radius : Aperture → 𝓡
  | .minus => rMinus
  | .narrow => FrameRegistration.rm
  | .wide => HarmonicTransfer.Rc

abbrev cap (q : ℚ) := Real.exp (p.S q)

/-- Dilation and offset. -/
abbrev Position := 𝓡 × AsymptoticVector3

/-- Raw-model CLMs, used for the moving pole extension. -/
abbrev Reed := DCol (fun i => FrameRegistration.HighJet →L[ℝ] high.Raw i)

class Vent where
  reg (a : Aperture) (b : Basin) : FieldsAt →L[𝓡] b.Vel
  stem (l : Position) : Reed
  flatReg (a : Aperture) : FieldsAt →ₗ[𝓡] (AsymptoticVector3 → AsymptoticVector3)
  flatPole (l : Position) : FieldsAt →ₗ[𝓡] (AsymptoticVector3 → AsymptoticVector3)

namespace Vent

/-- Pose agreement formula, exterior to the filling radius. -/
def target (l : Position) (j : FieldsAt) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (HarmonicTransfer.Nscl / l.1) •
    VJet.couter j (HarmonicTransfer.Rc⁻¹ • HarmonicTransfer.Nscl • (l.1 • x - l.2))

def clear (l : Position) (x : AsymptoticVector3) : Prop :=
  ‖HarmonicTransfer.Rc‖ / cap 1170 < ‖HarmonicTransfer.Nscl • (l.1 • x - l.2)‖

structure Joint {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : FieldsAt × E → AsymptoticVector3) (B : ℝ) : Prop where
  reg : Regular f
  jet (k : FieldsAt) (hk : ‖k‖ ≤ 1) (z : E) :
    JetBound {v | ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ B⁻¹} f (k, z) B

/-- Charged regular image (flat or periodic). -/
structure Regular (a : Aperture) (f : FieldsAt → AsymptoticVector3 → AsymptoticVector3) : Prop where
  jet (k x) : JetBound {v | ‖v‖ ≤ (cap 217)⁻¹} (f k) x (cap 217 * ‖k‖)
  core (k) {x} : ‖x‖ ≤ ‖a.radius‖ →
    f k x = VJet.ceval k (a.radius⁻¹ • x)
  joint : Joint (fun z => f z.1 z.2) (cap 217)

structure Singular (f : Position → FieldsAt → AsymptoticVector3 → AsymptoticVector3) : Prop where
  jet (j l x) : JetBound {v | ‖v‖ ≤ (stepFee 20)⁻¹}
    (fun z => f z.1 j z.2) (l, x) (stepFee 20 * ‖j‖)
  core {l} (j) {x} : ‖l.1 - 1‖ < 1 → ‖x‖ ≤ ‖HarmonicTransfer.Rc‖ →
    clear l x → f l j x = target l j x
  joint : Joint (fun z : FieldsAt × Position × AsymptoticVector3 => f z.2.1 z.1 z.2.2) (stepFee 20)

variable [Vent]

open RegularStages

def bend := Arrow.byDiff (VS.of Position) (VS.of Reed) (fun _ => True) stem

abbrev bill := Real.exp (p.B 20 / 2)

abbrev soundboard : Reed →L[𝓡] FieldsAt →L[𝓡] high.Vel := actCLM _ _

def pole (l : Position) : FieldsAt →L[𝓡] high.Vel := soundboard (stem l)

def move (l : Position) (j : FieldsAt) : Position →L[𝓡] high.Vel :=
  (soundboard.flip j).comp (fderiv 𝓡 stem l)

lemma move_apply (l j d) : move l j d = soundboard (bend.push l d) j := by
  rw [move, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rfl

class Law : Prop where
  reg_norm (a b) : ‖reg a b‖ ≤ cap 217
  bend_reg : bend.Reg bill
  stem_norm (l) : ‖stem l‖ ≤ bill
  ni_reg (a b) : NearlyInternal (reg a b)
  hear_reg (a b) : Regular a (fun k => hear b (reg a b k))
  hear_pole : Singular (fun l j => high.hear (pole l j))
  flat_reg (a) : Regular a (flatReg a)
  flat_pole : Singular (fun l => flatPole l)
  /-- Consistency across velocity-space widths (same raw velocity). -/
  coherent (a b c k) : ∃ f g, Represents f (reg a b k) ∧ Represents g (reg a c k) ∧
    (Ev i, (f i : R3 → R3) = g i)

omit [Vent] in
lemma ni_soundboard : NearlyInternal (fun z : Reed × FieldsAt => soundboard z.1 z.2) :=
  ⟨fun _ z => z.1 z.2, fun _ _ _ hz => hz.1.actCLM _ hz.2⟩

omit [Scale] [Vent] in
lemma bill_le : bill ≤ stepFee 20 :=
  Real.exp_le_exp.mpr (half_le_self (p.B_pos _).le)

namespace Law
variable [Law]

lemma pole_norm (l) : ‖pole l‖ ≤ stepFee 20 :=
  (norm_actCLM ..).trans_le ((stem_norm l).trans bill_le)

lemma ni_pole : NearlyInternal (fun z : Position × FieldsAt => pole z.1 z.2) :=
  ni_soundboard.after ((bend_reg.ni.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd)

lemma lip (l m) : ‖pole l - pole m‖ ≤ stepFee 20 * ‖l - m‖ := by
  unfold pole
  rw [← map_sub, soundboard, norm_actCLM]
  rcases le_total ‖l - m‖ bill⁻¹ with h | h
  · exact (bend_reg.lip trivial h).trans (mul_le_mul_of_nonneg_right bill_le (norm_nonneg _))
  apply (um_sub (stem_norm _) (stem_norm _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [bill, ← Real.exp_neg, ← Real.exp_add]; exact le_of_eq (by ring_nf)

lemma move_norm (l j) : ‖move l j‖ ≤ stepFee 20 * ‖j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    fun v => ?_
  rw [move_apply]
  rw [mul_right_comm]
  exact (norm_actCLM_le ..).trans (by gcongr; exact ((bend_reg.mono bill_le).norm_push trivial v))

end Law

end Vent

/-! ## The narrow/wide switch -/

abbrev gap := (cpowN (p.S 210))⁻¹
abbrev narrowEnd := 0.30 + 0.1 * gap
abbrev wideBegin := 0.30 + 0.2 * gap

/-- One through narrow; zero in wide. -/
def mix (t : 𝓡) := 1 - cramp narrowEnd (0.1 * gap) t

namespace MixLaw

private lemma gap_pos : 0 < gap := inv_pos.mpr (cpowN_pos _)

private lemma width_mix : 0 < (0.1 : 𝓡) * gap :=
  mul_pos (by norm_num) gap_pos

theorem narrow {t} (h : t ≤ narrowEnd) : mix t = 1 :=
  sub_eq_self.mpr (cramp.left width_mix h)

theorem wide {t} (h : wideBegin ≤ t) : mix t = 0 :=
  sub_eq_zero.mpr (cramp.right width_mix (by
    unfold narrowEnd; unfold wideBegin at h; linarith only [h])).symm

theorem reg : Regular mix := (RegularOn.const _).sub (cramp.reg _ _)

theorem jet (t) : JetBound {v | ‖v‖ ≤ (cap 210)⁻¹} mix t 1 := by
  have ten : ‖(0.1 : 𝓡)‖ = 1 := by
    rw [show (0.1 : 𝓡) = 10⁻¹ by norm_num]
    simp
  refine ((JetBound.const _).sub (cramp.jetNorm ?_)).mono (by simp)
  rw [norm_mul, ten, gap, norm_inv, norm_cpowN, one_mul]

theorem norm (t) : ‖mix t‖ ≤ 1 := (jet t).norm

theorem times : 0.30 < narrowEnd ∧ narrowEnd < wideBegin ∧ wideBegin < 1 := by
  have : gap ≤ 1 := inv_le_one_of_one_le₀
    (by rw [← cpowN_zero]; exact cpowN_le.mpr (p.S_pos _).le)
  unfold narrowEnd wideBegin
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [gap_pos, this]

end MixLaw

lemma right_early : Tests.right.col < narrowEnd :=
  (Tests.moderate_right.represents.le (Hyper.projectsTo_ofScientific ..)
    Tests.right_lt.le).trans_lt MixLaw.times.1

/-! ## Game payloads and clock clauses -/

open StageMaps RegularStages

class Stage [StageMaps] : Prop where
  minusReg : minus.Reg (Budget.fee 929.4)
  mainReg : main.Reg (Budget.fee 929.4)
  issue {x y : (FrameRegistration.Feed ×ₚ Wall).X} {t} :
    main.Ok x → main.Ok y → t ∈ Icc 1 Age.last →
    EqOn (FrameRegistration.lookFeed x.1) (FrameRegistration.lookFeed y.1) (Ico 0 t) → x.2 = y.2 →
    (main.out x).1 = (main.out y).1 ∧ Through t (main.out x).2 (main.out y).2

open Vent

class Rig where
  stop : Tm
  fogBase : Fields
  narrowBase : Fields
  seed : low.Wind

namespace Rig

variable [Rig]

class Ready : Prop where
  span : stop ∈ Icc 0.18 0.30
  seed_norm : ‖seed‖ ≤ cap 211.6
  fog_norm : ‖fogBase‖ ≤ cap 145.1
  narrow_norm : ‖narrowBase‖ ≤ cap 211.5

end Rig

abbrev At := FrameRegistration.FeedAt 𝓡 FieldsAt

namespace Read

/-! Main velocity before wall. -/

def position (k : At) : Position := (k.2.2.2.2, k.2.2.1)
def rate (k : At) := k.2.1.1
def j (k : At) := k.2.2.2.1

variable [Vent]

def late (k : At) : high.Vel :=
  reg .wide high k.1.2 + pole (position k) (j k)

def dLate (k d : At) : high.Vel :=
  reg .wide high d.1.2 + pole (position k) (j d) + move (position k) (j k) (position d)

/-- After stop. -/
def line [Rig] (t : Tm) (k : At) : high.Vel :=
  if t < 1 then
    mix t.col • reg .narrow high (k.1.1 - Rig.narrowBase t) +
    (1 - mix t.col) • reg .wide high k.1.2
  else (1 + rate k) • late k

def dLine (t : Tm) (k d : At) : high.Vel :=
  if t < 1 then
    mix t.col • reg .narrow high d.1.1 + (1 - mix t.col) • reg .wide high d.1.2
  else (1 + rate k) • dLate k d + rate d • late k

end Read

abbrev Black := FrameRegistration.Jet ×ₚ VS.r
abbrev Blue := FrameRegistration.Feed ×ₚ Wall

namespace Read

/-! Residuals in the writer phase, before clipping. -/

variable [Vent]

def black [Rig] (x : Black.X) (t : Tm) : fog.Vel :=
  reg .minus fog (resizeMinus (x.1 t) - Rig.fogBase t)

def dBlack (d : Black.X) (t : Tm) : fog.Vel :=
  reg .minus fog (resizeMinus (d.1 t))

/-- Also after writing, up to stop. -/
def blue [Rig] (x : Blue.X) (t : Tm) : low.Vel :=
  reg .narrow low (x.1.1.1 t - Rig.narrowBase t) + x.2.1 t

def dBlue (d : Blue.X) (t : Tm) : low.Vel :=
  reg .narrow low (d.1.1.1 t) + d.2.1 t

end Read

abbrev calm := Real.exp (-2 * p.B 1000)

/-- Writer velocity drops from Gevrey to finite. -/
structure Sound (b : Basin) (s : Tm → b.Vel) (w : CapsuleExposure.Bell.X) : Prop where
  wind : ∃ z : b.Wind, (∀ t, z t = s t) ∧ b.sound 1000000 z = w

theorem Sound.trace {b s w} (h : Sound b s w) (t) : SmTime.trace w t = b.thin 1000000 (s t) := by
  obtain ⟨z, e, rfl⟩ := h.wind
  rw [b.trace_sound, e]

open FrameRegistration.Mask (cut)

/-- Output with given through-stop residuals and late velocity
(without late wall). The writer payload covers [.13, .18). -/
structure Post [Rig] (f : Blue.X)
    (res before : Tm → low.Vel) (after : Tm → high.Vel)
    (w : (CapsuleExposure.Sky ×ₚ WEnv).X) : Prop where
  sky : Sound .low (fun t => cut 0.13 0.18 t (res t)) w.1.1
  viscosities : w.1.2 = f.1.2.1.2
  low (t) : w.2.1.1 t = cut 0.18 Rig.stop t (before t)
  high (t) : w.2.1.2 t = cut Rig.stop Age.last t (after t + f.2.2 t)
  viscosity : w.2.2.1 = f.1.2.1.2.2
  rate (t) : w.2.2.2 t = cut 1 Age.last t (f.1.2.1.1 t)

open Read
open FrameRegistration (lookFeed)

class Report [Vent] [Rig] [StageMaps] : Prop where
  minus_ok (x : Black.X) : minus.Ok x ↔
    ‖x‖ ≤ Budget.fee 929 ∧ ∀ t ∈ Ico 0.02 0.055, ‖black x t‖ ≤ calm
  main_ok (x : Blue.X) : main.Ok x ↔
    ‖x‖ ≤ Budget.fee 929 ∧ ‖x.1.2.2.2.2 - 1‖ < 1 ∧
      ∀ t ∈ Ico 0.13 0.18, ‖blue x t‖ ≤ calm
  fog_out (x) : Sound .fog (fun t => cut 0.02 0.055 t (black x t)) (minus.out x).1
  fog_push (x d) : Sound .fog (fun t => cut 0.02 0.055 t (dBlack d t)) (minus.push x d).1
  visible (x) : (minus.out x).2 = x.2
  push_visible (x d) : (minus.push x d).2 = d.2
  post (x) : Post x (blue x) (fun t => Rig.seed t + blue x t)
    (fun t => line t (lookFeed x.1 t)) (main.out x)
  push (x d) : Post d (dBlue d) (dBlue d)
    (fun t => dLine t (lookFeed x.1 t) (lookFeed d.1 t)) (main.push x d)
  sky_fee (x d : Blue.X) (t) : d.2.1 = 0 →
    ‖SmTime.trace (main.push x d).1.1 t‖ ≤ stepFee 22 * ‖d.1.1.1 t‖

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
