module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.ElemJet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
import OAI.Analysis.AsymptoticField.JetScale

/-!
# Rest speeds, incoming densities and axial labels

These choices govern the axisymmetric backgrounds for Paper II.
The choice of narrow/wide `Challenge.goal` selects respectively

* the standalone emission: bed with actual cells, long velocity taper;
* nominal continuum, untapered velocities, finite axial windows.

The incoming density is `amplitude * window`, unmodulated.
See `BedProfile` for how we use the choices in emission. In the
continuation to earlier times we also use them on a larger region.
-/

open OAI.Analysis NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open AsymptoticField

variable [Scale]

section

/-!
## Axial taper

Paper II. In the longer construction we taper the incoming compact
density. For standalone emission we instead localize vorticity by
tapering the initial velocity profile.
-/

def taper : 𝓡 → 𝓡 := cgate (-(2 * L0)) (2 * L0) L0

theorem taper_nonneg (z : 𝓡) : 0 ≤ taper z :=
  (cgate.mem ..).1

theorem taper_le_one (z : 𝓡) : taper z ≤ 1 :=
  (cgate.mem ..).2

theorem taper_eq_one {z : 𝓡} (hz : ‖z‖ < ‖L0‖) : taper z = 1 := by
  have hp : 0 < L0 := cpowN_pos _
  have hlt : |z| < L0 := lt_of_not_ge fun h => hz.not_ge <| by
    simpa only [norm_abs_eq_norm] using AsymptoticField.norm_mono hp.le h
  exact cgate.one_of_abs_le hp (by rw [two_mul, add_sub_cancel_right]; exact hlt.le)

theorem taper_eq_zero {z : 𝓡} (hz : ‖L0‖ < ‖z‖) : taper z = 0 := by
  by_contra h
  have hh := AsymptoticField.norm_mono (abs_nonneg _)
    (cgate.abs_lt (cpowN_pos _) h).le
  exact hz.not_ge (by simpa [norm_abs_eq_norm] using hh)

theorem regular_taper : Regular taper := cgate.reg _ _ _

theorem norm_taper (z : 𝓡) : ‖taper z‖ ≤ 1 := by
  simpa using AsymptoticField.norm_mono (taper_nonneg z) (taper_le_one z)

theorem taper_rel (z : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖L0‖} taper z ‖taper z‖ := by
  exact (cramp.jetNorm_rel le_rfl).rel_mul (cramp.jetNorm_rel (by simp))

theorem taper_jet (z : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖L0‖} taper z 1 :=
  (taper_rel z).mono (norm_taper z)

variable [Challenge]

/-- Density taper for compact speeds. -/
def sail : 𝓡 → 𝓡 :=
  if Challenge.goal = .wide then taper else fun _ => 1

theorem regular_sail : Regular sail := by
  rw [sail]
  split
  · exact regular_taper
  · fun_prop

theorem norm_sail (z : 𝓡) : ‖sail z‖ ≤ 1 := by
  rw [sail]
  split
  · exact norm_taper z
  · simp

theorem sail_eq_one {z : 𝓡} (hz : ‖z‖ < ‖L0‖) : sail z = 1 := by
  rw [sail]
  split
  · exact taper_eq_one hz
  · rfl

theorem sail_rel (z : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖L0‖} sail z ‖sail z‖ := by
  rw [sail]
  split
  · exact taper_rel z
  · exact JetBound.const 1

theorem sail_jet (z : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖L0‖} sail z 1 :=
  (sail_rel z).mono (norm_sail z)

theorem sail_lip (x y : 𝓡) : ‖sail x - sail y‖ ≤ ‖x - y‖ * (1 / ‖L0‖) :=
  regular_sail.lip_of_cjet isOpen_univ (fun _ _ => trivial) (norm_pos_iff.mpr (cpowN_pos _).ne')
    (fun z _ => (sail_jet z).mono_set fun _ => mem_closedBall_zero_iff.mp)

end

/-!
## Long fast stripe profile

For Paper II's focusing stage with cap-stiffness switch
(see `Pre`). Take `s = axial_label / rest_speed`.
Use the profile

  f(s) = (1 + s/Qcut)^(-1/2)

from -Qcut/4 to s1; cut to zero on both sides. This choice gives
a fairly explicit wall Green equation; by s1 its stiffness term
is small enough to switch to a retarded argument.
-/

section
open Set Filter Topology

namespace FastProfile

def left (s : 𝓡) : 𝓡 := cstep (2 + 4 / Qcut * s)
def right (s : 𝓡) : 𝓡 := cstep (2 - s / s1)
def den (s : 𝓡) : 𝓡 := Qcut + (2 * left s - 1) * s

end FastProfile
open FastProfile

/-- Incoming finite stripe window for a fast lane. -/
def fastProfile (s : 𝓡) : 𝓡 :=
  left s * right s * csqrt (Qcut / den s)

namespace FastProfile

private lemma qp : 0 < Qcut := cpowN_pos _
private lemma sp : 0 < s1 := cpowN_pos _
private lemma qs : ‖Qcut‖ < ‖s1‖ := by
  rw [norm_cpowN, norm_cpowN, Real.exp_lt_exp]
  norm_num [Ex.Qcut, Ex.s1]

private lemma rel (x : 𝓡) : JetBound {v | ‖v‖ ≤ max 1 ‖x‖} cstep x ‖cstep x‖ := by
  rcases lt_or_ge x 0 with h|h
  · rw [cstep_zero_of_nonpos h.le]
    exact (JetBound.const 0).congr <| (gt_mem_nhds h).mono fun _ h => cstep_zero_of_nonpos h.le
  rcases lt_or_ge 1 x with h'|h'
  · rw [cstep_one_of_one_le h'.le]
    exact (JetBound.const 1).congr <| (lt_mem_nhds h').mono fun _ h => cstep_one_of_one_le h.le
  have : ‖x‖ ≤ 1 := by simpa using AsymptoticField.norm_mono h h'
  rw [max_eq_left this]
  exact cjet_cstep_rel x

private lemma rel_affine (s b : 𝓡) (hb : ‖b‖ * ‖Qcut‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ max ‖Qcut‖ ‖s‖} (fun v => cstep (2 + b * v)) s ‖cstep (2 + b * s)‖ := by
  refine (rel _).comp_affine_one _ _ fun v hv => ?_
  simp only [mem_ofPred_eq, norm_mul] at *
  rcases le_max_iff.mp hv with h|h
  · exact le_max_of_le_left ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans hb)
  apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
  simpa only [neg_add_cancel_left, norm_mul, norm_neg, norm_ofNat_col] using
    IsUltrametricDist.norm_add_le_max (-2) (2 + b * s)

lemma left_rel (s : 𝓡) : JetBound {v | ‖v‖ ≤ max ‖Qcut‖ ‖s‖} left s ‖left s‖ :=
  rel_affine s _ (by
    rw [norm_div, norm_ofNat_col, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr qp.ne')])

lemma right_rel (s : 𝓡) : JetBound {v | ‖v‖ ≤ max ‖Qcut‖ ‖s‖} right s ‖right s‖ := by
  unfold right
  simpa only [div_eq_inv_mul, sub_eq_add_neg, neg_mul] using rel_affine s (-s1⁻¹) (by
    rw [norm_neg, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr sp.ne'), mul_one]
    exact qs.le)

lemma norm_left (s : 𝓡) : ‖left s‖ ≤ 1 := (cjet_cstep _).norm
lemma norm_right (s : 𝓡) : ‖right s‖ ≤ 1 := (cjet_cstep _).norm

lemma left_one {s : 𝓡} (h : -Qcut / 4 ≤ s) : left s = 1 := by
  apply cstep_one_of_one_le
  have qp' := qp
  field_simp at *
  linarith

lemma left_zero {s : 𝓡} (h : s ≤ -Qcut / 2) : left s = 0 := by
  apply cstep_zero_of_nonpos
  have qp' := qp
  field_simp at *
  linarith

lemma right_one {s : 𝓡} (h : s ≤ s1) : right s = 1 := by
  apply cstep_one_of_one_le
  linarith [(div_le_one sp).mpr h]

lemma right_zero {s : 𝓡} (h : 2 * s1 ≤ s) : right s = 0 :=
  cstep_zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ sp).mpr h))

lemma den_lower (s : 𝓡) : Qcut + |s| ≤ 4 * den s := by
  unfold den
  rcases le_total 0 s with h|h
  · rw [left_one (by linarith [qp]), abs_of_nonneg h]
    linarith [qp]
  rw [abs_of_nonpos h]
  rcases le_total s (-Qcut / 2) with h'|h'
  · rw [left_zero h']
    linarith [qp]
  have : left s ≤ 1 := cstep_le_one _
  linarith [mul_nonneg (sub_nonneg.mpr this) (neg_nonneg.mpr h)]

lemma den_ok (s : 𝓡) : 0 < den s := by linarith [den_lower s, qp, abs_nonneg s]

lemma den_jet (s : 𝓡) :
    JetBound {v | ‖v‖ ≤ max ‖Qcut‖ ‖s‖} den s (max ‖Qcut‖ ‖s‖) := by
  refine ((JetBound.const _).add ((((JetBound.const 2).mul ((left_rel s).mono (norm_left s))).sub
    (JetBound.const 1)).mul (JetBound.id (le_max_right ‖Qcut‖ _) (fun _ h => h)))).mono ?_
  simp

lemma den_norm (s : 𝓡) : ‖den s‖ = max ‖Qcut‖ ‖s‖ := by
  refine le_antisymm (den_jet s).norm ?_
  simpa only [norm_add_of_nonneg qp.le (abs_nonneg s), norm_abs_eq_norm,
    norm_mul, norm_ofNat_col, one_mul] using
    AsymptoticField.norm_mono (add_nonneg qp.le (abs_nonneg s)) (den_lower s)

lemma den_regular : Regular den := by unfold den left; fun_prop

end FastProfile

lemma regular_fastProfile : Regular fastProfile := by
  unfold fastProfile
  refine RegularOn.mul ?_ (.csqrt (.div (by fun_prop) den_regular (fun s _ => (den_ok s).ne'))
    fun s _ => div_pos qp (den_ok s))
  unfold left right
  simp only [div_eq_mul_inv]
  fun_prop

lemma fastProfile_rel (s : 𝓡) :
    JetBound {v | ‖v‖ ≤ max ‖Qcut‖ ‖s‖} fastProfile s ‖fastProfile s‖ := by
  refine ((left_rel s).rel_mul (right_rel s)).rel_mul ?_
  refine ((JetBound.const _).div (den_jet s) (den_ok s).ne' (den_norm s).ge).csqrt
    (div_pos qp (den_ok s)) ?_
  rw [norm_div, den_norm]

lemma fastProfile_nonneg (s : 𝓡) : 0 ≤ fastProfile s :=
  mul_nonneg (mul_nonneg (cstep_nonneg _) (cstep_nonneg _)) (csqrt_nonneg _)

lemma fastProfile_decay (s : 𝓡) :
    ‖fastProfile s‖ ≤ Real.sqrt (‖Qcut‖ / max ‖Qcut‖ ‖s‖) := by
  rw [fastProfile, norm_mul, norm_mul, norm_csqrt (div_pos qp (den_ok s)).le,
    norm_div, den_norm]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (ProductBound.le_one (norm_left _) (norm_nonneg _) (norm_right _))

lemma norm_fastProfile (s : 𝓡) : ‖fastProfile s‖ ≤ 1 :=
  (fastProfile_decay s).trans <| Real.sqrt_le_one.mpr <|
    div_le_one_of_le₀ (le_max_left ..) (le_max_of_le_left (norm_nonneg _))

lemma fastProfile_jet (s : 𝓡) :
    JetBound {v | ‖v‖ ≤ max ‖Qcut‖ ‖s‖} fastProfile s 1 :=
  (fastProfile_rel s).mono (norm_fastProfile s)

lemma fastProfile_eq {s : 𝓡} (hl : -Qcut / 4 ≤ s) (hr : s ≤ s1) :
    fastProfile s = csqrt (Qcut / (Qcut + s)) := by
  rw [fastProfile, den, left_one hl, right_one hr]
  norm_num

@[simp] lemma fastProfile_zero : fastProfile 0 = 1 := by
  rw [fastProfile_eq (by linarith [qp]) sp.le, add_zero, div_self qp.ne', csqrt_one]

lemma fastProfile_left {s : 𝓡} (h : s ≤ -Qcut / 2) : fastProfile s = 0 := by
  rw [fastProfile, left_zero h, zero_mul, zero_mul]

lemma fastProfile_right {s : 𝓡} (h : 2 * s1 ≤ s) : fastProfile s = 0 := by
  rw [fastProfile, right_zero h, mul_zero, zero_mul]

lemma fastProfile_support {s : 𝓡} (h : fastProfile s ≠ 0) : ‖s‖ ≤ ‖s1‖ := by
  rcases le_total 0 s with hs|hs
  · have : s ≤ 2 * s1 := le_of_not_ge (fun k => h (fastProfile_right k))
    simpa only [norm_mul, norm_ofNat_col, one_mul] using AsymptoticField.norm_mono hs this
  · have : -Qcut / 2 ≤ s := le_of_not_ge (fun k => h (fastProfile_left k))
    apply le_trans _ qs.le
    simpa only [norm_neg, norm_div, norm_ofNat_col, div_one] using
      AsymptoticField.norm_mono (neg_nonneg.mpr hs) (neg_le_neg this)

lemma fastProfile_lip (s t : 𝓡) : ‖fastProfile s - fastProfile t‖ ≤ ‖s - t‖ / ‖Qcut‖ := by
  rw [← mul_one_div]
  apply regular_fastProfile.lip_of_cjet isOpen_univ (fun _ _ => trivial)
    (norm_pos_iff.mpr qp.ne')
  exact fun z _ => (fastProfile_jet z).mono_set fun v hv =>
    le_max_of_le_left (mem_closedBall_zero_iff.mp hv)

end

/-! ## Incoming prescription and approximation by compact populations -/

open Packet
open scoped FastPack

namespace AxisymmetricTransport

/-- Top level in the ideal layout. -/
def topLevel [KPop] [DPop] : 𝓡 := nMass .core + nMass .spin

/-- Level, from inside, counting only the two compact populations. -/
def level [KPop] [DPop] : Block → 𝓡 → 𝓡
  | .inner => fun _ => 0
  | .core => nHeight .core
  | .spin => nHeight .spin
  | .cap | .reserve | .outer => fun _ => topLevel

variable [Challenge]

/-- Time origin for rest transport. -/
def origin : 𝓡 := if Challenge.goal = .wide then 0 else Time.start

def rest [Layout] (b : Block) (i : Strip) (z q : 𝓡) : 𝓡 :=
  if Challenge.goal = .wide then design b i q else
    U + taper z * (design b i q - U)

def dust : 𝓡 := if Challenge.goal = .wide then 0 else eta

def amplitude [KPop] [DPop] [PadPop] (b : Block) (i : Strip) (y q : 𝓡) : 𝓡 :=
  filmPop b i y q + dust

def window (b : Block) (i : Strip) (q z : 𝓡) : 𝓡 :=
  if banked b i then sail z
  else if padded b i ∧ Challenge.goal = .wide then fastProfile (z / (P * q))
  else 1

theorem norm_dust : ‖dust‖ ≤ ‖eta‖ := by
  unfold dust
  split
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

end AxisymmetricTransport

open AxisymmetricTransport

variable [Challenge] [Layout] [KPop] [DPop] [PadPop] [AxisymmetricTransport]

/-- Design on emission slab. `masked` is useful for the pad
pressure solver: a normalized density satisfying continuity
and nearly 1 in the center. The `Y` approximations are by compact
populations alone, with no contribution from fast streams. -/
class BedProfile : Prop where
  v0_apply (b i) {x} : x ∈ qSlab.dom →
    v0 b i 0 x = rest b i (Frame.z x) x.2
  shift_apply (b i) {x} : x ∈ qSlab.dom →
    shift b i 0 x = (origin - Frame.t x : 𝓡) * v0 b i 0 x + del b i 0 x
  masked_apply (b i) {x} : x ∈ qSlab.dom →
    masked b i 0 x =
      window b i x.2 (Frame.z x + cre (shift b i 0 x)) *
        (1 + dz (shift b i) 0 x)
  m_apply (b i) {x} : x ∈ qSlab.dom →
    m b i 0 x = amplitude b i x.1.2 x.2 * masked b i 0 x

  masked_banked {b i} : banked b i → ∀ {x}, x ∈ qSlab.dom →
    ‖masked b i 0 x - sail (Frame.z x)‖ ≤ ‖P‖⁻¹ ^ 2
  masked_center (b i) {x} : x ∈ qSlab.dom →
    ‖Frame.z x‖ ≤ Real.exp (Ex.P + 0.1 * Ex.Qcut) →
    ‖masked b i 0 x - 1‖ ≤ Real.exp (-0.8 * Ex.Qcut)
  Y_approx (b i) {x} : x ∈ qSlab.dom →
    ‖AxisymmetricTransport.Y b i 0 x - ((1 / 2 + level b x.1.2 * sail (Frame.z x)) : 𝓡)‖ ≤
      Real.exp (-1.9 * Ex.P)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
