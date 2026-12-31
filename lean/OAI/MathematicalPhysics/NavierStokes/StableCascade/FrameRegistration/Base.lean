module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.Analysis.Harmonic.SolidHarmonic.Gauge
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.ColLinear
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.MVT


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField Set RegularStages
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [price : Params]

abbrev stepFee (q : ℚ) := Real.exp (price.B q)

abbrev Fields := CCad HighJet
abbrev FieldsAt := Col HighJet
abbrev Trail := MCad AsymptoticVector3

abbrev Tm := Hyper ℝ

/-! ## Normalization -/

abbrev rm := cpowN (HarmonicTransfer.Ex.Rc / 2)
abbrev resize : FieldsAt →L[𝓡] FieldsAt := VJet.cscale (rm / HarmonicTransfer.Rc)
abbrev evalWide := HarmonicTransfer.Slot.regField (d := price.K 1070)

/-! ## Score -/

/-- Nominal histories H, J (including singular coefficient J in its own slot
time). Both used independently of pose, by other stages of the player. -/
class Score where
  H : Fields
  H' : Fields
  J : Fields
  J' : Fields

namespace Score

def Quadratic (k k' : Fields) : Prop :=
  ∃ L : ℝ, ∀ t ∈ Age.life, ∀ u ∈ Age.life,
    ‖k u - k t - (u.col - t.col) • k' t‖ ≤ L * ‖u.col - t.col‖ ^ 2

class Valid [Score] : Prop where
  H_norm : ‖H‖ ≤ stepFee 540
  H'_norm : ‖H'‖ ≤ stepFee 540
  J_norm : ‖J‖ ≤ stepFee 540
  J'_norm : ‖J'‖ ≤ stepFee 540
  H_time : Quadratic H H'
  J_time : Quadratic J J'

abbrev rawH [Score] := reprSeq H
abbrev rawH' [Score] := reprSeq H'
abbrev rawJ [Score] := reprSeq J

end Score

/-! ## Registration strip and anchor -/

/-- Path where we anchor the field, and its cheap extension through the
early test windows. -/
class Anchor where
  p : 𝓡 → AsymptoticVector3
  low : 𝓡 → AsymptoticVector3

/-- Registration time interval and its column shadow. -/
abbrev stamp : Set Tm := Ico 0.102 Age.last
abbrev strip : Set 𝓡 := Icc 0.102 Age.C.last
/-- Steps for early-window tests. -/
abbrev cheap : Set 𝓡 := {v | ‖v‖ ≤ (Real.exp (price.S 207))⁻¹}

namespace Anchor

/-- Interval covered by the cheap extension. -/
abbrev dawn : Set 𝓡 := Icc 0.102 0.30

/-- The costs of the anchor itself through registration;
`jet_p` gives a width tailored to GT (it can contract approaching the slot end).
`reg`, `jet` additionally certify the cheaper extension `low`, for tests. -/
class Afford [Anchor] : Prop where
  regular_p : Regular p
  velocity : ∀ t ∈ strip, ‖dirDerivWithin univ 1 p t‖ ≤ stepFee 540
  jet_p : ∃ w > (0 : ℝ), ∀ t ∈ strip,
    JetBound {v | ‖v‖ ≤ max w (‖Age.C.last - t‖ / stepFee 540)} p t ‖rm‖
  width : ∀ t ∈ strip, ‖p t‖ ≤ ‖HarmonicTransfer.Rc‖
  dark : EqOn p 0 (Icc 0.102 0.12)
  agrees : EqOn p low dawn
  reg : Regular low
  jet : ∀ t, JetBound cheap low t ‖rm‖

namespace Afford
variable [Anchor] [Afford]

lemma ni : NearlyInternalOn p strip := regular_p.ni.mono (subset_univ _)

lemma jet_some : ∃ w > (0 : ℝ), ∀ t ∈ strip, JetBound {v | ‖v‖ ≤ w} p t ‖rm‖ := by
  obtain ⟨w, hw, h⟩ := jet_p
  refine ⟨w, hw, fun t ht => (h t ht).mono_set (fun v hv => ?_)⟩
  exact (show ‖v‖ ≤ w from hv).trans (le_max_left ..)

lemma jet_near (t) (ht : t ∈ strip) :
    JetBound {v | ‖v‖ ≤ ‖Age.C.last - t‖ / stepFee 540} p t ‖rm‖ := by
  obtain ⟨_, _, h⟩ := jet_p
  refine (h t ht).mono_set (fun v hv => ?_)
  exact (show ‖v‖ ≤ _ from hv).trans (le_max_right ..)

lemma lip (s) (hs : s ∈ strip) (t) (ht : t ∈ strip) :
    ‖p t - p s‖ ≤ stepFee 540 * ‖t - s‖ := by
  rw [mul_comm]
  exact (regular_p.ni.mono (subset_univ _)).norm_sub_le'
    (fun u _ => (regular_p.diff u trivial).hasDerivWithinAt.mono (subset_univ _))
    (fun u hu => velocity u (ordConnected_Icc.uIcc_subset hs ht hu))

end Afford
end Anchor

namespace View
open Hyper

omit price

lemma stamp_life : stamp ⊆ Age.life := Ico_subset_Ico_left (by norm_num)
lemma moderate {t} (ht : t ∈ stamp) : t.Moderate :=
  (Age.slow_of_life (stamp_life ht)).moderate

lemma seal_rep : (0.102 : Tm).ProjectsTo 0.102 := projectsTo_ofScientific ..
lemma span_lt : 0.102 < Age.C.last := lt_trans (by norm_num) Age.C.good.one_lt_last

lemma seal_stamp : (0.102 : Tm) ∈ stamp := ⟨le_rfl, seal_rep.lt Age.projectsTo_last span_lt⟩
lemma seal_strip : (0.102 : 𝓡) ∈ strip := ⟨le_rfl, span_lt.le⟩

lemma span_eq : uIcc 0.102 Age.C.last = strip :=
  uIcc_of_le span_lt.le

lemma on_strip {t} (ht : t ∈ stamp) : t.col ∈ strip :=
  ⟨seal_rep.le (moderate ht).represents ht.1,
    (moderate ht).represents.le Age.projectsTo_last ht.2.le⟩

lemma on_stamp {t} (ht : t ∈ strip) : ∃ u ∈ stamp, u.col = t :=
  seal_rep.exists_Ico Age.projectsTo_last span_lt ht

lemma strip_norm {t} (ht : t ∈ strip) : ‖t‖ ≤ 1 := by
  obtain ⟨_, h, rfl⟩ := on_stamp ht
  exact (Age.slow_of_life (stamp_life h)).norm_col

end View

/-! ## Beat -/

/-- Linear readings from the beacon: affine clock (`lam`, `beta`),
extra similarity dilation, infinitesimal rotation, translation mark. -/
abbrev Θ := (𝓡 × 𝓡) × (𝓡 × AsymptoticVector3) × AsymptoticVector3
abbrev Θ.lam (u : Θ) := u.1.1
abbrev Θ.beta (u : Θ) := u.1.2
abbrev Θ.sigma (u : Θ) := u.2.1.1
abbrev Θ.spin (u : Θ) := u.2.1.2
abbrev Θ.mark (u : Θ) := u.2.2

def Θ.q (u : Θ) (t : 𝓡) := 2 * u.lam * t + u.beta
def Θ.ell (u : Θ) := u.lam + u.sigma

/-- Primitive peak up to Col time t. -/
def Thin (k : Fields) (t : 𝓡) (C : ℝ) : Prop :=
  ∀ u ∈ Icc 0 t, ‖MCad.ii 0 u k‖ ≤ C

class Beacon where
  /-- Read on [.11,.12). -/
  beat : Fields →L[𝓡] Θ
  /-- Weight function for reading translations. -/
  lobe : 𝓡 → 𝓡
  /-- Test input producing the pure sigma reading. -/
  chime : Fields

namespace Beacon

abbrev span : Set Tm := Ico 0.11 0.12

class Price [Beacon] : Prop where
  ni : NearlyInternal beat
  price {k C} : Thin k 0.12 C → ‖beat k‖ ≤ stepFee 545 * C
  congr {k v : Fields} : EqOn k v span → beat k = beat v
  lobe_regular : Regular lobe
  lobe_small : ∀ t, JetBound {v | ‖v‖ ≤ 1} lobe t 1
  lobe_off : EqOn lobe 0 (Icc 0.11 0.12)ᶜ
  lobe_intervalIntegral : intervalIntegral 0.11 0.12 lobe = 1
  chime_beat : beat chime = ((0, 0), (1, 0), 0)
  chime_off : EqOn chime 0 spanᶜ
  /-- Smooth, inexpensive column trace at all moderate times. -/
  chime_regular : ∃ f, Regular f ∧ MCad.Traces chime f {t | t.Moderate} ∧
    ∀ t, JetBound {v | ‖v‖ ≤ 1} f t (stepFee 545)

end Beacon

/-! ## Registration -/

class Registry where
  /-- Registered field with similarity generator removed. -/
  y : Fields →L[𝓡] Fields
  /-- Total registration translation. -/
  T : Fields →L[𝓡] Trail
  T' : Fields →L[𝓡] Trail
  /-- Similarity companion translation. -/
  Z : Trail
  Z' : Trail
  /-- Similarity specimen (on stamp, in physical coordinates:
  H(x) − D H(x) · (x + Z) + Z'). -/
  specimen : Fields

namespace Registry

variable [Registry] [Beacon]

open Score Beacon Anchor

/-- Registered field with the similarity part *not* taken out. -/
def h (k : Fields) := y k + (beat k).sigma • specimen
/-- Corresponding F-frame translation. -/
def TF (k : Fields) := T k - (beat k).sigma • Z
def TF' (k : Fields) := T' k - (beat k).sigma • Z'

abbrev Reading := 𝓡 × FieldsAt × Θ
abbrev EchoRead := 𝓡 × (FieldsAt × Θ) × AsymptoticVector3

/-- Causal readout recipe: `pre` computes instantaneous observations (Wilson-weighted velocities)
from the *current* sample, given the fixed beat; we integrate against time and compute
the actual velocity by `post`. The raw hardware will only need one more integration to recover
the actual path (with exact kinematics). These are nearly-internal, timestamp-wise linear
recipes; we'll implement them by actual (timestamp-wise linear) functions. -/
structure Program (pre : Reading → AsymptoticVector3)
    (post : EchoRead → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn pre (strip ×ˢ univ)
  result : NearlyInternalOn post (strip ×ˢ univ)
  pre_lin (t) : IsLinearMap 𝓡 (fun p => pre (t, p))
  post_lin (t) : IsLinearMap 𝓡 (fun p => post (t, p))
  formula (k) :
    ∃ rider : Trail,
      (∀ t ∈ stamp, rider t = pre (t.col, k t, beat k)) ∧
      ∀ t ∈ stamp, T' k t =
        post (t.col, (k t, beat k), T k 0.102 + MCad.ii 0.102 t.col rider)

variable [Anchor]

/-- A jet anchored along p (from seal time). -/
def Anchored (k : Fields) : Prop :=
  ∀ t ∈ stamp, evalWide (k t) (p t.col) = 0

/-- For y and h: pointwise cost given primitive bound through t ≥ .12.
In particular large spikes of k allow large y at that time, but
the positions (rather than velocities) can be charged to primitive. -/
structure Pin (k : Fields) (u : Tm) (L : ℝ) : Prop where
  y : ‖y k u‖ ≤ max ‖k u‖ L
  h : ‖h k u‖ ≤ max ‖k u‖ L
  T : ‖T k u‖ ≤ L
  T' : ‖T' k u‖ ≤ max ‖k u‖ L
  TF : ‖TF k u‖ ≤ L
  TF' : ‖TF' k u‖ ≤ max ‖k u‖ L

variable [Score]

/-- Actual beacon gradient error along p (compared with zero). -/
def Mild (D : ℝ) : Prop :=
  ∀ t ∈ Ico (0.102 : Tm) 0.12,
    ‖jacobianWithin univ (evalWide (H t)) (p t.col)‖ ≤ D

/-- Registration formula, normalization, prices & readout.
Normalization chooses `T` to kill the field at `p`; its constant is pinned
by an *approximate* mark condition (`T_mean`). The same anchoring applies to
the specimen, hence is preserved switching between `y` and `h`. -/
class Law : Prop where
  y_spec (k) : ∀ t ∈ stamp,
    let θ := beat k
    y k t = k t + θ.q t.col • H' t + (2 * θ.lam) • H t -
      VJet.cgen (θ.ell, θ.spin, HarmonicTransfer.Rc⁻¹ • T k t) (H t) -
      VJet.cconstant (price.K 1070) (T' k t)
  specimen_spec : ∀ t ∈ stamp,
    specimen t = VJet.cgen (1, 0, HarmonicTransfer.Rc⁻¹ • Z t) (H t) +
      VJet.cconstant (price.K 1070) (Z' t)
  y_anchor (k) : Anchored (y k)
  h_anchor (k) : Anchored (h k)
  specimen_anchor : Anchored specimen
  fixed {k} : beat k = 0 → Anchored k → EqOn (y k) k stamp
  T_prim (k) : (T k).PrimOn (T' k) stamp
  Z_prim : Z.PrimOn Z' stamp
  T_mean (k) : ∃ a, MCad.Traces (T k) a stamp ∧ NearlyInternalOn a strip ∧
    ∀ D, Mild D →
      ‖intervalIntegral 0.11 0.12 (fun t => lobe t • a t) - (beat k).mark‖ ≤
        stepFee 547 * ‖k‖ * D
  ni : NearlyInternal y
  y_norm : ‖y‖ ≤ stepFee 547
  specimen_norm : ‖specimen‖ ≤ stepFee 547
  Z_norm : ‖Z‖ ≤ stepFee 547
  Z'_norm : ‖Z'‖ ≤ stepFee 547
  pin {k t C} : t ∈ Icc 0.12 Age.C.last → Thin k t C →
    ∀ u ∈ stamp, u.col ≤ t → Pin k u (stepFee 547 * C)
  thin {k t C} : t ∈ Icc 0.12 Age.C.last → Thin k t C →
    Thin (y k) t (stepFee 547 * C)
  ni_T : NearlyInternal T
  ni_T' : NearlyInternal T'
  T_norm : ‖T‖ ≤ stepFee 547
  T'_norm : ‖T'‖ ≤ stepFee 547
  launch {k j : Fields} : EqOn k j (Ico 0.102 0.12) → T k 0.102 = T j 0.102
  program : ∃ pre post, Program pre post

end Registry

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
