module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Spin
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField Set RegularStages
open scoped FastCol

section

variable (K J : Type)

abbrev SlottingAt := J × K × K
abbrev FrameAt := Triple K × K × Triple K × Triple K

abbrev FeedAt :=
  (J × J) × ((K × K × K) × (Triple K × J × K))
abbrev NoteAt :=
  (J × FrameAt K) × ((K × Triple K × Triple K) × (Triple K × Triple K))
abbrev TravelAt :=
  (Sim K × Sim K) × (Sim K × Sim K) × Sim K
abbrev GearAt :=
  (SlottingAt K J × FeedAt K J) × (NoteAt K J × TravelAt K)

abbrev Feed1At := (J × K) × (Sim K × Sim K) × K
abbrev Feed2At := (J × K) × (Sim K × Sim K) × Sim K

abbrev BundleAt :=
  GearAt K J × ((J × J) × Feed1At K J × Feed2At K J)

end

/-! ## Snapshots

Both raw and modeled payloads are products of histories and scalars.
A snapshot at time `t` is the same product layout with histories replaced by their
values at that time (`*At`, above). The two short blocks of accessors are
intentionally parallel; see the packaging lemmas at the end.
-/

variable [Scale] [p : Params]

def lookSlotting (x : Slotting.X) (t : Tm) : SlottingAt 𝓡 FieldsAt :=
  (x.1 t, x.2.1 t, x.2.2 t)

def lookChart (x : Chart.X) (t : Tm) : Sim 𝓡 :=
  (x.1 t, x.2.1 t, x.2.2 t)

def lookFrame (x : Frame.X) (t : Tm) : FrameAt 𝓡 :=
  (x.1 t, x.2.1 t, x.2.2.1 t, x.2.2.2 t)

def lookFeed (x : Feed.X) (t : Tm) : FeedAt 𝓡 FieldsAt :=
  ((x.1.1 t, x.1.2 t), (x.2.1.1 t, x.2.1.2), (x.2.2.1 t, x.2.2.2.1 t, x.2.2.2.2))

def lookNote (x : Note.X) (t : Tm) : NoteAt 𝓡 FieldsAt :=
  ((x.1.1 t, lookFrame x.1.2 t),
    (x.2.1.1 t, x.2.1.2.1 t, x.2.1.2.2 t), (x.2.2.1 t, x.2.2.2 t))

def lookCharts (x : Chart.X × Chart.X) (t : Tm) : Sim 𝓡 × Sim 𝓡 :=
  (lookChart x.1 t, lookChart x.2 t)

def lookTravel (x : Travel.X) (t : Tm) : TravelAt 𝓡 :=
  (lookCharts x.1 t, lookCharts x.2.1 t, lookChart x.2.2 t)

def lookGear (x : Gear.X) (t : Tm) : GearAt 𝓡 FieldsAt :=
  ((lookSlotting x.1.1 t, lookFeed x.1.2 t),
    (lookNote x.2.1 t, lookTravel x.2.2 t))

def lookFeed1 (x : Feed1.X) (t : Tm) : Feed1At 𝓡 FieldsAt :=
  ((x.1.1 t, x.1.2 t), lookCharts x.2.1 t, x.2.2)

def lookFeed2 (x : Feed2.X) (t : Tm) : Feed2At 𝓡 FieldsAt :=
  ((x.1.1 t, x.1.2 t), lookCharts x.2.1 t, lookChart x.2.2 t)

/-- Instant-value accessor. All projections definitionally the original
components applied to t (or the scalar itself). -/
def look (x : Bundle.X) (t : Tm) : BundleAt 𝓡 FieldsAt :=
  (lookGear x.1 t, (x.2.1.1 t, x.2.1.2 t), lookFeed1 x.2.2.1 t, lookFeed2 x.2.2.2 t)

namespace Raw

def lookSlotting (x : Slotting) (t : ℝ) : SlottingAt ℝ HighJet :=
  (x.1 t, x.2.1 t, x.2.2 t)

def lookChart (x : Chart) (t : ℝ) : Sim ℝ :=
  (x.1 t, x.2.1 t, x.2.2 t)

def lookFrame (x : Frame) (t : ℝ) : FrameAt ℝ :=
  (x.1 t, x.2.1 t, x.2.2.1 t, x.2.2.2 t)

def lookFeed (x : Feed) (t : ℝ) : FeedAt ℝ HighJet :=
  ((x.1.1 t, x.1.2 t), (x.2.1.1 t, x.2.1.2), (x.2.2.1 t, x.2.2.2.1 t, x.2.2.2.2))

def lookNote (x : Note) (t : ℝ) : NoteAt ℝ HighJet :=
  ((x.1.1 t, lookFrame x.1.2 t),
    (x.2.1.1 t, x.2.1.2.1 t, x.2.1.2.2 t), (x.2.2.1 t, x.2.2.2 t))

def lookCharts (x : Chart × Chart) (t : ℝ) : Sim ℝ × Sim ℝ :=
  (lookChart x.1 t, lookChart x.2 t)

def lookTravel (x : Travel) (t : ℝ) : TravelAt ℝ :=
  (lookCharts x.1 t, lookCharts x.2.1 t, lookChart x.2.2 t)

def lookGear (x : Gear) (t : ℝ) : GearAt ℝ HighJet :=
  ((lookSlotting x.1.1 t, lookFeed x.1.2 t),
    (lookNote x.2.1 t, lookTravel x.2.2 t))

def lookFeed1 (x : Feed1) (t : ℝ) : Feed1At ℝ HighJet :=
  ((x.1.1 t, x.1.2 t), lookCharts x.2.1 t, x.2.2)

def lookFeed2 (x : Feed2) (t : ℝ) : Feed2At ℝ HighJet :=
  ((x.1.1 t, x.1.2 t), lookCharts x.2.1 t, lookChart x.2.2 t)

/-- Instant-value accessor. All projections definitionally the original
components applied to t (or the scalar itself). -/
def look (x : Bundle) (t : ℝ) : BundleAt ℝ HighJet :=
  (lookGear x.1 t, (x.2.1.1 t, x.2.1.2 t), lookFeed1 x.2.2.1 t, lookFeed2 x.2.2.2 t)

end Raw

/-! ## Raw scale and position -/

namespace Raw

export PhysicalCascade (rc)
abbrev rm := scalePower (HarmonicTransfer.Ex.Rc / 2)

abbrev resize (i : ℕ) : HighJet →L[ℝ] HighJet :=
  VJet.scale (rm i / rc i)

def boost (i : ℕ) : Fin 3 → ℝ :=
  (PhysicalCascade.boost i).ofLp

def center (i : ℕ) (t : ℝ) := (1 - t) • boost i

end Raw

/-! ## Slot masks

* Life `[0,E)`, where `E` is `Age.last` or `Age.R.last i`.
* "F active": [.129,E); Main: [.13,E); "cavity": [1,E).
* Wide feed also available from GX-right (`τ`) to end of life.
* Minus: [.02,.055); Trip0,1,2: [0,.02), [.055,.13), [.13,1).

At every t the pose bundle is formed from a gear value via `Mask.bundle`
(phase-clipped projections). Conventions on that gear:

* slotting components on life
* Main feed via `feed`
* Frame note F, Kcur and M include [.129,E)
  (earlier in life the identity, Kcur zero).
  C position and boost only in cavity.
* travel charts include ToMain [0,.13), Side [0,1), Main FM [.129,E);
  each outside its interval during life uses identity, speed 0.
* Frame and travel **all zero** off life (even lengths).
-/

namespace Mask

variable {K T J : Type} [Field T] [LinearOrder T]
variable [Zero K] [Zero J]

def cut {X : Type} [Zero X] (a b t : T) (x : X) : X :=
  if a ≤ t ∧ t < b then x else 0

/-- Main feed assembly. The scalar fields pre, post and m are repeated
at **all** times. The rates a here are excesses in cavity. -/
def feed (E τ t : T) (n w : J) (a pre post : K) (c : Triple K) (j : J) (m : K) :
    FeedAt K J :=
  ((cut 0.13 E t n, cut τ E t w),
    (cut 1 E t a, pre, post), (cut 1 E t c, cut 1 E t j, m))

/-- Full bundle assembly. The gears give all components of the clipped
feeds simply by further cutting and projecting. -/
def bundle (t : T) (gear : GearAt K J) : BundleAt K J :=
  let k := gear.1.1.1
  let kd := (k, gear.1.1.2.1)
  let pre := gear.1.2.2.1.2.1
  let charts := gear.2.2
  (gear,
    (cut 0.02 0.055 t k, cut 0 0.02 t k),
    (cut 0.055 0.13 t kd, cut 0.055 0.13 t charts.1, pre),
    cut 0.13 1 t (kd, charts.2))

/-- Gear at pose identity. -/
def neutral [One K] (E τ t : T) (h narrow j : J) (c v : Triple K) :
    GearAt K J :=
  let l : K := cut 0 E t 1
  let I : Sim K := (0, l, 0)
  (((cut 0 E t h, 0, 0), feed E τ t narrow h 0 1 1 c j 1),
   (((cut 0.129 E t h, (0, l, 0, 0)), (l, 0, 0), cut 1 E t (c, v)),
    ((I, 0), (I, 0), I)))

end Mask

/-! ## Unposed gears and reference payload -/

namespace Raw

def wideStart (i : ℕ) := (0.30 : ℝ) - scalePower (-(p.S 208)) i

def preset (i : ℕ) (H J : Jet) (t : ℝ) : GearAt ℝ HighJet :=
  Mask.neutral (Age.R.last i) (wideStart i) t (H t) (resize i (H t)) (J (Age.R.up i t))
    (center i t) (-boost i)

end Raw

namespace Rest

open Mask

/-- Gears at pose identity. H and J histories needn't be the final ones. -/
def nominal (H J : Fields) (t : Tm) : GearAt 𝓡 FieldsAt :=
  neutral Age.last Tests.right t (H t) (resize (H t)) (J (Age.up t))
    (HarmonicTransfer.Slot.center t.col) (-HarmonicTransfer.Slot.boost)

end Rest

/-- Unposed feeds, also before final calibration.
Specified via `Rest.Law`, in particular its `look` field. -/
def rest (H J : Fields) : Bundle.X :=
  Classical.epsilon fun x => ∀ t, look x t = Mask.bundle t (Rest.nominal H J t)

class Rest.Law : Prop where
  base : ‖rest 0 0‖ ≤ stepFee 300
  rep {H₀ J₀} {H J : Fields} : Represents H₀ H → Represents J₀ J →
    ∃ b, Represents b (rest H J) ∧ ∀ i t, Raw.look (b i) t =
      Mask.bundle t (Raw.preset i (H₀ i) (J₀ i) t)
  look (H J : Fields) (t : Tm) :
    look (rest H J) t = Mask.bundle t (Rest.nominal H J t)
  ni : NearlyInternal (Function.uncurry rest)
  lip (H₁ H₂ J₁ J₂ : Fields) :
    ‖rest H₁ J₁ - rest H₂ J₂‖ ≤ max ‖H₁ - H₂‖ ‖J₁ - J₂‖

/-! ## Pose at run time: coarse laws -/

/-- Prefix equality of the inputs used by beam, and rate and warp from
slotting (we give all of slotting). -/
structure Through (t : Tm) (x y : Gear.X) : Prop where
  slotting : EqOn (lookSlotting x.1.1) (lookSlotting y.1.1) (Ico 0 t)
  note : EqOn (lookNote x.2.1) (lookNote y.2.1) (Ico 0 t)
  singular : EqOn x.1.2.2.2.2.1 y.1.2.2.2.2.1 (Ico 0 t)

structure Delivery (x y : Bundle.X) : Prop where
  early : x.2.1 = y.2.1
  through : Through 0.055 x.1 y.1

structure Issue (t : Tm) (x y : Bundle.X) : Prop where
  phase : x.2 = y.2
  through : Through t x.1 y.1
  feed : EqOn (lookFeed x.1.1.2) (lookFeed y.1.1.2) (Ico 0 t)

open Ops Score

class Stage [Score] [Ops] : Prop where
  ok (x) : pose.Ok x ↔ ‖x‖ ≤ (stepFee 549)⁻¹
  reg : pose.Reg (stepFee 550)
  zero : pose.out 0 = rest H J
  norm {x} : pose.Ok x → ‖pose.out x‖ ≤ stepFee 550
  near {x} : pose.Ok x → ‖pose.out x - rest H J‖ ≤ (stepFee 500)⁻¹
  delivery {x y : Input.X} : pose.Ok x → pose.Ok y →
    EqOn x.1 y.1 (Ico 0 0.055) → Delivery (pose.out x) (pose.out y)
  issue {x y : Input.X} {t} : pose.Ok x → pose.Ok y → t ∈ Icc 1 Age.last →
    EqOn x.1 y.1 (Ico 0 t) →
    EqOn x.2.1 y.2.1 (Ico 0 (Age.up t)) →
    EqOn x.2.2.1 y.2.2.1 (Ico 0 (Age.up t)) →
    x.2.2.2 = y.2.2.2 → Issue t (pose.out x) (pose.out y)

/-! ## Clock and blends

The ramp chooses regular time probes for decoding. On
[.128,1) it's finished: the time gauge is exactly `(beat k).q`.
Below, the clock is a global column-time formula; the actual
through-pose probe clock also includes `lag` in cavity and clips to life.
-/

omit [Scale] [Params] in
private lemma flat {K : Type} [NontriviallyNormedField K]
    {a w t : K} {f : K → K} {I : Set K}
    (hd : HasDerivAt f w t) (ht : t ∈ I)
    (hu : UniqueDiffOn K I) (h : EqOn f (fun _ => a) I) :
    f t = a ∧ w = 0 :=
  ⟨h ht, (hu t ht).eq_deriv I hd.hasDerivWithinAt
    ((hasDerivWithinAt_const _ _ a).congr h (h ht))⟩

namespace Ramp

omit [Params]

def rise' (a w : 𝓡) := dirDerivWithin univ (1 : 𝓡) (cramp a w)
abbrev switch := cramp 0.126 0.002
def clock (θ : Θ) (t : 𝓡) := switch t * θ.q t
def rate (θ : Θ) := dirDerivWithin univ (1 : 𝓡) (clock θ)

variable {a w t : 𝓡}

private lemma rise_deriv : HasDerivAt (cramp a w) (rise' a w t) t :=
  hasDerivAt_dirDerivWithin (differentiableOn_univ.mp (cramp.reg _ _).diff _)

lemma rise_off (hw : 0 < w) (ht : t ≤ a) :
    cramp a w t = 0 ∧ rise' a w t = 0 :=
  flat rise_deriv (right_mem_Icc.mpr (sub_one_lt t).le) (col_uniqueDiffOn_Icc (sub_one_lt t))
    fun _ hx => cramp.left hw (hx.2.trans ht)

lemma rise_full (hw : 0 < w) (ht : a + w ≤ t) :
    cramp a w t = 1 ∧ rise' a w t = 0 :=
  flat rise_deriv (left_mem_Icc.mpr (lt_add_one t).le) (col_uniqueDiffOn_Icc (lt_add_one t))
    fun _ hx => cramp.right hw (ht.trans hx.1)

lemma cheap (a) (hw : 1 ≤ ‖w‖) (t) :
    ‖cramp a w t‖ ≤ 1 ∧ ‖rise' a w t‖ ≤ 1 :=
  ⟨(cramp.jetNorm hw).norm, ((cramp.jetNorm hw).cd norm_one.le).norm⟩

lemma reg (θ) : Regular (clock θ) :=
  (cramp.reg _ _).mul (((RegularOn.const _).mul RegularOn.id).add (.const _))

lemma rate_eq (θ t) :
    rate θ t = switch t * (2 * θ.lam) + rise' 0.126 0.002 t * θ.q t := by
  have q : HasDerivAt θ.q (2 * θ.lam) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (2 * θ.lam)).add_const θ.beta
  rw [add_comm]
  exact dirDerivWithin_of_hasDerivAt (rise_deriv.mul q)

open OfScientific in
lemma width {m e : ℕ} {s : Bool} (h : (ofScientific m s e : ℝ) ≠ 0) :
    1 ≤ ‖(ofScientific m s e : 𝓡)‖ := by rw [← fixed_ofScientific, norm_fixed h]

lemma jet (θ t) : JetBound {v | ‖v‖ ≤ 1} (clock θ) t (‖θ‖ * max 1 ‖t‖) := by
  have j : JetBound {v | ‖v‖ ≤ 1} switch t 1 := cramp.jetNorm (width (by norm_num))
  have id : JetBound {v | ‖v‖ ≤ 1} (fun x => x) t (max 1 ‖t‖) :=
    JetBound.id (le_max_right ..) fun _ h => le_trans h (le_max_left ..)
  have l : ‖θ.lam‖ ≤ ‖θ‖ := (norm_fst_le _).trans (norm_fst_le _)
  have b : ‖θ.beta‖ ≤ ‖θ‖ := (norm_snd_le _).trans (norm_fst_le _)
  exact (j.mul (((JetBound.const _).mul id).add (.const _))).mono (by trop [l, b])

lemma off (θ) {t} (ht : t ≤ 0.126) : clock θ t = 0 ∧ rate θ t = 0 := by
  obtain ⟨g, h⟩ := rise_off (show (0 : 𝓡) < 0.002 by norm_num) ht
  simp [rate_eq, clock, switch, g, h]

lemma full (θ) {t} (ht : 0.128 ≤ t) : clock θ t = θ.q t ∧ rate θ t = 2 * θ.lam := by
  obtain ⟨g, h⟩ := rise_full (show (0 : 𝓡) < 0.002 by norm_num)
    (show 0.126 + 0.002 ≤ t from le_trans (by norm_num) ht)
  simp [rate_eq, clock, switch, g, h]

end Ramp

namespace Raw

omit [Scale] [Params]

def rise' (a w : ℝ) := deriv (cramp.raw a w)

lemma rise_deriv (a w t) : HasDerivAt (cramp.raw a w) (rise' a w t) t :=
  ((cramp.raw_smooth ..).differentiable (by simp) t).hasDerivAt

lemma rise'_continuous (a w) : Continuous (rise' a w) :=
  (cramp.raw_smooth ..).continuous_deriv (by simp)

lemma rise_bounds (a w t) : cramp.raw a w t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma rise_off {a w t} (hw : 0 < w) (ht : t ≤ a) :
    cramp.raw a w t = 0 ∧ rise' a w t = 0 :=
  flat (rise_deriv ..) (show t ∈ Iic a from ht) (uniqueDiffOn_Iic _)
    fun _ hx => cramp.raw_left hw hx

lemma rise_full {a w t} (hw : 0 < w) (ht : a + w ≤ t) :
    cramp.raw a w t = 1 ∧ rise' a w t = 0 :=
  flat (rise_deriv ..) (show t ∈ Ici (a + w) from ht) (uniqueDiffOn_Ici _)
    fun _ hx => cramp.raw_right hw hx

end Raw

/-- Change in cavity clock (current units), given child-rate input d.
Only used in Age.life; vanishes before 1. -/
def lag (d : Rate.X) (t : Tm) : 𝓡 :=
  if 1 ≤ t then MCad.ii 0 (Age.up t).col d / HarmonicTransfer.Nscl ^ 2 else 0

def rush (d : Rate.X) (t : Tm) : 𝓡 := if 1 ≤ t then d (Age.up t) else 0

/-! ## Pose probe formula -/

namespace Tangent

open Beacon Registry Mask

/-- Change in cavity center in current frame. -/
def center (d : Rate.X) (t : Tm) : AsymptoticVector3 :=
  lag d t • (-HarmonicTransfer.Slot.boost)

variable [Beacon]

/-- Dilation change intrinsic to current. Pose offset scalar after cut. -/
def slope (k : Fields) (e : 𝓡) (t : Tm) :=
  (beat k).sigma + if Tests.cut ≤ t then e else 0

variable [Registry] [Score]

def slotting (k : Fields) (d : Rate.X) (t : Tm) : SlottingAt 𝓡 FieldsAt :=
  let w := Ramp.clock (beat k) t.col + lag d t
  cut 0 Age.last t (k t + w • H' t, Ramp.rate (beat k) t.col + rush d t, w)

/-- Current regular change after frame boost (used from .129). -/
def current (k : Fields) (d : Rate.X) (t : Tm) :=
  h k t + lag d t • H' t

/-- Wide regular change, used directly only from Tests.right.
For t before cut (< 1), equals y exactly. -/
def wide (k : Fields) (d : Rate.X) (e : 𝓡) (t : Tm) :=
  y k t + lag d t • H' t -
    ((1 - Tests.φ t) * (if Tests.cut ≤ t then e else 0)) • specimen t

/-- Main feed. Includes narrow offset (clipped to I). -/
def main (k : Fields) (d : Rate.X) (j : Fields) (e : 𝓡) (o : Fields) (t : Tm) :
    FeedAt 𝓡 FieldsAt :=
  let s := (beat k).sigma
  let g := wide k d e t
  let c := center d t - (s + e) • Z t
  feed Age.last Tests.right t
    (resize g + cut Tests.left Tests.right t (o t)) g
    (d (Age.up t)) (-2 * s) (-2 * (s + e)) c (j (Age.up t)) (s + e)

def note (k : Fields) (d : Rate.X) (e : 𝓡) (t : Tm) : NoteAt 𝓡 FieldsAt :=
  let θ := beat k
  let s := slope k e t
  (cut 0.129 Age.last t (current k d t, θ.spin, θ.lam, TF k t, TF' k t),
   cut 0.129 Age.last t (s, s • Z t, s • Z' t),
   cut 1 Age.last t (center d t, 0))

def blend (a w : 𝓡) (p : Sim 𝓡) (v : AsymptoticVector3) (t : 𝓡) : Sim 𝓡 × Sim 𝓡 :=
  let χ := cramp a w t
  (χ • p, Ramp.rise' a w t • p + (0, 0, χ • v))

/-- Main to raw infinitesimal placement, during framed era.
In particular before cut it uses total registration. -/
def chart (k : Fields) (e : 𝓡) (t : Tm) : Sim 𝓡 :=
  let θ := beat k
  let b := if Tests.cut ≤ t then e else 0
  (θ.spin, θ.ell + b, T k t + b • Z t)

def travel (k : Fields) (e : 𝓡) (t : Tm) : TravelAt 𝓡 :=
  let θ := beat k
  (cut 0.129 0.13 t (blend 0.129 0.001 (θ.spin, θ.ell, T k t) (T' k t) t.col),
   cut 0.35 1 t (blend 0.35 0.05 (θ.spin, θ.lam, TF k t) (TF' k t) t.col),
   cut 0.129 Age.last t (chart k e t))

def gear (x : Input.X) (t : Tm) : GearAt 𝓡 FieldsAt :=
  let k := x.1
  let d := x.2.1
  let j := x.2.2.1
  let e := x.2.2.2.1
  ((slotting k d t, main k d j e x.2.2.2.2 t),
   (note k d e t, travel k e t))

end Tangent

class TangentLaw [Ops] [Registry] [Score] [Beacon] : Prop where
  look (x) (t : Tm) :
    look (pose.push 0 x) t = Mask.bundle t (Tangent.gear x t)

/-!
## Reading product histories at an instant

Repeatedly we combine claims through two eyes: on one side product
payloads (and raw representatives), on the other the instantaneous
snapshots on which the formulas are local. We record a short collection
of observations making this passage routine.

* `ReadsOut A B f f₀`: pair evaluation in a product payload, output
  an instant value at any time. We ask that resulting observations
  be faithful (extensionality, norms) and that **to construct** the
  payload on the modeled side it suffices to construct raw payloads
  and check the snapshot formulas represent the intended ones.
  Thus e.g. checking a mode of clipping on life needn't unfold
  the quotient; we work through these formulas instead.
* `Packages f agree`: raw instantaneous values form a payload if càdlàg
  through time and satisfying a coherence relation (constant on
  scalar entries of the payload).
* `reads`/`Raw.packs`: instances on Pose product histories.
-/

section

omit [Params]

structure ReadsOut (A B : VS) (f : A.X → Tm → B.X)
    (r : ∀ i, A.raw i → ℝ → B.raw i) : Prop where
  add (x y t) : f (x + y) t = f x t + f y t
  smul (a : 𝓡) (x t) : f (a • x) t = a • f x t
  bound (x c) : ‖x‖ ≤ c ↔ ∀ t, ‖f x t‖ ≤ c
  rep {x x₀} (hx : Represents x₀ x) (t : RepresentativeSequence ℝ) :
    Represents (fun i => r i (x₀ i) (t i)) (f x (Hyper.mk t))
  lift {x₀} {g : Tm → B.X} :
    (∀ t : RepresentativeSequence ℝ, Represents (fun i => r i (x₀ i) (t i)) (g (Hyper.mk t))) →
    ∃ x, Represents x₀ x ∧ ∀ t, f x t = g t

namespace ReadsOut

variable {A B : VS} {f : A.X → Tm → B.X} {r : ∀ i, A.raw i → ℝ → B.raw i}
variable (h : ReadsOut A B f r)
include h

theorem norm_le (x t) : ‖f x t‖ ≤ ‖x‖ :=
  (h.bound x _).mp le_rfl t

theorem bound_of {x c} (hx : ∀ t, ‖f x t‖ ≤ c) : ‖x‖ ≤ c :=
  (h.bound x _).mpr hx

def lin (t : Tm) : A.X →L[𝓡] B.X :=
  LinearMap.mkContinuous
    { toFun := fun x => f x t
      map_add' := fun _ _ => h.add ..
      map_smul' := fun _ _ => h.smul .. }
    1 fun x => by rw [one_mul]; exact h.norm_le x t

theorem sub (x y t) : f (x - y) t = f x t - f y t := map_sub (h.lin t) x y

theorem ext {x y} (he : ∀ t, f x t = f y t) : x = y := by
  have e := h.bound_of (x := x - y) (c := 0) (by simp [h.sub, he])
  simpa [sub_eq_zero] using e

variable {A' B' : VS} {f' : A'.X → Tm → B'.X} {r' : ∀ i, A'.raw i → ℝ → B'.raw i}

theorem pair (h' : ReadsOut A' B' f' r') :
    ReadsOut (A ×ₚ A') (B ×ₚ B') (fun x t => (f x.1 t, f' x.2 t))
      (fun i x t => (r i x.1 t, r' i x.2 t)) where
  add x y t := Prod.ext (h.add ..) (h'.add ..)
  smul a x t := Prod.ext (h.smul ..) (h'.smul ..)
  bound x c := by
    change max ‖x.1‖ ‖x.2‖ ≤ c ↔ ∀ t, max ‖f x.1 t‖ ‖f' x.2 t‖ ≤ c
    simp only [max_le_iff, h.bound, h'.bound, forall_and]
  rep hx t := (h.rep hx.fst t).prod (h'.rep hx.snd t)
  lift {x₀} {g} hx := by
    obtain ⟨x, hx₀, hg⟩ := h.lift (g := fun t => (g t).1) (fun t => (hx t).fst)
    obtain ⟨y, hy₀, hg'⟩ := h'.lift (g := fun t => (g t).2) (fun t => (hx t).snd)
    exact ⟨(x, y), hx₀.prod hy₀, fun t => Prod.ext (hg t) (hg' t)⟩

end ReadsOut

theorem ReadsOut.val (A : VS) : ReadsOut A A (fun x _ => x) (fun _ x _ => x) where
  add _ _ _ := rfl
  smul _ _ _ := rfl
  bound _ _ := by simp
  rep h _ := h
  lift {x₀} {g} h := by
    refine ⟨_, h 0, fun t => ?_⟩
    simpa only [Hyper.mk_seq] using (h 0).eq (h t.seq)

theorem ReadsOut.cad (X : Type) {X₀ : ℕ → Type}
    [Model X X₀] [∀ i, NormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X X₀] :
    ReadsOut (VS.of (MCad X)) (VS.of X) (fun x t => x t) (fun _ x t => x t) where
  add := MCad.add_apply
  smul := MCad.smul_apply
  bound _ _ := MCad.norm_le_iff
  rep h := Rep.atMk h
  lift {x₀} {g} h := by
    refine ⟨_, ?_, MCad.lift_apply g h⟩
    exact MCad.represents_lift (MCad.poly_iff.mpr fun t => (h t).poly)

end

section

omit [Params] [Scale]

variable {A B : Type} [NormedAddCommGroup B]

def Packages (f : A → ℝ → B) (agree : B → B → Prop) : Prop :=
  ∀ g : ℝ → B, IsCad g →
    (∀ t u, agree (g t) (g u)) → ∃ x, ∀ t, f x t = g t

namespace Packages

theorem val : Packages (fun (x : B) _ => x) Eq :=
  fun g _ he => ⟨g 0, he 0⟩

theorem cad : Packages (fun (x : Cad B) t => x t) (fun _ _ => True) :=
  fun g hg _ => ⟨Cad.mk g hg, fun _ => rfl⟩

theorem mono {f : A → ℝ → B} {e e' : B → B → Prop} (h : Packages f e)
    (he : ∀ x y, e' x y → e x y) : Packages f e' :=
  fun g hg hc => h g hg (fun t u => he _ _ (hc t u))

variable {A' B' : Type} [NormedAddCommGroup B']
  {f : A → ℝ → B} {f' : A' → ℝ → B'}

theorem pair {e e'} (h : Packages f e) (h' : Packages f' e') :
    Packages (fun (x : A × A') t => (f x.1 t, f' x.2 t))
      (fun x y => e x.1 y.1 ∧ e' x.2 y.2) := by
  intro g hg he
  obtain ⟨x, hx⟩ := h _ (hg.map continuous_fst) (fun t u => (he t u).1)
  obtain ⟨y, hy⟩ := h' _ (hg.map continuous_snd) (fun t u => (he t u).2)
  exact ⟨(x, y), fun t => Prod.ext (hx t) (hy t)⟩

theorem pairR {e'} (h : Packages f (fun _ _ => True)) (h' : Packages f' e') :
    Packages (fun (x : A × A') t => (f x.1 t, f' x.2 t))
      (fun x y => e' x.2 y.2) :=
  (h.pair h').mono fun _ _ he => ⟨trivial, he⟩

theorem pairL {e} (h : Packages f e) (h' : Packages f' (fun _ _ => True)) :
    Packages (fun (x : A × A') t => (f x.1 t, f' x.2 t))
      (fun x y => e x.1 y.1) :=
  (h.pair h').mono fun _ _ he => ⟨he, trivial⟩

end Packages
end

/-! Here is how they apply to the pose payloads. -/

omit [Params] in
theorem rateReads : ReadsOut Rate VS.r (fun x t => x t) (fun _ x t => x t) :=
  ReadsOut.cad 𝓡

omit [Params] in
theorem vecReads : ReadsOut Vec (VS.of AsymptoticVector3) (fun x t => x t) (fun _ x t => x t) :=
  ReadsOut.cad AsymptoticVector3

theorem jetReads : ReadsOut Jet (VS.of FieldsAt) (fun x t => x t) (fun _ x t => x t) :=
  ReadsOut.cad FieldsAt

omit [Params] in
theorem valReads : ReadsOut VS.r VS.r (fun x _ => x) (fun _ x _ => x) := ReadsOut.val _

omit [Params] in
theorem chartReads : ReadsOut Chart (VS.of (Sim 𝓡)) lookChart (fun _ => Raw.lookChart) :=
  vecReads.pair (rateReads.pair vecReads)

theorem feedReads :
    ReadsOut Feed (VS.of (FeedAt 𝓡 FieldsAt)) lookFeed (fun _ => Raw.lookFeed) :=
  (jetReads.pair jetReads).pair ((rateReads.pair (valReads.pair valReads)).pair
    (vecReads.pair (jetReads.pair valReads)))

theorem feed1Reads :
    ReadsOut Feed1 (VS.of (Feed1At 𝓡 FieldsAt)) lookFeed1 (fun _ => Raw.lookFeed1) :=
  (jetReads.pair rateReads).pair ((chartReads.pair chartReads).pair valReads)

theorem feed2Reads :
    ReadsOut Feed2 (VS.of (Feed2At 𝓡 FieldsAt)) lookFeed2 (fun _ => Raw.lookFeed2) :=
  (jetReads.pair rateReads).pair ((chartReads.pair chartReads).pair chartReads)

section
-- Larger than the default for the nested product.
set_option synthInstance.maxSize 2000

abbrev GlimpseAt : VS := VS.of (BundleAt 𝓡 FieldsAt)

theorem reads : ReadsOut Bundle GlimpseAt look (fun _ => Raw.look) := by
  have slotting := jetReads.pair (rateReads.pair rateReads)
  have frame := vecReads.pair (rateReads.pair (vecReads.pair vecReads))
  have note := (jetReads.pair frame).pair
    ((rateReads.pair (vecReads.pair vecReads)).pair (vecReads.pair vecReads))
  have charts := chartReads.pair chartReads
  have travel := charts.pair (charts.pair chartReads)
  have gear := (slotting.pair feedReads).pair (note.pair travel)
  exact gear.pair ((jetReads.pair jetReads).pair (feed1Reads.pair feed2Reads))

namespace Raw
omit [Scale]

def common (v w : FeedAt ℝ HighJet) : Prop :=
  v.2.1.2 = w.2.1.2 ∧ v.2.2.2.2 = w.2.2.2.2

def sealed (v w : BundleAt ℝ HighJet) : Prop :=
  common v.1.1.2 w.1.1.2 ∧ v.2.2.1.2.2 = w.2.2.1.2.2

open Packages in
theorem packs : Packages look sealed := by
  have chart : Packages lookChart (fun _ _ => True) := cad.pairR (cad.pairR cad)
  have note : Packages lookNote (fun _ _ => True) :=
    (cad.pairR (cad.pairR (cad.pairR (cad.pairR cad)))).pairR
      ((cad.pairR (cad.pairR cad)).pairR (cad.pairR cad))
  have feed : Packages lookFeed common :=
    (cad.pairR cad).pairR ((cad.pairR val).pair (cad.pairR (cad.pairR val)))
  have gear : Packages lookGear (fun v w => common v.1.2 w.1.2) :=
    let charts := chart.pairR chart
    ((cad.pairR (cad.pairR cad)).pairR feed).pairL (note.pairR (charts.pairR (charts.pairR chart)))
  have feed1 : Packages lookFeed1 (fun v w => v.2.2 = w.2.2) :=
    (cad.pairR cad).pairR ((chart.pairR chart).pairR val)
  have feed2 : Packages lookFeed2 (fun _ _ => True) :=
    (cad.pairR cad).pairR ((chart.pairR chart).pairR chart)
  exact gear.pair ((cad.pairR cad).pairR (feed1.pairL feed2))

end Raw

end

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
