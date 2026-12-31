module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureIntervalAndTags
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.NormEstimates.Triangle


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField Set FrameRegistration
open scoped FastCol

variable [Scale] [pr : Params]

/-! ## Channels -/

/-- Narrow regular field, and (pre-cut) relative viscosity variation. -/
def narrow (a : Fields) (ρ : 𝓡 := 0) : Feed.X :=
  ((a, 0), (0, ρ, 0), 0, 0, 0)

/-- Wide regular field (with resize to narrow; wide entry from right endpoint). -/
def wide (a : Fields) : Feed.X :=
  ((resizeH a, MCad.fromTime Tests.right a), 0)

/-- Exterior field. -/
def singular (j : Fields) : Feed.X :=
  (0, 0, 0, j, 0)

/-- Late similarity: wide regular, post-cut relative viscosity, center and length. -/
def moon (a : Fields) (ρ : 𝓡) (c : Trail) (m : 𝓡) : Feed.X :=
  ((wide a).1, (0, 0, ρ), c, 0, m)

/-- Relevant vanishing for through-left causal test.
Only tests narrow regular field and pre-cut viscosity. -/
def Quiet (f : Feed.X) : Prop :=
  (∀ t < Tests.left, f.1.1 t = 0) ∧ f.2.1.2.1 = 0

/-- Primitive of a parent-time speed variation. Used only in cavity. -/
def shift (d : MCad 𝓡) (t : Tm) : 𝓡 :=
  MCad.ii 1 t.col d

/-- Pure clock direction, *including* motion along the singular
history. All entries clipped to cavity except scalar slots (zero).
`d` is the rate entry itself. -/
structure Clock [Score] (f : Feed.X) (d : MCad 𝓡) : Prop where
  rate : f.2.1.1 = d
  visc : f.2.1.2 = 0
  length : f.2.2.2.2 = 0
  off : ∀ t, t ∉ Ico 1 Age.last →
    f.1.2 t = 0 ∧ d t = 0 ∧ f.2.2.1 t = 0 ∧ f.2.2.2.1 t = 0
  narrow (t) : f.1.1 t = resize (f.1.2 t)
  regular : ∀ t ∈ Ico 1 Age.last, f.1.2 t = shift d t • Score.H' t
  center : ∀ t ∈ Ico 1 Age.last, f.2.2.1 t = -shift d t • HarmonicTransfer.Slot.boost
  singular : ∀ t ∈ Ico 1 Age.last,
    f.2.2.2.1 t = (shift d t * HarmonicTransfer.Nscl ^ 2) • Score.J' (Age.up t)

lemma look_singular (a) (t : Tm) :
    lookFeed (singular a) t = (0, 0, 0, a t, 0) := by
  simp only [singular, lookFeed, Prod.fst_zero, Prod.snd_zero, MCad.zero_apply]
  rfl

lemma look_narrow (a ρ) (t : Tm) :
    lookFeed (narrow a ρ) t = ((a t, 0), (0, ρ, 0), 0) := by
  simp only [narrow, lookFeed, MCad.zero_apply]
  rfl

lemma look_wide (a) (t : Tm) : lookFeed (wide a) t =
    ((resize (a t), if Tests.right ≤ t then a t else 0), 0) := by
  simp only [wide, lookFeed, resizeH_apply, MCad.fromTime_apply, Prod.fst_zero,
    Prod.snd_zero, MCad.zero_apply]
  rfl

lemma look_moon (a ρ c m) (t : Tm) : lookFeed (moon a ρ c m) t =
    ((resize (a t), if Tests.right ≤ t then a t else 0), (0, 0, ρ), c t, 0, m) := by
  simp only [moon, wide, lookFeed, resizeH_apply, MCad.fromTime_apply, MCad.zero_apply]

lemma wide_add (a b) : wide (a + b) = wide a + wide b :=
  Prod.ext (Prod.ext (map_add resizeH a b) (map_add ..)) (add_zero _).symm

lemma wide_smul (c : 𝓡) (a) : wide (c • a) = c • wide a :=
  Prod.ext (Prod.ext (map_smul resizeH _ _) (map_smul ..)) (smul_zero _).symm

/-! ## Tickets

Two very different precisions:

* In **primitives**, tolerance a small inverse power of V (`voucher`);
  smoothing takes place on a correspondingly fine scale (`grain`).
* Much lighter requirements on **velocity** itself (with a common
  price cap `crest`).

Notation and conventions:

* Always parent time (slot from 0 through E).
* Input field `a` on the actual-play side, half-open interval.
* Matching smooth `b` slightly inset. Regular with jets (at a positive
  width) across endpoints, so harmonic spacetime estimates can be used.
* Regular spatial jet except Fire (singular); Rc except narrow Sewn.

Specific cases:

* `Air` and `Fire`: near tags smooth input drops to amplitude one.
* `Wash`: amplified weighted case; `Sewn` variant without peaks.
* `Spray`: cancellation through all standard orders of primitives.
-/

open PressureFeedback PressureLaw

/-- Comparison field for a rough channel input. -/
abbrev Proxy := 𝓡 → FieldsAt

abbrev grain : 𝓡 := cpowN (-(Expo.visc * pr.S 963))
abbrev voucher := Real.exp (-(Expo.visc * pr.S 968))
abbrev crest := peak 0.655
abbrev duration := Icc 0 Age.C.last

/-- Smooth with affordable jets (uniform width and cost). -/
structure Fine (b : Proxy) : Prop where
  reg : Regular b
  jet : ∃ w > (0 : ℝ), ∃ A : ℝ, ∀ t, JetBound {v | ‖v‖ ≤ w} b t A

/-- Inset support. -/
def Packed (l r : Tm) (b : Proxy) : Prop :=
  EqOn b 0 (Ioo (l.col + grain) (r.col - grain))ᶜ

/-- For channel input on `[l,r)`, qualifying the use of proxy field `b`. -/
structure Ticket (l r : Tm) (a : Fields) (b : Proxy) : Prop where
  off : EqOn a 0 (Ico l r)ᶜ
  packed : Packed l r b
  norm : ‖a‖ ≤ crest
  bound (t) : ‖b t‖ ≤ crest
  fine : Fine b
  match_intervalIntegral : ∀ s ∈ duration, ∀ t ∈ duration,
    ‖MCad.ii s t a - intervalIntegral s t b‖ ≤ voucher

/-! ### Mass -/

/-- A nearly-internal budget holder.

Charges are bounded in valuation by this envelope; its mass estimate
is on **every** subinterval. This works even for charges involving an
external depth weight `D`. -/
structure Envelope (charge : 𝓡 → ℝ) (C : ℝ) (w : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn w duration
  nonneg : ∀ t ∈ duration, 0 ≤ w t
  pays : ∀ t ∈ duration, charge t ≤ ‖w t‖
  size : ∀ t ∈ duration, ‖w t‖ ≤ crest
  budget : ∀ s ∈ duration, ∀ t ∈ duration,
    ‖intervalIntegral s t w‖ ≤ min C (max ‖t - s‖ (peak (-0.20)))

def Funded (b : Proxy) (C : ℝ) : Prop :=
  ∃ w, Envelope (fun t => ‖b t‖) C w

/-! ### Cases with no input cancellation or depth weighting -/

def Cool (b : Proxy) : Prop :=
  ∀ t, Tag t (peak (-0.965)) → ‖b t‖ ≤ 1

/-- Wide regular field in the k column: late-arriving, anchored.
For this probe we ask for cancellation against the smooth field. -/
structure Air [Anchor] (a : Fields) (b : Proxy) : Prop where
  ticket : Ticket Tests.fall Age.last a b
  anchor (t) : evalWide (b t) (Anchor.p t) = 0
  cool : Cool b
  funded : Funded b 1

/-- Exterior field (j or clock column), with `C` budget, dropping to `cheapFire`
when seeking the deep-input gain. -/
structure Fire (a : Fields) (b : Proxy) (C : ℝ) : Prop where
  ticket : Ticket 1 Age.last a b
  cool : Cool b
  funded : Funded b C

abbrev cheapFire := (cost 560)⁻¹

/-! ### Weighted cases -/

/-- Amplified wash ticket, from v through I only. `D` is R^1.3 in late regions. -/
structure Wash (D : 𝓡 → ℝ) (v : Tm) (a : Fields) (b : Proxy) : Prop where
  ticket : Ticket v Tests.right a b
  envelope : ∃ w, Envelope (fun t => D t * ‖b t‖) 1 w

/-- Same principle for narrow probes without peaks, Curb or Sleeve. -/
structure Sewn (D : 𝓡 → ℝ) (l r : Tm) (a : Fields) (b : Proxy) : Prop where
  ticket : Ticket l r a b
  pay (t) : D t * ‖b t‖ ≤ 1

/-! ### Canceling case -/

abbrev tail : Tm := 0.30 - 2 * Tests.margin

/-- Compact iterated primitives (all standard orders). -/
structure Cascade (l : Tm) (q : ℕ → Proxy) : Prop where
  fine (n) : Fine (q n)
  packed (n) : Packed l tail (q n)
  prim (n t) : HasDerivAt (q (n + 1)) (q n t) t
  high (n t) : ‖q (n + 1) t‖ ≤ Real.exp (-(pr.S 204.1 * n))
  funded : Funded (q 0) 1

/-- Cancelling remainder in the k column; proxy is the head of the cascade. -/
structure Spray (l : Tm) (a : Fields) (b : Proxy) : Prop where
  ticket : Ticket l tail a b
  jet : ∃ q, Cascade l q ∧ b = q 0

/-! ## Regularity tools for working with tickets -/

variable {b : Proxy}

lemma Fine.const_smul (f : Fine b) (c : 𝓡) : Fine (fun t => c • b t) := by
  obtain ⟨r, hr, _, jb⟩ := f.jet
  exact ⟨(RegularOn.const _).smul f.reg, r, hr, _, fun t => (JetBound.const _).smul (jb t)⟩

/-- Restore by subtracting a constant. -/
def rinse (x : AsymptoticVector3) (j : FieldsAt) : FieldsAt :=
  j - VJet.cconstant (pr.K 1070) (evalWide j x)

variable [HarmCol]

lemma rinse_zero (x : AsymptoticVector3) : rinse x 0 = 0 := by
  simp [rinse, evalWide, HarmonicTransfer.Slot.regField]

lemma evalWide_rinse (x j) : evalWide (rinse x j) x = 0 := by
  simp [rinse, evalWide, HarmonicTransfer.Slot.regField, VJet.ceval_sub]

lemma norm_rinse {x : AsymptoticVector3}
    (hx : ‖HarmonicTransfer.Rc⁻¹ • x‖ ≤ 1) (j) : ‖rinse x j‖ ≤ ‖j‖ :=
  um_sub le_rfl ((shrinks_norm (VJet.norm_cconstant _) _).trans (VJet.cjet_ceval_unit j hx).norm)

private lemma regular_rinse : Regular (Function.uncurry rinse) := by
  have hr : Regular (fun z : AsymptoticVector3 × FieldsAt => HarmonicTransfer.Rc⁻¹ • z.1) :=
    (RegularOn.const _).smul RegularOn.id.fst
  exact RegularOn.id.snd.sub ((NearlyInternal.RegOn.ceval RegularOn.id.snd hr).clm (VJet.cconstant _))

/-- Fine jets remain fine after gauge restoration. The anchor regularity
is only needed around the support; elsewhere the result is still zero. -/
lemma Fine.rinse (f : Fine b)
    {x : 𝓡 → AsymptoticVector3} {U S : Set 𝓡} (reg : RegularOn x U)
    (jet : ∃ w > (0 : ℝ), ∃ A, ∀ t ∈ S, JetBound {v | ‖v‖ ≤ w} x t A)
    (hb : EqOn b 0 Sᶜ) (ho : OpenRep U) (hc : OpenRep Sᶜ) (h : S ⊆ U) :
    Fine (fun t => AssayBounds.rinse (x t) (b t)) := by
  let pos := fun t => HarmonicTransfer.Rc⁻¹ • x t
  let L := VJet.cconstant (pr.K 1070)
  have hz (t) (ht : t ∈ Sᶜ) : AssayBounds.rinse (x t)
    (b t) = 0 := by rw [hb ht, Pi.zero_apply, rinse_zero]
  constructor
  · have rb := f.reg.mono (subset_univ U)
    have ru : RegularOn (fun t => AssayBounds.rinse (x t) (b t)) U :=
      regular_rinse.after (reg.prod rb)
    exact (ru.union ((RegularOn.const 0).congr fun t => hz t) ho hc).mono
      (fun t _ => (em (t ∈ S)).imp_left fun ht => h ht)
  obtain ⟨s, hs, B, jb⟩ := f.jet
  obtain ⟨r, hr, A, jp⟩ := jet
  let D := {v : 𝓡 | ‖v‖ ≤ min s r}
  let P := max 1 (‖HarmonicTransfer.Rc⁻¹‖ * A)
  refine ⟨min s r, lt_min hs hr, max B (‖L‖ * (B * P ^ (pr.K 1070))), fun t => ?_⟩
  have u : JetBound D b t B := (jb t).mono_ball (min_le_left ..)
  by_cases ht : t ∈ S
  · have v : JetBound D pos t P :=
      (((JetBound.const _).smul (jp t ht)).mono_ball (min_le_right ..)).mono (le_max_right ..)
    exact u.sub ((NearlyInternal.CJet.ceval_of_le u v (le_max_left ..)).clm L)
  · have hv := hc.isOpen.mem_nhds ht
    exact ((JetBound.const 0).mono (le_max_of_le_left (by simpa using u.nonneg))).congr
      (Filter.mem_of_superset hv (fun _ ht => hz _ ht))

end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes
