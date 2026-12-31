module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize.Reading
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Four-color decoding

Complex column version of the low ribbon discrepancy estimate. For
ADS jbelt, Tanner probe measurements with powers-of-i phases.

First realify using two columns rotated at ±45°. At DC we want the
real part; at a positive tone we want the complex total. For the
latter we can estimate real and imaginary parts by separately testing
realified discrepancy on two rays. We show that the unit tests there
have comparable size, using the column upper and lower bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped DPrice

open ZoomCalc Soft Det
open ZoomCalc.TabOp
open scoped ZoomCalc.Tablet FastAdd Classical

variable [Zoom]

/-! ## Realification factors -/

def tintBy (i : Bool) : KC :=
  if i then .mk (1/2) (1/2) else .mk (1/2) (-(1/2))

theorem price_tintBy (i) : Price 0 (tintBy i) := by
  have h : Price 0 ((1:K)/2) := by dprice []
  unfold tintBy
  split
  · exact h.mk h
  · exact h.mk h.neg

theorem tintBy_add : tintBy true + tintBy false = 1 := by
  ext <;> norm_num [tintBy]

theorem tintBy_sub : tintBy true - tintBy false = KC.I := by
  ext <;> norm_num [tintBy]

theorem tintBy_low {z : KC} {p} (h : Low p z) : ∃ i, Low p (tintBy i * z).re := by
  by_contra! hn
  have k (i) : High p (tintBy i * z).re := by_contradiction (hn i)
  refine h (high_kc_iff.mpr ⟨?_, ?_⟩)
  · have g := (k true).add (k false)
    rwa [← KC.add_re, ← add_mul, tintBy_add, one_mul] at g
  · have g := ((k true).sub (k false)).neg
    rwa [← KC.sub_re, ← sub_mul, tintBy_sub, KC.mul_re, KC.I_re, KC.I_im,
      zero_mul, one_mul, zero_sub, neg_neg] at g

def digit (i j : Bool) : Fin 4 :=
  if i then (if j then 0 else 1) else (if j then 3 else 2)

theorem digit_spec (i j) :
    KC.I ^ (digit i j).val =
      (if i then (1:K) else -1) • tintBy true + (if j then (1:K) else -1) • tintBy false := by
  cases i <;> cases j
  · change KC.I ^ 2 = (-1:K) • _ + (-1:K) • _
    rw [KC.I_sq, ← smul_add, tintBy_add, neg_one_smul]
  · change KC.I ^ (2+1) = (-1:K) • _ + (1:K) • _
    rw [pow_succ, KC.I_sq, neg_one_mul, ← tintBy_sub, neg_sub, neg_one_smul, one_smul]
    exact sub_eq_neg_add ..
  · change KC.I ^ 1 = (1:K) • _ + (-1:K) • _
    rw [pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg, tintBy_sub]
  · change KC.I ^ 0 = (1:K) • _ + (1:K) • _
    rw [pow_zero, one_smul, one_smul, tintBy_add]

/-! ## Forms -/

variable [Request] [Design] [Forecast]
variable {B S : Type} [Reps B S]

abbrev CForm := Beat → Ribbon → KC

structure CForms (s : Stage) (g : Game) (c : B → CForm) : Prop where
  add (b) {i v w} : Valid s g i v → Valid s g i w → c b i (v+w) = c b i v + c b i w
  smul (b) {i v} : Valid s g i v → ∀ t : KC, Valid s g i (t • v) →
    c b i (t • v) = t * c b i v
  lifts {D R : Type} [Reps D R] {U : Set D} {b : D → B} {i : D → Beat} {v : D → Ribbon} :
    LiftsOn b U → LiftsOn i U → Rows v U → (∀ d ∈ U, Valid s g (i d) (v d)) →
    LiftsOn (fun d => c (b d) (i d) (v d)) U

abbrev CTarget (s : Stage) (g : Game) (y : CForm) :=
  CForms s g (fun _ : Unit => y)

def realForm (y : CForm) : Form :=
  fun i v => (y i v).re

def encoded (c : B → CForm) : B × Bool → Form :=
  fun a i v => (tintBy a.2 * c a.1 i v).re

variable {s : Stage} {G : Rest} {g : Game} {c : B → CForm} {y : CForm}
variable {i : Beat} {v : Ribbon}

theorem CForms.smulK (hc : CForms s g c) (b) (hv : Valid s g i v) (t : K) :
    c b i (t • v) = t • c b i v := by
  have e : KC.ofK t • v = t • v := by
    funext a
    exact (KC.smul_def ..).symm
  rw [← e, hc.smul b hv _ (e.symm ▸ hv.smul t), KC.smul_def]

theorem CTarget.real (hy : CTarget s g y) : Target s g (realForm y) where
  add _ _ _ _ hv hw := congrArg KC.re (hy.add () hv hw) |>.trans (KC.add_re ..)
  smul _ _ _ hv t := congrArg KC.re (hy.smulK () hv t) |>.trans (KC.smul_re ..)
  lifts hd hi hv h := (hy.lifts hd hi hv h).re

theorem CForms.encode (hc : CForms s g c) : Forms s g (encoded c) where
  add a _ _ _ hv hw := by
    unfold encoded
    rw [hc.add a.1 hv hw, mul_add, KC.add_re]
  smul a _ _ hv t := by
    unfold encoded
    rw [hc.smulK a.1 hv, mul_smul_comm, KC.smul_re]
  lifts ha hi hv h := ((ha.snd.standard _).mul (hc.lifts ha.fst hi hv h)).re

variable [Tabular B]

def prize (c : B → CForm) (d : B → Fin 4) : CForm :=
  fun i v => ∫ᶻ b, KC.I ^ (d b).val * c b i v ∂tabZ B

theorem paid [GenericTheory] (hc : CForms s g c) (hv : Valid s g i v)
    {a} (ha : Lifts a) :
    (prize c (fun b => digit (a (b, true)) (a (b, false))) i v).re =
    payment (encoded c) (signVec a) i v := by
  rw [prize, re_integralZ, payment, tabInt_prod (ha.tabSignVec.mul (hc.encode.lifts_test hv))]
  refine tabInt_congr fun b => ?_
  rw [digit_spec, add_mul, smul_mul_assoc, smul_mul_assoc, KC.add_re, KC.smul_re, KC.smul_re,
    tabInt_bool]
  rfl

theorem prize_smul (hc : CForms s g c) (d) (hv : Valid s g i v)
    (t : KC) (hw : Valid s g i (t • v)) :
    prize c d i (t • v) = t * prize c d i v := by
  unfold prize
  rw [← integralZ_const_mul_c]
  exact tabInt_congr fun b => by rw [hc.smul b hv t hw, mul_left_comm]

/-! ## Complex detection -/

variable [Temper]

structure CRich (s : Stage) (G : Rest) (g : Game) (c : B → CForm) : Prop where
  stage : s.Valid
  calm : Calm s G
  forms : CForms s g c
  blocks : ∃ t : B → Beat, ∀ b i v, Valid s g i v → i ≠ t b → c b i v = 0
  count : Price (-1.09 * repFee s) (tabCard B)
  upper (b i v) : Valid s g i v → Sized s G (ear i) v →
    Price (-0.001 * repFee s) (c b i v)
  lower : ∃ r : Roster B, r.Valid s ∧
    ∀ i v, Valid s g i v → Sized s G (ear i) v → ∀ a : r.Bin,
      ∃ b, r.assign b = a ∧ Low (0.001 * repFee s) (c b i v)

namespace CRich

theorem rich (h : CRich s G g c) : Rich s G g (encoded c) where
  stage := h.stage
  calm := h.calm
  forms := h.forms.encode
  blocks := by
    obtain ⟨t, ht⟩ := h.blocks
    exact ⟨fun a => t a.1, fun a i v hv hi => by
      rw [encoded, ht _ _ _ hv hi, mul_zero, KC.zero_re]⟩
  count := by
    rw [tabCard_prod, tabCard_fintype (A := Bool)]
    exact (h.count.mul (.natCast _)).mono (add_zero _).ge
  upper a i v hv hz :=
    ((price_tintBy a.2).mul (h.upper a.1 i v hv hz)).re.mono (zero_add _).ge

  lower := by
    obtain ⟨r, hr, k⟩ := h.lower
    refine ⟨⟨r.Bin, fun b => r.assign b.1⟩, ⟨LiftsOn.id.fst.post hr.lifts, hr.many⟩, ?_⟩
    intro i v hv hz a
    obtain ⟨b, hb, hz⟩ := k i v hv hz a
    obtain ⟨d, hd⟩ := tintBy_low hz
    exact ⟨(b, d), hb, hd⟩

variable [Fourier] [TemperLaw]

/-- Compare normalizations on rays related by a quarter turn. -/
theorem rotate (h : CRich s G g c) (hi : i ≠ 0)
    (hv : Valid s g i v) (hz : Sized s G (ear i) v) :
    ∃ a : K, Sized s G (ear i) ((a • KC.I) • v) ∧ Low (0.002 * repFee s) a := by
  have hn : v ≠ 0 := fun e =>
    (TemperLaw.size h.stage h.calm (hv.eligible h.stage) hz).lower (e ▸ Price.zero)
  obtain ⟨a, -, ha⟩ := TemperLaw.resize h.stage h.calm ((hv.smulC _ hi).eligible h.stage)
    (smul_ne_zero KC.I_ne_zero hn)
  rw [← smul_assoc] at ha
  have hw := hv.smulC (a • KC.I) hi
  obtain ⟨r, hr, k⟩ := h.lower
  obtain ⟨j⟩ := tabCard_ne_zero_iff.mp hr.many.low.ne_zero
  obtain ⟨b, -, hb⟩ := k i _ hw ha j
  rw [h.forms.smul b hv _ hw, KC.smul_def] at hb
  refine ⟨a, ha, fun ah => hb ?_⟩
  exact ((ah.ofK.mul_price Price.I).mul_price (h.upper b i v hv hz)).mono
    (by eprice [s.weight_pos])

theorem finish (h : CRich s G g c) (hy : CTarget s g y)
    (hv : Valid s g i v) (hz : Sized s G (ear i) v)
    (hr : i = 0 → (y i v).im = 0) {d}
    (hp : ∀ w, Valid s g i w → Sized s G (ear i) w →
      Price (-0.55 * repFee s) (prize c d i w - y i w).re) :
    Price (-0.552 * repFee s) ((if i = 0 then KC.ofK (prize c d i v).re
      else prize c d i v) - y i v) := by
  have p := (hp v hv hz).mono (show -0.552 * repFee s ≤ _ by eprice [s.weight_pos])
  split
  · refine price_kc_iff.mpr ⟨?_, ?_⟩
    · rw [KC.sub_re, KC.ofK_re, ← KC.sub_re]; exact p
    · rw [KC.sub_im, KC.ofK_im, hr ‹_›, sub_zero]; exact Price.zero
  next hi =>
    refine price_kc_iff.mpr ⟨p, ?_⟩
    obtain ⟨a, ha, hl⟩ := h.rotate hi hv hz
    have hw := hv.smulC (a • KC.I) hi
    have e : y i ((a • KC.I) • v) = (a • KC.I) * y i v := hy.smul () hv _ hw
    have hh := hp _ hw ha
    rw [prize_smul h.forms d hv _ hw, e, ← mul_sub, smul_mul_assoc,
      KC.smul_re, KC.mul_re, KC.I_re, KC.I_im, zero_mul, one_mul, zero_sub] at hh
    have g := (hh.div hl).neg
    rw [mul_div_cancel_left₀ _ hl.ne_zero, neg_neg] at g
    exact g.mono (by eprice [s.weight_pos])

/-- Approximate the target in the complex testing price (including at
DC where the comparison is real). -/
theorem decode [GenericTheory] [IntegrationTheory] [TableTheory]
    (h : CRich s G g c) (hy : CTarget s g y)
    (hr : ∀ v, Valid s g 0 v → (y 0 v).im = 0)
    (hp : AtMost s G g (-0.9 * repFee s) (realForm y)) :
    ∃ d, Lifts d ∧ ∀ i v, Valid s g i v → Sized s G (ear i) v →
      Price (-0.552 * repFee s) ((if i = 0 then KC.ofK (prize c d i v).re
        else prize c d i v) - y i v) := by
  obtain ⟨a, ha, k⟩ := h.rich.sign_round hy.real hp
  refine ⟨fun b => digit (a (b, true)) (a (b, false)), ?_, fun i v hv hz => ?_⟩
  · have l (u) : Lifts (fun b => a (b, u)) := (LiftsOn.id.pair (.const u)).post ha
    exact ((l true).pair (l false)).standard (Function.uncurry digit)
  · refine h.finish hy hv hz (by rintro rfl; exact hr v hv) fun w hw hw' => ?_
    rw [KC.sub_re, paid h.forms hw ha]
    exact k i w hw hw'

end CRich

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Prize
