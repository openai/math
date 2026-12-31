module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.LowDegreeModelOfPressureMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic

/-!
# Quadratic coupling: estimates

Paper II A.8.7. The formulas apply to leading inputs supported on active
labels. Around the target label we require only pressure/grating size
bounds and small linear mismatch. Estimates are at fixed time.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Coupling

open Analysis.AsymptoticField Packet Frozen
open scoped FastCol FastPack

variable [Scale]

section

open FrequencyGraph

/-! ## Coupling coefficients -/

/-- Inverse speed gap (leading-order). -/
def invGap (i j : Label) : 𝓡 := K / D * fixed ((offset i - offset j)⁻¹)

/-- Product of the two inverse gaps to a given line. -/
def γ (i j k : Label) : 𝓡 := invGap i j * invGap i k

@[scoped trop_rule]
lemma norm_invGap (i j) : ‖invGap i j‖ ≤ ‖K‖ / ‖D‖ := by
  unfold invGap
  trop

@[scoped trop_rule]
lemma norm_gamma (i j k) : ‖γ i j k‖ ≤ (‖K‖ / ‖D‖) ^ 2 := by
  unfold γ
  trop

/-- The three speed offsets are separated. -/
structure Spaced (i j k : Label) : Prop where
  ij : offset i ≠ offset j
  ik : offset i ≠ offset k
  jk : offset j ≠ offset k

/-- Scalar relations giving exactly the coupling coefficient. -/
structure Triad (I J L : Label) (c : 𝓡) : Prop where
  spaced : Spaced I J L
  coeff : γ I J L * vacuum I = -c ∧ γ J I L * vacuum J = -c
  cancel : γ J I L * vacuum J + γ L I J * vacuum L = 0

private lemma γ_mul_vacuum (i j k : Label) :
    γ i j k * vacuum i = (K / D) ^ 2 *
      fixed ((offset i - offset j)⁻¹ * (offset i - offset k)⁻¹ * |Label.a i|⁻¹) := by
  rw [fixed_mul, fixed_mul, γ, invGap, invGap, vacuum]
  ring

omit [Scale] in
lemma offset_mul (l : Label) : offset l * Label.a l = -Label.b l := by
  by_cases h : Label.a l = 0
  · rw [h, Label.b_eq_zero (Label.a_eq_zero.mp h), neg_zero, mul_zero]
  · exact div_mul_cancel₀ _ h

omit [Scale] in
private lemma midpoint {x y z a b c : ℝ} (hs : a * b < 0) (hc : c = a - b)
    (h : z * c = x * a - y * b) :
    (x - z) * |c| = (x - y) * |b| ∧ (z - y) * |c| = (x - y) * |a| := by
  subst c
  rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [abs_of_pos ha, abs_of_neg hb, abs_of_pos (sub_pos.mpr (hb.trans ha))]
    exact ⟨by linear_combination -h, by linear_combination h⟩
  · rw [abs_of_neg ha, abs_of_pos hb, abs_of_neg (sub_neg.mpr (ha.trans hb))]
    exact ⟨by linear_combination h, by linear_combination -h⟩

private lemma triad {i j k : Label} (hk : k = i - j)
    (hs : Label.a i * Label.a j < 0) (hij : offset i ≠ offset j) :
    Triad i j k ((K / D) ^ 2 * fixed
      (-|Label.a i - Label.a j| / (|Label.a i| * |Label.a j| * (offset i - offset j) ^ 2))) := by
  have hk' : Label.a k = Label.a i - Label.a j := by rw [hk, map_sub]
  obtain ⟨hxz, hzy⟩ := midpoint (x := offset i) (y := offset j) (z := offset k) hs hk'
    (by rw [offset_mul, offset_mul, offset_mul, hk, map_sub, neg_sub', sub_neg_eq_add])
  have a := abs_ne_zero.mpr (left_ne_zero_of_mul hs.ne)
  have b := abs_ne_zero.mpr (right_ne_zero_of_mul hs.ne)
  have xy := sub_ne_zero.mpr hij
  have xz := left_ne_zero_of_mul (hxz.trans_ne (mul_ne_zero xy b))
  have zy := left_ne_zero_of_mul (hzy.trans_ne (mul_ne_zero xy a))
  rw [← hk', neg_div, fixed_neg, mul_neg]
  refine ⟨⟨hij, sub_ne_zero.mp xz, (sub_ne_zero.mp zy).symm⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [γ_mul_vacuum, neg_neg]
    apply congrArg (fun x : ℝ => (K / D) ^ 2 * fixed x)
    field_simp
    exact hxz.symm
  · rw [γ_mul_vacuum, neg_neg]
    apply congrArg (fun x : ℝ => (K / D) ^ 2 * fixed x)
    rw [← neg_sub (offset i) (offset j), ← neg_sub (offset k) (offset j)]
    field_simp
    exact hzy.symm
  · rw [γ_mul_vacuum, γ_mul_vacuum, ← mul_add, ← fixed_add]
    refine mul_eq_zero_of_right _ ((congrArg (fixed (F := ℝ)) ?_).trans fixed_zero)
    rw [mul_right_comm, mul_right_comm (offset k - offset i)⁻¹,
      ← mul_inv, ← mul_inv (offset k - offset i),
      ← neg_sub (offset i) (offset j), ← neg_sub (offset i) (offset k),
      neg_mul, neg_mul, hxz, ← mul_add, ← neg_sub (offset k) (offset j)]
    simp only [inv_neg, neg_add_cancel, mul_zero]

variable {r : FrequencyGraph} {i j : r.Idx}

/-- Coupling coefficient, including speed units. -/
def factor (i j : r.Idx) : 𝓡 := (K / D) ^ 2 * fixed (r.coupling i j)

lemma edge (h : r.Adj i j) (n σ) :
    Triad (r.atLabel i n σ) (r.atLabel j n σ) (r.ctrl i j) (factor i j) :=
  triad (r.at_sub_at i j n σ).symm h.sign (offset_ne h.ne)

lemma forward (h : r.Adj i j) (n σ) :
    (γ (r.atLabel i n σ) (r.atLabel j n σ) (r.ctrl i j) : 𝓒) =
      -(absFreq (r.atLabel i n σ) * (factor i j : 𝓒)) := by
  rw [← map_mul, ← map_neg, ← mul_neg, ← (edge h n σ).coeff.1,
    mul_left_comm, absFreq_mul (r.active_at ..).isK, mul_one]

end

/-! ## Active support -/

omit [Scale] in
lemma part_iff {ι E : Type} [NormedAddCommGroup E] {p : ι → Prop} {f : Pack ι E} :
    f.part p = f ↔ ∀ l, ¬p l → f l = 0 := by
  refine ⟨fun h l hl => by rw [← h, Pack.part_neg _ _ hl], fun h => Pack.ext fun l => ?_⟩
  classical
  rw [Pack.part_apply]
  split
  · rfl
  · exact (h _ ‹¬p l›).symm

lemma kp_of_off {p : Skt} (h : ∀ l, ¬Label.isK l → p l = 0) : kp p = p :=
  part_iff.mpr h

variable {r : FrequencyGraph}

/-- Support allowance: active in general; in narrow width
we'll be able to take pure waves only. -/
def live (r : FrequencyGraph) : Width → Label → Prop
  | .narrow => r.PureWave
  | .wide => r.Active

omit [Scale] in
lemma live_pure {l} (h : r.PureWave l) (w) : live r w l := by
  cases w
  · exact h
  · exact h.active

/-- Structural conditions on leading pressure/grating. -/
structure ActiveField (r : FrequencyGraph) (w : Width) (p : Skt) : Prop where
  field : Macro w p
  waves (l) : p l ≠ 0 → live r w l

namespace ActiveField

variable {w : Width} {p : Skt}

lemma wide (hp : ActiveField r w p) : ActiveField r .wide p := by
  cases w
  · exact ⟨hp.field.widen, fun l hl => FrequencyGraph.PureWave.active (hp.waves l hl)⟩
  · exact hp

lemma off (hp : ActiveField r w p) (l) (hl : ¬r.Active l) : p l = 0 := by
  by_contra h
  exact hl (hp.wide.waves l h)

lemma kpart (hp : ActiveField r w p) : kp p = p :=
  kp_of_off (fun l h => hp.off l (fun hl => h hl.isK))

end ActiveField

/-! ## Coupling cue

Pressure product (at target = neighbor + controller), direct strike
(a local forcing term in mismatch), and the cue of the neighbors.
-/

section

variable (p : Skt) (i : r.Idx) (n : ℤ) (σ : ℚ) (j : r.Idx)

/-- Packet of the product at the target label (neighbor coefficient times controller). -/
def mix : Skt :=
  Pack.single (r.atLabel i n σ) (p (r.atLabel j n σ) * p (r.ctrl i j))

lemma mix_apply :
    mix p i n σ j (r.atLabel i n σ) = p (r.atLabel j n σ) * p (r.ctrl i j) :=
  Pack.single_self ..

/-- Direct coupling from one neighbor. -/
def strike : Skt := (factor i j : 𝓒) • mix p i n σ j

lemma strike_apply :
    strike p i n σ j (r.atLabel i n σ) =
      factor i j • (p (r.atLabel j n σ) * p (r.ctrl i j)) := by
  rw [strike, Pack.smul_apply, mix_apply, algebraMap_smul]

/-- Summed direct coupling there, used for both binding and spin.
In the quadratic mismatch equation its dispersion correction is also present;
see `quadApprox`. -/
def cue : Skt := ∑ j ∈ r.neighbors i, strike p i n σ j

lemma kp_mix : kp (mix p i n σ j) = mix p i n σ j := by
  refine kp_of_off (fun l hl => ?_)
  have ne : r.atLabel i n σ ≠ l := by rintro rfl; exact hl (r.active_at ..).isK
  rw [mix, Pack.single_of_ne ne.symm]

lemma kp_cue : kp (cue p i n σ) = cue p i n σ := by
  simp only [cue, strike, map_sum, map_smul, kp_mix]

end

lemma macro_mix {w p} (hp : Macro w p) (i : r.Idx) (n σ j) : Macro w (mix p i n σ j) := by
  have e : r.atLabel i n σ = r.atLabel j n σ + r.ctrl i j := by
    rw [← r.at_sub_at _ _ n σ, add_sub_cancel]
  have hs (l) := Macro.single (hp.t l) (hp.z l) (hp.core l)
  rw [mix, e, ← Pack.single_mul_single]
  exact (hs _).mul (hs _)

lemma macro_strike {w p} (hp : Macro w p) (i : r.Idx) (n σ j) :
    Macro w (strike p i n σ j) :=
  (macro_mix hp i n σ j).csmul _

lemma macro_cue {w p} (hp : Macro w p) (i : r.Idx) (n σ) : Macro w (cue p i n σ) :=
  .sum (fun j _ => macro_strike hp i n σ j)

/-! ## Estimates -/

variable [Data]

/-- Pointwise-in-time tests at some one label. -/
structure Charge (p b : Skt) (t : 𝓡) (l : Label) (S : ℝ) : Prop where
  pres (z) : ‖p l (t, z)‖ ≤ S
  grat (z) : ‖K‖ * ‖b l (t, z)‖ ≤ S
  mismatch (z) : ‖disp p l (t, z) + K • b l (t, z)‖ ≤ S / ‖D‖

/-- Tests at all the interacting labels. -/
structure Charged (p b : Skt) (t : 𝓡) (i : r.Idx) (n : ℤ) (σ : ℚ) (S M : ℝ) : Prop where
  time : t ∈ timeTile.dom
  s_nonneg : 0 ≤ S
  m_nonneg : 0 ≤ M
  wing (j) : r.Adj i j → Charge p b t (r.atLabel j n σ) S
  ctrl (j) : r.Adj i j → Charge p b t (r.ctrl i j) M

/-- Error budget at natural pressure scales S and M. -/
def cost (S M : ℝ) := (‖K‖ / ‖D‖) ^ 2 * S * M * Real.exp (-0.75 * Ex.D)

/-- Effective quadratic mismatch, for a critical temporal line. -/
def quadApprox (p : Skt) (i : r.Idx) (n : ℤ) (σ : ℚ) (t z : 𝓡) : 𝓒 :=
  let I := r.atLabel i n σ
  let f := cue p i n σ
  f I (t, z) - absFreq I * disp f I (t, z)

/-- Effective quadratic contribution on spinning levels. -/
def outerApprox (p : Skt) (i : r.Idx) (n : ℤ) (σ : ℚ) (t z y : 𝓡) : 𝓒 :=
  let I := r.atLabel i n σ
  ∑ j ∈ r.neighbors i,
    let J := r.atLabel j n σ
    let L := r.ctrl i j
    γ I J L • outer (mix p i n σ j) I ((t, z), y) +
      γ J I L • (outer p J ((t, z), y) * p L (t, z)) +
      γ L I J • (outer p L ((t, z), y) * p J (t, z))

/-- Error in the energy formula on spinning levels at resonant speeds. -/
def energyError (p : Skt) (i : r.Idx) (n : ℤ) (σ : ℚ) (t z y q : 𝓡) : 𝓒 :=
  let I := r.atLabel i n σ
  energy p p I (((t, z), y), q) -
    ∑ j ∈ r.neighbors i,
      let J := r.atLabel j n σ
      let L := r.ctrl i j
      γ I J L • (level p J ((t, z), y) * level p L ((t, z), y))

/-- Quadratic coupling estimates at this target. -/
structure Formulas (p b : Skt) (t : 𝓡) (i : r.Idx) (n : ℤ) (σ : ℚ) (S M : ℝ) : Prop where
  quad (z) : ‖quad p b (r.atLabel i n σ) (t, z) - quadApprox p i n σ t z‖ ≤ cost S M
  outer (z y) (hy : y ∈ yBand.dom) :
    ‖outBil p p (r.atLabel i n σ) ((t, z), y) - outerApprox p i n σ t z y‖ ≤ cost S M
  energy {z} (hz : ‖z‖ ≤ Real.exp Ex.b) {q} (hq : q ∈ qBand.dom)
    (hr : ‖Label.k (r.atLabel i n σ) * q - Label.ω (r.atLabel i n σ)‖ ≤ 1)
    {y} (hy : y ∈ yBand.dom) :
    ‖energyError p i n σ t z y q‖ ≤ cost S M ∧
    ‖energyError p i n σ t z y q - energyError p i n σ t z 0 q‖ ≤
      Real.exp (-Ex.e) * cost S M

class Theory : Prop where
  formulas {r : FrequencyGraph} {p b t} {i : r.Idx} {n σ S M} :
    ActiveField r .wide p → ActiveField r .wide b →
      Charged p b t i n σ S M → Formulas p b t i n σ S M

export Theory (formulas)

end HarmonicTransfer.Coupling

end

end OAI.MathematicalPhysics.NavierStokes
