module

public import OAI.Analysis.AsymptoticField.JetScale
public import OAI.Analysis.AsymptoticField.JetTactic


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Filter Set
open scoped Topology

variable [Scale]
variable {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type}
variable [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- Positive-order jet bound, or full jet bound for the offset from the value. -/
@[jet_pred f]
def CJetOffset (P : Set X) (f : X → Y) (x : X) (A : ℝ) : Prop :=
  JetBound P (fun y => f y - f x) x A

variable {P P' : Set X} {x : X} {A B : ℝ}

namespace CJetOffset

variable {f g : X → Y}

theorem offset (hf : CJetOffset P f x A) : JetBound P (fun y => f y - f x) x A := hf

theorem nonneg (hf : CJetOffset P f x A) : 0 ≤ A := hf.offset.nonneg

@[jet_mono]
theorem mono (hf : CJetOffset P f x A) (h : A ≤ B) : CJetOffset P f x B :=
  hf.offset.mono h

theorem mono_set (hf : CJetOffset P f x A) (h : P' ⊆ P) : CJetOffset P' f x A :=
  hf.offset.mono_set h

theorem congr (hf : CJetOffset P f x A) (h : g =ᶠ[𝓝 x] f) :
    CJetOffset P g x A :=
  hf.offset.congr (h.sub (Eventually.of_forall fun _ => h.self_of_nhds))

@[jet_rule 1100]
theorem const (c : Y) : CJetOffset P (fun _ => c) x 0 := by
  simpa [CJetOffset] using JetBound.const (P := P) (x := x) (0 : Y)

@[jet_rule]
theorem prod {g : X → Z} (hf : CJetOffset P f x A) (hg : CJetOffset P g x B) :
    CJetOffset P (fun y => (f y, g y)) x (max A B) :=
  hf.offset.prod hg.offset

@[jet_rule]
theorem fst {f : X → Y × Z} (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => (f y).1) x A :=
  hf.offset.fst

@[jet_rule]
theorem snd {f : X → Y × Z} (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => (f y).2) x A :=
  hf.offset.snd

theorem prod_same {h : X → Z} (hf : CJetOffset P f x A) (hh : CJetOffset P h x A) :
    CJetOffset P (fun y => (f y, h y)) x A := (hf.prod hh).mono (max_le le_rfl le_rfl)

theorem const_unit (y : Y) :
    CJetOffset P (fun _ => y) x 1 := (const y).mono zero_le_one

end CJetOffset

/-! ## Conversions and composition -/

section

variable [ModelVectorSpace Y Y₀] {f : X → Y}

theorem CJetOffset.toMap (hf : CJetOffset P f x A) :
    PositiveOrderJetBound P f x {v | ‖v‖ ≤ A} :=
  (hf.offset.map.add_const (f x)).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

theorem PositiveOrderJetBound.toOffset (hf : PositiveOrderJetBound P f x {v | ‖v‖ ≤ A}) (h : 0 ≤ A) :
    CJetOffset P f x A :=
  (hf.sub_const (f x)).cjet (by simpa)

theorem CJetOffset.ofMap (hf : PositiveOrderJetBound P f x {v | ‖v‖ ≤ A}) (h : 0 ≤ A) :
    CJetOffset P f x A :=
  hf.toOffset h

theorem JetBound.toOffset (hf : JetBound P f x A) : CJetOffset P f x A :=
  hf.map.toOffset hf.nonneg

namespace CJetOffset

theorem cjet (hf : CJetOffset P f x A) (h : ‖f x‖ ≤ A) : JetBound P f x A :=
  hf.toMap.cjet h

theorem cjet_max (hf : CJetOffset P f x A) : JetBound P f x (max A ‖f x‖) :=
  (hf.mono (le_max_left ..)).cjet (le_max_right ..)

theorem reg (hf : CJetOffset P f x A) : RegularAt f x :=
  hf.toMap.reg

end CJetOffset

theorem CJetOffset.id_box (y : Y) (h : 0 ≤ A) :
    CJetOffset {v | ‖v‖ ≤ A} (fun z => z) y A :=
  .ofMap (.id_box y h) h

theorem CJetOffset.id_closedBall (y : Y) (h : 0 ≤ A) :
    CJetOffset (Metric.closedBall 0 A) (fun z => z) y A := by
  rw [← um_box_eq]
  exact .id_box y h

theorem CJetOffset.of_clm [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    (L : X →L[𝓡] Y) (h0 : 0 ≤ A) (h : ∀ v ∈ P, ‖L v‖ ≤ A) :
    CJetOffset P L x A :=
  ofMap (.of_clm L (by simpa) (fun v => h v)) h0

/-- Unit jet variable at the specified point. -/
theorem varJet (y : Y) : CJetOffset {v | ‖v‖ ≤ 1} (fun z => z) y 1 :=
  .id_box y zero_le_one

variable {Q : Set Y} {g : Y → Z} [ModelVectorSpace Z Z₀]

theorem CJetOffset.comp (hg : CJetOffset Q g (f x) B) (hf : PositiveOrderJetBound P f x Q) :
    CJetOffset P (fun y => g (f y)) x B :=
  hg.offset.comp hf

theorem CJetOffset.comp_ball (hg : CJetOffset {v | ‖v‖ ≤ A} g (f x) B)
    (hf : CJetOffset P f x A) : CJetOffset P (fun y => g (f y)) x B :=
  hg.comp hf.toMap

theorem JetBound.comp_offset (hg : JetBound {v | ‖v‖ ≤ A} g (f x) B)
    (hf : CJetOffset P f x A) : JetBound P (fun y => g (f y)) x B :=
  hg.comp hf.toMap

theorem CJetOffset.wave {f : X → 𝓡} (hf : CJetOffset P f x A) (h : A ≤ 1) :
    JetBound P (fun y => wave (f y)) x 1 :=
  (cjet_wave _).comp_offset (hf.mono h)

-- Convenience variants for chaining left-to-right.
namespace CJetOffset
variable {w : Y → Z}

theorem feed (hf : CJetOffset P f x A) (hw : JetBound {v | ‖v‖ ≤ A} w (f x) B) :
    JetBound P (fun y => w (f y)) x B := hw.comp_offset hf

theorem feedOffset (hf : CJetOffset P f x A) (hw : CJetOffset {v | ‖v‖ ≤ A} w (f x) B) :
    CJetOffset P (fun y => w (f y)) x B := hw.comp_ball hf

end CJetOffset

end

/-! ## Arithmetic (estimates sensitive to value and positive derivatives separately) -/

namespace CJetOffset

variable [ModelVectorSpace Y Y₀] {f g : X → Y}

@[jet_rule]
theorem add (hf : CJetOffset P f x A) (hg : CJetOffset P g x B) :
    CJetOffset P (fun y => f y + g y) x (max A B) :=
  (hf.offset.add hg.offset).congr (Eventually.of_forall fun _ => add_sub_add_comm ..)

@[jet_rule]
theorem neg (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => -f y) x A :=
  hf.offset.neg.congr (Eventually.of_forall fun _ => by simp [sub_eq_add_neg, add_comm])

@[jet_rule]
theorem sub (hf : CJetOffset P f x A) (hg : CJetOffset P g x B) :
    CJetOffset P (fun y => f y - g y) x (max A B) :=
  (hf.offset.sub hg.offset).congr (Eventually.of_forall fun _ => sub_sub_sub_comm ..)

theorem add_same (hf : CJetOffset P f x A) (hg : CJetOffset P g x A) :
    CJetOffset P (fun y => f y + g y) x A := (hf.add hg).mono (max_le le_rfl le_rfl)

theorem sub_same (hf : CJetOffset P f x A) (hg : CJetOffset P g x A) :
    CJetOffset P (fun y => f y - g y) x A := (hf.sub hg).mono (max_le le_rfl le_rfl)

@[jet_rule 1010]
theorem add_const (hf : CJetOffset P f x A) (c : Y) :
    CJetOffset P (fun y => f y + c) x A :=
  (hf.add (const c)).mono (max_le le_rfl hf.nonneg)

@[jet_rule 1010]
theorem sub_const (hf : CJetOffset P f x A) (c : Y) :
    CJetOffset P (fun y => f y - c) x A :=
  (hf.sub (const c)).mono (max_le le_rfl hf.nonneg)

@[jet_rule 1010]
theorem const_add (c : Y) (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => c + f y) x A :=
  ((const c).add hf).mono (max_le hf.nonneg le_rfl)

@[jet_rule 1010]
theorem const_sub (c : Y) (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => c - f y) x A :=
  ((const c).sub hf).mono (max_le hf.nonneg le_rfl)

@[jet_rule]
theorem clm [FiniteDimensional 𝓡 Y] [ModelVectorSpace Z Z₀]
    (hf : CJetOffset P f x A) (L : Y →L[𝓡] Z) :
    CJetOffset P (fun y => L (f y)) x (‖L‖ * A) :=
  (hf.offset.clm L).congr (Eventually.of_forall fun _ => (map_sub L ..).symm)

@[jet_rule]
theorem smul {r : X → 𝓡} (hr : CJetOffset P r x A) (hf : CJetOffset P f x B) :
    CJetOffset P (fun y => r y • f y) x
      (max (A * max B ‖f x‖) (‖r x‖ * B)) :=
  ((hr.offset.smul hf.cjet_max).add ((JetBound.const (r x)).smul hf.offset)).congr
    (Eventually.of_forall fun _ => by
      beta_reduce
      rw [sub_smul, smul_sub, sub_add_sub_cancel])

@[jet_rule 1010]
theorem const_smul (c : 𝓡) (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => c • f y) x (‖c‖ * A) :=
  ((JetBound.const c).smul hf.offset).congr (Eventually.of_forall fun _ => (smul_sub ..).symm)

end CJetOffset

namespace CJetOffset

variable {𝕜 : Type} [RCLike 𝕜] {f g : X → Col 𝕜}

@[jet_rule]
theorem mul (hf : CJetOffset P f x A) (hg : CJetOffset P g x B) :
    CJetOffset P (fun y => f y * g y) x
      (max (A * max B ‖g x‖) (‖f x‖ * B)) :=
  ((hf.offset.mul hg.cjet_max).add ((JetBound.const (f x)).mul hg.offset)).congr
    (Eventually.of_forall fun _ => by
      beta_reduce
      rw [sub_mul, mul_sub, sub_add_sub_cancel])

@[jet_rule 1010]
theorem const_mul (c : Col 𝕜) (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => c * f y) x (‖c‖ * A) :=
  ((JetBound.const c).mul hf.offset).congr (Eventually.of_forall fun _ => (mul_sub ..).symm)

@[jet_rule 1010]
theorem mul_const (hf : CJetOffset P f x A) (c : Col 𝕜) :
    CJetOffset P (fun y => f y * c) x (A * ‖c‖) :=
  (hf.offset.mul (JetBound.const c)).congr (Eventually.of_forall fun _ => (sub_mul ..).symm)

@[jet_rule]
theorem inv (hf : CJetOffset P f x A) (hne : f x ≠ 0) (h : A ≤ ‖f x‖) :
    CJetOffset P (fun y => (f y)⁻¹) x (‖f x‖⁻¹ * A * ‖f x‖⁻¹) :=
  hf.offset.inv_diff ((hf.mono h).cjet le_rfl) (.const _) (norm_pos_iff.mpr hne) rfl rfl

@[jet_rule]
theorem div (hf : CJetOffset P f x A) (hg : CJetOffset P g x B)
    (hne : g x ≠ 0) (h : B ≤ ‖g x‖) :
    CJetOffset P (fun y => f y / g y) x
      (max (A * ‖g x‖⁻¹) (‖f x‖ * (‖g x‖⁻¹ * B * ‖g x‖⁻¹))) := by
  simp only [div_eq_mul_inv]
  apply (hf.mul (hg.inv hne h)).mono
  rw [norm_inv, max_eq_right (b := ‖g x‖⁻¹)]
  have hp : 0 < ‖g x‖ := norm_pos_iff.mpr hne
  apply mul_le_of_le_one_left (inv_nonneg.mpr hp.le)
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)).trans_eq (inv_mul_cancel₀ hp.ne')

@[jet_rule 1010]
theorem div_const (hf : CJetOffset P f x A) (c : Col 𝕜) :
    CJetOffset P (fun y => f y / c) x (A / ‖c‖) := by
  simpa only [norm_inv, div_eq_mul_inv] using hf.mul_const c⁻¹

@[jet_rule 1010]
theorem const_div (c : Col 𝕜) (hg : CJetOffset P g x B) (hne : g x ≠ 0) (h : B ≤ ‖g x‖) :
    CJetOffset P (fun y => c / g y) x (‖c‖ * (‖g x‖⁻¹ * B * ‖g x‖⁻¹)) := by
  simp only [div_eq_mul_inv]
  exact (hg.inv hne h).const_mul c

@[jet_rule]
theorem pow (hf : CJetOffset P f x A) (n : ℕ) :
    CJetOffset P (fun y => f y ^ n) x (A * max A ‖f x‖ ^ (n - 1)) := by
  cases n with
  | zero =>
    simp only [pow_zero, Nat.zero_sub, mul_one]
    exact (const _).mono hf.nonneg
  | succ n =>
    simp only [Nat.succ_sub_one]
    induction n with
    | zero => simpa only [Nat.succ_eq_add_one, zero_add, pow_one, pow_zero, mul_one]
    | succ n ih =>
      simp only [pow_succ _ (n + 1)]
      apply (ih.mul hf).mono
      rw [norm_pow, mul_assoc A, ← pow_succ]
      apply max_le le_rfl
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _) hf.nonneg

end CJetOffset

namespace CJetOffset

variable {f : X → 𝓒}

@[jet_rule 1010]
theorem cre (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => cre (f y)) x A :=
  hf.offset.cre.congr (Eventually.of_forall fun _ => (map_sub _ ..).symm)

@[jet_rule 1010]
theorem cim (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => cim (f y)) x A :=
  hf.offset.cim.congr (Eventually.of_forall fun _ => (map_sub _ ..).symm)

@[jet_rule]
theorem star (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => star (f y)) x A :=
  hf.offset.star.congr (Eventually.of_forall fun _ => (star_sub ..).symm)

@[jet_rule]
theorem ofReal {f : X → 𝓡} (hf : CJetOffset P f x A) :
    CJetOffset P (fun y => (f y : 𝓒)) x A :=
  hf.offset.ofReal.congr (Eventually.of_forall fun _ => (map_sub _ ..).symm)

end CJetOffset

/-! ## Derivatives and scaling -/

variable {f : X → Y}

theorem CJetOffset.dirDerivWithin_ball [ModelVectorSpace Y Y₀] {r : ℝ}
    (hf : CJetOffset {v | ‖v‖ ≤ r} f x A) (hr : 0 < r) (v : X) :
    JetBound {v | ‖v‖ ≤ r} (dirDerivWithin univ v f) x (‖v‖ * (A / r)) :=
  hf.toMap.dirDerivWithin_ball hr v

/-- Gain a scaling factor by shrinking the cap of directions. -/
theorem CJetOffset.shrink (hf : CJetOffset P f x A)
    {r : 𝓡} (hr : r ≠ 0) (hp : P' ⊆ P) (hrp : ∀ v ∈ P', r • v ∈ P) :
    CJetOffset P' f x (A / ‖r‖) := by
  refine JetBound.of_dirDerivWithin hf.offset.reg ?_ (fun v hv =>
    (hf.offset.dirDerivWithin_of_smul_mem hr (hrp v hv)).mono_set hp)
  simpa using div_nonneg hf.nonneg (norm_nonneg r)

variable {r R : ℝ}

theorem CJetOffset.narrow (h : CJetOffset {v | ‖v‖ ≤ R} f x A)
    (hr : 0 < r) (hl : r ≤ R) (ha : r / R * A ≤ B) :
    CJetOffset {v | ‖v‖ ≤ r} f x B :=
  (h.offset.map.narrow hr hl ha).cjet (by
    simpa using (mul_nonneg (div_nonneg hr.le (hr.le.trans hl)) h.nonneg).trans ha)

theorem CJetOffset.narrow_ball (h : CJetOffset (Metric.closedBall 0 R) f x A)
    (hr : 0 < r) (hl : r ≤ R) (ha : r / R * A ≤ B) :
    CJetOffset (Metric.closedBall 0 r) f x B := by
  rw [← um_box_eq] at h ⊢
  exact h.narrow hr hl ha

end AsymptoticField

end

end OAI.Analysis
