module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.LengthOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAPI
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weyl operators for powers of a frequency length

For powers of the same function, symbol products quantize correctly
through subprincipal order: the bracket vanishes. This is particularly
useful in constructing and inverting the order shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped ContDiff Topology

variable {I : Type} [Fintype I] [DecidableEq I]

def lengthPowerSym (ℓ : PS 3 → ℝ) (p : ℝ) : MSym 3 I I :=
  homCut (fun z => ℓ z ^ p • 1)

def lengthPower (ℓ : PS 3 → ℝ) (p : ℝ) : FOp 3 I I :=
  weyl (lengthPowerSym ℓ p)

namespace LengthOK
open SmoothBranching

variable {Y : Mfd 3} [Pack Y] {ℓ : PS 3 → ℝ}

theorem power_sym (h : LengthOK Y ℓ) (p : ℝ) :
    Symb sharp 1 0 p (lengthPowerSym (I := I) ℓ p) :=
  ((h.rpow_good p).map
    (ContinuousLinearMap.toSpanSingleton ℝ (1 : Matrix I I ℂ))).cut_sym 0

theorem power_real (h : LengthOK Y ℓ) (p : ℝ) :
    RealOp (lengthPower (I := I) ℓ p) := by
  unfold lengthPower lengthPowerSym
  refine RealOp.qt_cut (fun x ξ hξ => ?_) _
  rw [h.even x ξ hξ]
  ext i j
  by_cases e : i = j <;> simp [e]

private theorem bracket_power (h : LengthOK Y ℓ) (p q : ℝ)
    {z : PS 3} (hz : 2 < eucl z.2) :
    pbracket (lengthPowerSym (I := I) ℓ p) (lengthPowerSym ℓ q) z = 0 := by
  have hn : z.2 ≠ 0 := by intro he; rw [he] at hz; norm_num [eucl] at hz
  have dℓ := ((h.smooth z hn).differentiableAt (by simp)).hasFDerivAt
  have de (t : ℝ) (v : PS 3) :
      fderiv ℝ (lengthPowerSym (I := I) ℓ t) z v =
        (t * ℓ z ^ (t - 1) * fderiv ℝ ℓ z v) • 1 := by
    have hc : ContinuousAt (fun z => eucl z.2) z := by unfold eucl; fun_prop
    have d := (((Real.hasDerivAt_rpow_const (p := t) (.inl (h.pos z hn).ne')).comp_hasFDerivAt
      z dℓ).smul_const (1 : Matrix I I ℂ)).congr_of_eventuallyEq
      (f₁ := lengthPowerSym ℓ t)
      ((hc.eventually (lt_mem_nhds hz)).mono fun _ he => homCut_eq (le_of_lt he))
    rw [d.fderiv]; rfl
  unfold pbracket
  apply Finset.sum_eq_zero
  intro i _
  rw [sub_eq_zero]
  unfold px pξ
  simp only [de, smul_mul_assoc, one_mul, smul_smul]
  congr 1
  ring

variable [QTAPI]

omit [DecidableEq I] in
private theorem weyl_sub {a c : Hy (MSym 3 I I)} {m : ℝ} (r : ℝ)
    (ha : Symb sharp 1 0 m a) (hc : Symb sharp 1 0 m c)
    (e : ∀ z : Hy (PS 3), 1 ≺[sharp] brk z.2 → Ev (a z = c z)) :
    StdOp sharp r (weyl a - weyl c) := by
  have hd : Symb sharp 1 0 r (a - c) :=
    (ha.sub hc).change_high (SymOn.zero.congr_high fun z hz =>
      (e z hz).mono fun e => (sub_eq_zero.mpr e).symm)
  simpa only [map_sub] using hd.std (1 / 2)

theorem power_comp (h : LengthOK Y ℓ) (p q : ℝ) :
    StdOp sharp (p + q - 2)
      ((lengthPower (I := I) ℓ p ∘ₗ lengthPower ℓ q) - lengthPower ℓ (p + q)) := by
  have hp := h.power_sym (I := I) p
  have hq := h.power_sym (I := I) q
  refine (hp.std_weyl2 hq).sub_trans (weyl_sub _
    ((hp.mat_mul hq).add (((hp.pbracket hq).const_smul _).mono_order (by simp)))
    (h.power_sym (p + q)) ?_)
  intro z hz
  filter_upwards [eucl_ge_of_high hz 3, ne_zero_of_high hz] with _ h3 hn
  have h2 : 2 < eucl z.2 := lt_of_lt_of_le (by norm_num) h3
  rw [Pi.add_apply, Pi.smul_apply, h.bracket_power p q h2, smul_zero, add_zero]
  simp only [lengthPowerSym, homCut_eq h2.le, smul_mul_assoc, one_mul, smul_smul,
    Real.rpow_add (h.pos z hn)]

theorem power_zero (h : LengthOK Y ℓ) (r : ℝ) :
    StdOp sharp r (lengthPower (I := I) ℓ 0 - LinearMap.id) := by
  rw [← qt_one (1 / 2)]
  refine weyl_sub _ (h.power_sym 0) .matrix_one ?_
  intro z hz
  exact (eucl_ge_of_high hz 2).mono fun h2 => by simp [lengthPowerSym, homCut_eq h2]

theorem power_cancel (h : LengthOK Y ℓ) {p q : ℝ} (e : p + q = 0) :
    StdOp sharp (-2) (.id - lengthPower (I := I) ℓ p ∘ₗ lengthPower ℓ q) := by
  have hc := h.power_comp (I := I) p q
  rw [e, zero_sub] at hc
  exact (hc.sub_trans (h.power_zero _)).sub_symm

theorem power_leading (h : LengthOK Y ℓ) (p : ℝ) :
    Leading sharp p (lengthPower (I := I) ℓ p) (lengthPowerSym ℓ p) :=
  (h.power_sym p).leading _

theorem adj_power (h : LengthOK Y ℓ) (p : ℝ) {x : FSeq 3 I} {s : ℝ}
    (hx : Fits (vsob s) x) :
    adj (lengthPower ℓ p) x = lengthPower ℓ p x := by
  have e : (fun z => (lengthPowerSym (I := I) ℓ p z)ᴴ) = lengthPowerSym ℓ p := by
    funext z
    simp [lengthPowerSym, homCut_apply]
  obtain ⟨_, h₁⟩ := ((h.power_leading (I := I) p).ord.adj_qt s).exists_point
  rw [e, show 1 - 1 / (2 : ℝ) = 1 / 2 by norm_num] at h₁
  exact h₁ x hx

end LengthOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
