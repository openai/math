module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
public import OAI.NumberTheory.Langlands.GaussianDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameUnits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PureWire.Duration
import OAI.NumberTheory.Langlands.Score2.Gaussian
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.GaussianPair

/-!
# Joint Gaussian laws
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ProbabilityTheory _root_.MeasureTheory

/-- Input from probability. -/
@[expose] def JointCriterion : Prop :=
  ∀ μ : ℕ → Measure (ℝ × ℝ), (∀ n, IsProbabilityMeasure (μ n)) → SquareChain μ →
    ∀ v w, (μ 0).map Prod.fst = gaussianReal 0 v →
      (μ 0).map Prod.snd = gaussianReal 0 w → IsGaussian (μ 0)

namespace Assignment.Gaussian

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K] [Abel K] [Measured K]
  [LengthComplete K] [TensorMeasured K] {F : Frame c K}
  {x y : Assignment F} {v w : ℝ}
  (hx : x.Gaussian v) (hy : y.Gaussian w)

private noncomputable abbrev joint (x y : Assignment F) (X : PureWire c) :=
  (x.flag X).pairLaw (y.flag X)

omit [TensorMeasured K] in
private theorem joint_total (x y : Assignment F) (h : F.Valid) (X : PureWire c) :
    joint x y X Set.univ = ENNReal.ofReal X.mass := by
  rw [← ofReal_measureReal (μ := joint x y X), joint, Score.pairLaw_real_univ, Sb.rk_top, h.len_obj]

include hx hy

private theorem joint_short (h : F.Valid) (X : PureWire c) (d : X.duration = 0) :
    joint x y X = ENNReal.ofReal X.mass • Measure.dirac 0 := by
  rw [joint, hx.regular.short X d, hy.regular.short X d]
  have z := ((x.flag X).pairGrid (y.flag X)).realizes_zero
  rw [Score2.toScore_zero, z.pairLaw z, Score.law_pairGrid, Measure.map_const,
    ← joint_total x y h X]
  rfl

private theorem joint_tensor (X Y : PureWire c) :
    joint x y (X.tensor Y) = joint x y X ∗ joint x y Y := by
  rw [joint, hx.tensor, hy.tensor, Frame.pairLaw_pack]

private theorem joint_root (h : F.Valid) (X : PureWire c) (m : X.mass = 1) :
    ∃ Y, Y.mass = 1 ∧ joint x y X = joint x y Y ∗ joint x y Y := by
  rcases X.duration_nonneg.eq_or_lt with d|d
  · refine ⟨X, m, ?_⟩
    rw [hx.joint_short hy h X d.symm, m, ENNReal.ofReal_one, one_smul,
      Measure.conv_dirac_zero]
  obtain ⟨Y, hy'⟩ := PureWire.exists_same_square d
  obtain ⟨f⟩ := h.exists_iso hy'
  have my := hy'.mass.trans m
  rw [PureWire.mass_tensor] at my
  refine ⟨Y, by nlinarith [Y.mass_nonneg], ?_⟩
  rw [← hx.joint_tensor hy, joint, joint, ← hx.regular.iso f, ← hy.regular.iso f,
    pairLaw_carry]

theorem isGaussian_pairLaw_one (jc : JointCriterion) (h : F.Valid)
    (X : PureWire c) (m : X.mass = 1) :
    IsGaussian ((x.flag X).pairLaw (y.flag X)) := by
  let T := {X : PureWire c // X.mass = 1}
  choose Y hm hy' using fun X : T => hx.joint_root hy h X.val X.property
  let p : ℕ → T := Nat.rec ⟨X, m⟩ (fun _ t => ⟨Y t, hm t⟩)
  have m₁ := ((x.flag X).realizes_fst (y.flag X)).law
  have m₂ := ((x.flag X).realizes_snd (y.flag X)).law
  rw [hx.law, m, ENNReal.ofReal_one, one_smul, Score.law_pairGrid] at m₁
  rw [hy.law, m, ENNReal.ofReal_one, one_smul, Score.law_pairGrid] at m₂
  have hp (n) : IsProbabilityMeasure (joint x y (p n).val) :=
    ⟨by rw [joint_total x y h, (p n).property, ENNReal.ofReal_one]⟩
  exact jc (fun n => joint x y (p n).val) hp
    ((squareChain_iff_of_prob hp).mpr fun n ↦ hy' (p n)) _ _ m₁.symm m₂.symm

theorem joint_one (jc : JointCriterion) (h : F.Valid) (X : PureWire c) (m : X.mass = 1) :
    GaussianPair ((x.flag X).pairLaw (y.flag X)) (X.duration * v)
      (X.duration * w) (X.duration * x.ip y) := by
  have p := Score2.gaussianPair (hx.isGaussian_pairLaw_one hy jc h X m)
    (hx.mean_flag X) (hy.mean_flag X)
  simpa only [← pairing_self, Score2.pairing_eq, hx.pair_diag, hy.pair_diag,
    hx.pair_flag hy h, m, one_mul] using p

theorem joint_map (jc : JointCriterion) (h : F.Valid) (X : PureWire c) (a b : ℝ) :
    ((x.flag X).pairLaw (y.flag X)).map (fun p => a*p.1 + b*p.2) =
      ENNReal.ofReal X.mass • gaussianReal 0
        (X.duration * (a^2 * v + 2*(a*b)*(x.ip y) + b^2 * w)).toNNReal := by
  change (joint x y X).map _ = _
  rcases X.mass_nonneg.eq_or_lt with z|pos
  · have e : joint x y X = 0 := Measure.measure_univ_eq_zero.mp (by
      rw [joint_total x y h, ← z, ENNReal.ofReal_zero])
    rw [e, Measure.map_zero, ← z, ENNReal.ofReal_zero, zero_smul]
  obtain ⟨Y, _, d, m⟩ := PureWire.exists_short c (inv_nonneg_of_nonneg pos.le)
  have j : ENNReal.ofReal X.mass • joint x y (X.tensor Y) = joint x y X := by
    rw [hx.joint_tensor hy, hx.joint_short hy h Y d, m, Measure.conv_smul_right,
      Measure.conv_dirac_zero, smul_smul, ← ENNReal.ofReal_mul pos.le,
      mul_inv_cancel₀ pos.ne', ENNReal.ofReal_one, one_smul]
  have p := hx.joint_one hy jc h (X.tensor Y) (by rw [PureWire.mass_tensor, m, mul_inv_cancel₀ pos.ne'])
  rw [PureWire.duration_tensor, d, add_zero] at p
  rw [← j, Measure.map_smul _ (by fun_prop), joint, p.map_linear]
  ring_nf

end Assignment.Gaussian
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
