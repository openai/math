module

public import OAI.Analysis.Langlands.Age.Tape
public import OAI.Analysis.Langlands.Age.Laws
import OAI.Analysis.Langlands.Age.Note
import OAI.Analysis.Langlands.Age.Convolve
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleConv
import OAI.NumberTheory.Langlands.EnergyLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pairings with convolutions
-/

public section
noncomputable section

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

section
variable {n : Type*} [Fintype n]
  (A B : Matrix n n ℂ)

/-- Real Frobenius product. -/
@[expose] def pair : ℝ := (B * Aᴴ).trace.re

section
open scoped Matrix.Norms.Frobenius

private theorem pair_add_aux :
    pair A B = (‖A+B‖ ^ 2 - ‖A‖ ^ 2 - ‖B‖ ^ 2) / 2 := by
  rw [norm_add_sq (𝕜 := ℂ), pair, Matrix.frobenius_inner_eq_trace]
  simp only [RCLike.re_to_complex]
  ring

private theorem abs_pair_aux :
    |pair A B| ≤ ‖A‖ * ‖B‖ := by
  rw [pair, ← Matrix.frobenius_inner_eq_trace]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)

end

open scoped Frobenius

theorem pair_polar :
    pair A B = (‖A+B‖ ^ 2 - ‖A‖ ^ 2 - ‖B‖ ^ 2) / 2 := pair_add_aux ..

theorem abs_pair_le : |pair A B| ≤ ‖A‖ * ‖B‖ := abs_pair_aux ..

private theorem pair_mul_adj (C) : pair (A * Cᴴ) B = pair A (B * C) := by
  simp [pair, Matrix.mul_assoc]

private def pairRight : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => pair A B
      map_add' := by intros; simp [pair, mul_add]
      map_smul' := by intros; simp [pair] }

end


theorem series_int {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ι → X → ℝ} {G : X → ℝ} (hint : ∀ i, Integrable (F i) μ)
    (hs : ∀ x, HasSum (fun i => F i x) (G x))
    {B : ι → ℝ} (hB : Summable B) {g : X → ℝ} (hg : Integrable g μ)
    (hb : ∀ i x, ‖F i x‖ ≤ B i * g x) :
    HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, G x ∂μ) := by
  let S := Function.support B
  have : Countable S := hB.countable_support.to_subtype
  have hz i (hi : i ∉ S) (x) : F i x = 0 := by
    have h := hb i x
    have : B i = 0 := not_not.mp hi
    simpa [this] using h
  have ht : HasSum (fun i : S => ∫ x, F i x ∂μ) (∫ x, ∑' i : S, F i x ∂μ) := by
    refine hasSum_integral_of_summable_integral_norm (fun i : S => hint i)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun i => ?_) ((hB.subtype _).mul_right (∫ x, g x ∂μ)))
    simpa [integral_const_mul] using integral_mono (hint i).norm (hg.const_mul _) (hb i)
  have e x : (∑' i : S, F i x) = G x :=
    ((hasSum_subtype_iff_of_support_subset (s := S)
      (fun i hi => by_contra fun hn => hi (hz i hn x))).mpr (hs x)).tsum_eq
  simp_rw [e] at ht
  refine (hasSum_subtype_iff_of_support_subset (s := S) ?_).mp ht
  intro i hi
  by_contra hn
  exact hi (by simp [hz i hn])

open scoped Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Score G} {Z : UDual G → Measure ℝ}

theorem sample_right_check (f : Age G) (ρ : UDual G) (t) (z) :
    (f.check.right z).sample ρ t = TimeMode.ρ (ρ,t) z⁻¹ * (f.sample ρ t)ᴴ := by
  have e := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_mul_right f.check.int_song z⁻¹ ρ t
  have l := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_conj_inv f.int_song ρ t
  unfold song at e l
  simp only [sig_check, Complex.conj_ofReal] at e l
  simpa only [sample, sig_right, sig_check, l] using e

theorem sample_convolve {f g : Age G} (hf : f.Compact) (hg : g.Compact)
    (ρ : UDual G) (t) :
    (f.convolve g).sample ρ t = g.sample ρ t * f.sample ρ t := by
  have e : (f.convolve g).song = mulConv (kappa G) f.song g.song := by
    ext z
    simp [song, sig_convolve hf hg, conv, mulConv, ← integral_complex_ofReal]
  change _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample (f.convolve g).song _ _ = _
  rw [e, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_mulConv f.int_song g.int_song]; rfl


@[expose] def harmony (Z : UDual G → Measure ℝ) (f g : Age G) (i : UDual G × ℝ) : ℝ :=
  (Z i.1).real {i.2} * pair (f.sample i.1 i.2) (g.sample i.1 i.2)

theorem Score.Atoms.harmony (h : M.Atoms Z) (f g : Age G) :
    HasSum (Age.harmony Z f g) ⟪M.vec f, M.vec g⟫ := by
  convert! (((h (f+g)).sub (h f)).sub (h g)).div_const 2 using 1
  · ext i
    rcases i with ⟨ρ,t⟩
    simp only [Age.harmony, pair_polar, Function.uncurry_apply_pair, atom, sample_add]
    ring
  · rw [map_add, norm_add_sq_real]; ring

private theorem harmony_play {f g : Age G} (hf : f.Compact) (hg : g.Compact)
    (a : Age G) (i : UDual G × ℝ) :
    Integrable (fun z => a.sig z * harmony Z (f.check.right z) g i) (kappa G) ∧
    (∫ z, a.sig z * harmony Z (f.check.right z) g i ∂kappa G) =
      harmony Z a (f.convolve g) i := by
  rcases i with ⟨ρ,t⟩
  let L := (Z ρ).real {t} • pairRight (g.sample ρ t * f.sample ρ t)
  have e z : a.sig z * harmony Z (f.check.right z) g (ρ,t) =
      L (a.song z • TimeMode.ρ (ρ,t) z⁻¹) := by
    simp only [harmony, sample_right_check, pair_mul_adj, song, Complex.coe_smul, map_smul]
    rfl
  have hi : Integrable (fun z => a.song z • TimeMode.ρ (ρ,t) z⁻¹) (kappa G) :=
    URep.integrable_fourier (TimeMode.urep _) a.int_song
  simp_rw [e]
  refine ⟨L.integrable_comp hi, ?_⟩
  refine (L.integral_comp_comm hi).trans ((congrArg L (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_eq_integral a.int_song ρ t).symm).trans ?_)
  rw [harmony, sample_convolve hf hg]
  rfl

theorem harmony_le (f g : Age G) (i : UDual G × ℝ) :
    |harmony Z f g i| ≤ atom Z f i.1 i.2 + atom Z g i.1 i.2 := by
  rw [harmony, abs_mul, abs_of_nonneg measureReal_nonneg, atom, atom, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_pair_le ..).trans
    (by nlinarith [sq_nonneg (‖f.sample i.1 i.2‖ - ‖g.sample i.1 i.2‖)])) measureReal_nonneg

theorem atom_right (f : Age G) (ρ : UDual G) (t) (z) :
    atom Z (f.right z) ρ t = atom Z f ρ t := by
  have e := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.norm_sample_mul_right f.int_song z⁻¹ ρ t
  unfold song at e
  simp [atom, sample, e]

theorem playback {f g : Age G} (h : M.Atoms Z) (hf : f.Compact) (hg : g.Compact) (a) :
    ⟪M.vec a, M.vec (f.convolve g)⟫ =
      ∫ z, a.sig z * ⟪M.vec (f.check.right z), M.vec g⟫ ∂kappa G := by
  apply (h.harmony a (f.convolve g)).unique
  have e i := harmony_play (Z := Z) hf hg a i
  rw [show harmony Z a (f.convolve g) = _ from funext fun i => (e i).2.symm]
  refine series_int (fun i => (e i).1)
    (fun z => (h.harmony _ _).mul_left _)
    ((h f.check).summable.add (h g).summable)
    a.regular.integrable.abs ?_
  intro i z
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (harmony_le ..).trans (by rw [atom_right]; exact le_refl _)

theorem Score.convolution {μ} (hm : Mild μ) (he : M.Hears μ)
    (h : M.Atoms Z) {f g} (hf : Compact f) (hg : Compact g) :
    M.Kernel (f.convolve g) (fun z => ⟪M.vec (f.check.right z), M.vec g⟫) where
  continuous := (he.continuous_right hm _).inner continuous_const
  inner := playback h hf hg
  bounded := by
    refine ⟨‖M.vec f.check‖ * ‖M.vec g‖, fun z => ?_⟩
    apply (abs_real_inner_le_norm ..).trans
    have n := he.Q_right f.check z
    rw [Q, Q] at n
    gcongr
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

end OAI.Analysis.Langlands.Age
