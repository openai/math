module

public import OAI.NumberTheory.Langlands.Schatten.Basic
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
public import OAI.NumberTheory.Langlands.Profile.Mean
public import OAI.NumberTheory.Langlands.WaveSpectrum
import OAI.NumberTheory.Langlands.Schatten.HSBasis
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.HilbRep.Unitary.AverageMode
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof

/-!
# Exact energy

After determining the complex spectrum we deduce the Hilbert–Schmidt
identity, in extended nonnegative reals.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal

attribute [local instance] InnerProductSpace.complexToReal

namespace Schatten

/-- Basis formula in a Parseval frame. -/
theorem eHsNorm_sq_of_parseval {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (e : ι → E)
    (he : ∀ x, ∑' i, ‖inner 𝕜 (e i) x‖ₑ ^ 2 = ‖x‖ₑ ^ 2) :
    eHsNorm T ^ 2 = ∑' i, ‖T (e i)‖ₑ ^ 2 := by
  rw [← eHsNorm_adjoint, eHsNorm_sq _ (basis 𝕜 F)]
  simp_rw [← he, T.adjoint_inner_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [← parseval (basis 𝕜 F)]
  exact tsum_congr fun _ => by rw [enorm_inner_symm]

theorem eHsNorm_sq_real {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) :
    eHsNorm (T.restrictScalars ℝ) ^ 2 = 2 * eHsNorm T ^ 2 := by
  let b := basis ℂ E
  let e : _ × Bool → E := fun (i,t) => if t then Complex.I • b i else b i
  rw [eHsNorm_sq T b, ← ENNReal.tsum_mul_left, eHsNorm_sq_of_parseval _ e, ENNReal.tsum_prod']
  · apply tsum_congr
    intro i
    simp [tsum_fintype, e, two_mul, enorm_smul,
      show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm]; simp]
  intro x
  rw [← parseval b x, ENNReal.tsum_prod']
  apply tsum_congr
  intro i
  simp only [tsum_fintype, Fintype.sum_bool, e, ↓reduceIte, Bool.false_eq_true,
    real_inner_eq_re_inner, inner_smul_left, Complex.conj_I]
  rw [enorm_sq, enorm_sq, enorm_sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, add_comm]

end Schatten

namespace HilbRep.TimeDecomp

open Schatten

variable {G : Type*} [Group G] [TopologicalSpace G] {H : HilbRep (TimeGroup G)}
  (d : H.TimeDecomp)

theorem eHsNorm_sq (T : H →L[ℂ] H) :
    eHsNorm T ^ 2 =
    ∑' i : d.Index, ∑ j, ‖T (d.emb i (EuclideanSpace.single j 1))‖ₑ ^ 2 := by
  let e : ((i : d.Index) × Fin i.1.dim) → H := fun ⟨i, j⟩ =>
    d.emb i (EuclideanSpace.single j 1)
  rw [eHsNorm_sq_of_parseval T e, ENNReal.tsum_sigma']
  · simp [e, tsum_fintype]
  intro x
  rw [ENNReal.tsum_sigma', ← d.sum.linearIsometryEquiv.enorm_map x, lp_enorm_sq]
  apply tsum_congr
  intro i
  rw [tsum_fintype, enorm_sq_pi]
  simp [e, d.inner_emb, EuclideanSpace.inner_single_left]

open ArithmeticIntersections _root_.MeasureTheory TimeGroup
open scoped Analysis.Langlands.Frobenius

private lemma ehs_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (∑ j, ‖Matrix.toEuclideanLin A (EuclideanSpace.single j 1)‖ₑ ^ 2) =
      ENNReal.ofReal (hsSq A) := by
  rw [hsSq, Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply Finset.sum_congr rfl
  intro j _
  change ‖WithLp.toLp 2 (A.mulVec (Pi.single j 1))‖ₑ ^ 2 = _
  rw [enorm_sq_pi,
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, enorm_sq]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem timeAverage_emb (hu : H.Unitary)
    {F : TimeGroup G → ℂ} (hF : Integrable F (kappa G)) (i : d.Index) (x) :
    H.timeAverage F (d.emb i x) =
    d.emb i (Matrix.toEuclideanLin (sample F i.1.1 i.1.2) x) := by
  rw [sample_eq_fourier hF]
  exact hu.timeAverage_from hF
    (X := i.1.urep) (From.mk (d.emb i).toLinearMap (d.emb_act i)) x

theorem eHsNorm_sq_timeAverage (hu : H.Unitary)
    {F : TimeGroup G → ℂ} (hF : Integrable F (kappa G)) :
    eHsNorm (H.timeAverage F) ^ 2 =
    ∑' p : TimeMode G, (d.mult p : ℝ≥0∞) * ENNReal.ofReal (hsSq (sample F p.1 p.2)) := by
  simp_rw [d.eHsNorm_sq, d.timeAverage_emb hu hF, LinearIsometry.enorm_map, ehs_matrix]
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro p
  change ∑' _ : Fin (d.mult p), ENNReal.ofReal (hsSq (sample F p.1 p.2)) = _
  simp [tsum_fintype]

theorem eHsNorm_sq_exact (hu : H.Unitary)
    {M : UDual G → Measure ℝ} (h : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.WaveSpectrum M)
    (hm : ∀ p : TimeMode G, p.predicted M = d.mult p)
    {F : TimeGroup G → ℂ} (hF : Integrable F (kappa G)) :
    eHsNorm (H.timeAverage F) ^ 2 = 2 * spectralEnergy M F := by
  rw [d.eHsNorm_sq_timeAverage hu hF, h.energy, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.hsSq_eq_sq_norm, hm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold _root_.OAI.NumberTheory.Langlands.FundamentalCurve.atMode
  ring

theorem exactEnergy (hu : H.Unitary)
    {M : UDual G → Measure ℝ} (h : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.WaveSpectrum M)
    (hm : ∀ p : TimeMode G, p.predicted M = d.mult p)
    (P : Profile G) :
    eHsNorm ((P.mean H).restrictScalars ℝ) ^ 2 =
      4 * spectralEnergy M (fun z => P.signal z) := by
  have hi : Integrable (fun z => (P.signal z : ℂ)) (kappa G) := P.signal.integrable.ofReal
  have eq : P.mean H = H.timeAverage (fun z => P.signal z) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [P.mean_apply, hu.timeAverage_apply hi]
    simp only [Complex.coe_smul]
  rw [eq, eHsNorm_sq_real, d.eHsNorm_sq_exact hu h hm hi, ← mul_assoc]
  norm_num

end HilbRep.TimeDecomp
end OAI.NumberTheory.Langlands
