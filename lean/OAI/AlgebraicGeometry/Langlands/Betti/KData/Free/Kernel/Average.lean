module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Free
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
noncomputable section

/-!
Smoothing on the flat Hilbert space via translation averages.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData.Free

open Form _root_.MeasureTheory Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {a : Form (V n)}

structure Kernel (n : ℕ) where
  f : V n → ℝ
  cd : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

namespace Kernel
variable (k : Kernel n) (ε : ℝ)

def Good := (∫ x, k.f x) = 1

lemma exists_good (n) : ∃ k : Kernel n, k.Good := by
  obtain ⟨f,hf,hc,-,h,h0⟩ := compact_cut (K := {(0 : V n)}) isCompact_singleton
    isOpen_univ (subset_univ _)
  have cd : ContDiff ℝ ∞ f :=
    contDiff_iff_contDiffAt.mpr fun x => hf.plot (plot_id x)
  let c := ∫ x, f x
  have hc' : 0 < c := integral_pos_of_integrable_nonneg_nonzero cd.continuous
    (cd.continuous.integrable_of_hasCompactSupport hc) (fun x => (h x).1)
    (by rw [h0 0 rfl]; exact one_ne_zero)
  refine ⟨⟨fun x => c⁻¹ * f x,contDiff_const.mul cd,hc.mul_left⟩,?_⟩
  exact (integral_const_mul c⁻¹ f).trans (inv_mul_cancel₀ hc'.ne')

lemma weighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V n → E} (hg : Continuous g) : Integrable (fun x => k.f x • g x) :=
  (k.cd.continuous.smul hg).integrable_of_hasCompactSupport k.compact.smul_right

lemma integrable : Integrable k.f :=
  k.cd.continuous.integrable_of_hasCompactSupport k.compact

lemma continuous_orbit (u : Space n) : Continuous (fun x => T (ε • x) u) :=
  (T_cont u).comp (by fun_prop : Continuous (fun x : V n => ε • x))

lemma orbit (u : Space n) : Integrable (fun x => k.f x • T (ε • x) u) :=
  k.weighted (continuous_orbit ε u)

def bound := ∫ x, ‖k.f x‖

def avg₀ : Module.End ℂ (Space n) where
  toFun u := ∫ x, k.f x • T (ε • x) u
  map_add' u v := by
    simp only [map_add, smul_add]
    exact integral_add (k.orbit ε u) (k.orbit ε v)
  map_smul' r u := by simp only [map_smul, smul_comm _ r, integral_smul, RingHom.id_apply]

lemma avg_le (u) : ‖k.avg₀ ε u‖ ≤ k.bound * ‖u‖ := by
  rw [bound, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (k.integrable.norm.mul_const _)
    (Eventually.of_forall fun x => by rw [norm_smul, T_norm])

/-- Smoothing operator. -/
def avg : Space n →L[ℂ] Space n :=
  (k.avg₀ ε).mkContinuous _ (k.avg_le ε)

lemma avg_apply (u) : k.avg ε u = ∫ x, k.f x • T (ε • x) u := rfl

lemma avg_bound (u) : ‖k.avg ε u‖ ≤ k.bound * ‖u‖ := k.avg_le ε u

lemma Good.tendsto {k : Kernel n} (h : k.Good) (u : Space n) :
    Tendsto (fun ε : ℝ => k.avg ε u) (𝓝[>] 0) (𝓝 u) := by
  simp only [avg_apply]
  have he : (∫ x, k.f x • T ((0:ℝ) • x) u) = u := by
    unfold Good at h
    simp_rw [zero_smul, T_zero, integral_smul_const, h, one_smul]
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun ε => (k.orbit ε u).aestronglyMeasurable) ?_
    (k.integrable.norm.mul_const ‖u‖) (Eventually.of_forall fun x => ?_)
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by rw [norm_smul, T_norm]
  exact (continuous_const.smul ((T_cont u).comp
    (continuous_id.smul continuous_const))).continuousWithinAt

lemma average_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {S : Submodule ℂ E} (hc : IsClosed (S : Set E))
    {g : V n → E} (hg : Continuous g) (hs : ∀ x, g x ∈ S) :
    ∃ z ∈ S, ∀ (L : E →L[ℂ] Space n) u, (∀ x, L (g x) = T (ε • x) u) → L z = k.avg ε u := by
  have : CompleteSpace S := hc.completeSpace_coe
  let g' : V n → S := fun x => ⟨g x, hs x⟩
  let z := ∫ x, k.f x • g' x
  refine ⟨z, z.property, fun L u hu => ?_⟩
  let L' := (L.comp S.subtypeL).restrictScalars ℝ
  change L' (∫ x, k.f x • g' x) = _
  rw [← L'.integral_comp_comm (k.weighted (g := g') (hg.subtype_mk hs)), avg_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change L' (k.f x • g' x) = k.f x • T (ε • x) u
  rw [map_smul, ← hu]; rfl

lemma weak {u v : Space n} (h : std.Weak u v) :
    std.Weak (k.avg ε u) (k.avg ε v) := by
  obtain ⟨z,hz,h⟩ := k.average_mem ε (S := std.weak) std.weak_closed
    ((continuous_orbit ε u).prodMk (continuous_orbit ε v)) (fun x => T_weak h _)
  rw [← h (ContinuousLinearMap.fst ℂ _ _) u (fun _ => rfl),
    ← h (ContinuousLinearMap.snd ℂ _ _) v (fun _ => rfl)]
  exact hz

def partialKernel (v : V n) : Kernel n where
  f := pd v k.f
  cd := contDiff_iff_contDiffAt.mpr fun _ => pd_cd _ k.cd.contDiffAt
  compact := k.compact.fderiv_apply ℝ v

/-- Derived smoothing. -/
def D (v : V n) : Space n →L[ℂ] Space n :=
  (-ε⁻¹ : ℝ) • (k.partialKernel v).avg ε

lemma D_apply (v : V n) (u) : k.D ε v u = (-ε⁻¹ : ℝ) • (k.partialKernel v).avg ε u := rfl

lemma D_test (hε : ε ≠ 0) (v) (ha : a.Compactly) :
    k.D ε v (std.inc a) = k.avg ε (std.inc (deriv v a)) := by
  let g x := T (ε • x) (std.inc a)
  let A := std.inc (deriv v a)
  have ht x := ((T_diff ha (ε • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul ε))
  have he x : k.f x • fderiv ℝ g x v = ε • (k.f x • T (ε • x) A) := by
    rw [smul_comm ε]
    refine congrArg _ ?_
    rw [show fderiv ℝ g x = _ from (ht x).fderiv]
    change fderiv ℝ (fun y => T y (std.inc a)) (ε • x) (ε • v) = _
    rw [map_smul, T_fderiv ha]
  have h : (∫ x, k.f x • fderiv ℝ g x v) = -(k.partialKernel v).avg ε (std.inc a) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      ((k.partialKernel v).orbit ε _) (by simp_rw [he]; exact (k.orbit ε A).smul ε)
      (k.orbit ε _) (fun _ _ => k.cd.differentiable (by simp) _) (fun _ _ => (ht _).differentiableAt)
  rw [D_apply, neg_smul, ← smul_neg, ← h]
  simp_rw [he, integral_smul]
  exact inv_smul_smul₀ hε _

def moment := ∫ x, ‖k.f x‖ * ‖x‖

lemma moment_nonneg : 0 ≤ k.moment := integral_nonneg fun _ => by positivity

lemma avg_comm (F : Space n →L[ℂ] Space n) (B : ℝ)
    (h : ∀ t u, ‖F (T t u) - T t (F u)‖ ≤ B * ‖t‖ * ‖u‖) (u) :
    ‖F (k.avg ε u) - k.avg ε (F u)‖ ≤ ‖ε‖ * (k.moment * B * ‖u‖) := by
  let L := F.restrictScalars ℝ
  change ‖L (k.avg ε u) - _‖ ≤ _
  rw [avg_apply, avg_apply, ← L.integral_comp_comm (k.orbit _ _),
    ← integral_sub (L.integrable_comp (k.orbit _ _)) (k.orbit _ _),
    show ‖ε‖ * (k.moment * B * ‖u‖) = k.moment * (B * ‖ε‖ * ‖u‖) by ring,
    moment, ← integral_mul_const]
  have hi : Integrable (fun x => ‖k.f x‖ * ‖x‖) :=
    (k.cd.continuous.norm.mul continuous_norm).integrable_of_hasCompactSupport
      k.compact.norm.mul_right
  refine norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [map_smul, ← smul_sub, norm_smul]
  apply (mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)).trans
  rw [norm_smul]
  exact le_of_eq (by ring)

lemma D_comm (v : V n) (F : Space n →L[ℂ] Space n) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ t u, ‖F (T t u) - T t (F u)‖ ≤ B * ‖t‖ * ‖u‖) (u) :
    ‖F (k.D ε v u) - k.D ε v (F u)‖ ≤ (k.partialKernel v).moment * B * ‖u‖ := by
  have hF y : F (-ε⁻¹ • y) = -ε⁻¹ • F y := map_smul (F.restrictScalars ℝ) _ _
  rw [D_apply, D_apply, hF, ← smul_sub, norm_smul, norm_neg, norm_inv]
  rcases eq_or_ne ε 0 with hε|hε
  · rw [hε, norm_zero, inv_zero, zero_mul]
    have := (k.partialKernel v).moment_nonneg
    positivity
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hε)]
  exact (k.partialKernel v).avg_comm ε F B h u

end Kernel
end KData.Free
end OAI.AlgebraicGeometry.Langlands.Betti
