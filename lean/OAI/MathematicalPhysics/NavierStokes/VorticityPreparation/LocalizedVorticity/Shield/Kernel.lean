module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.Fourier.RectangularTorus.Definition
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.PotentialTheory.BiotSavart.Riesz
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# The far part of torus Biot-Savart

Subtract the local operator `biotSavart r` from `biotSavart L`. This leaves a smooth kernel,
yet we recover the original velocity exactly wherever the input vorticity
vanishes on a ball of radius `r`.

We give convolution formulae on Euclidean space and after passage to the period
box. We treat operators (`kernel_exists`) as well as individual rows
(`row`). This is used here for testing against weak vorticity; cf. also Paper
IV (proxy field and storage/warehousing).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Set Metric
open scoped FastVector Analysis.NormEstimates.FastNormed

namespace VorticityPreparation.LocalizedVorticity.Shield

/-- Periodic operator kernel for the far Biot–Savart field. -/
structure Kernel (𝕜 : Type) [RCLike 𝕜] (C L r : ℝ)
    (g : R3 → V 3 𝕜 →L[ℝ] V 3 𝕜) : Prop where
  periodic : IsPer L g
  jets (k : ℕ) : JetBoundOn k 2 (r / C) g univ ((C / r) ^ 2)
  integral {f : R3 → V 3 𝕜} (hf : Continuous f) (hp : IsPer L f) (x : R3) :
    biotSavart L f x - biotSavart r f x = ∫ y in perBox L, g (x - y) (f y)

def KernelLaw (C : ℝ) : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] ⦃L r : ℝ⦄, 0 < r → r ≤ L → ∃ g, Kernel 𝕜 C L r g

variable {L r : ℝ}

/-- A convolution entry and its periodized counterpart (write sensors with
argument `-x+y`). We read the difference through a linear map P, encoding
the corresponding kernel data in E via Q. Thus identity maps give the full
operator kernel, while coordinate projection and matrix transposition handle
rows. -/
private theorem sensor [RieszTheory] {X E Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {K : ℝ → R3 → X →L[ℝ] X} {C} (h : RieszBound 1 C K)
    (hr : 0 < r) (hle : r ≤ L) (P : X →L[ℝ] Y)
    (Q : (X →L[ℝ] X) →L[ℝ] E) (hQ : ‖Q‖ ≤ 1)
    (B : E → X → Y) (eq : ∀ T v, B (Q T) v = P (T v)) :
    ∃ φ : R3 → E, Function.support φ ⊆ closedBall 0 (3 * L / 8) ∧
      (∀ k, JetBoundOn k 2 (r / (8 * C)) φ univ ((8 * C / r) ^ 2)) ∧
      ∀ {f}, Continuous f → ∀ x,
        P (kconv (K L) f x - kconv (K r) f x) = (∫ y, B (φ (-x + y)) (f y)) ∧
        (IsPer L f → P (kconv (K L) f x - kconv (K r) f x) =
          ∫ y in perBox L, B (periodize L φ (-x + y)) (f y)) := by
  have hL := hr.trans_le hle
  let φ z := Q (kernelTail K L r (-z))
  have hs : Function.support φ ⊆ closedBall 0 (3 * L / 8) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    refine le_of_not_gt fun h' => hx ?_
    dsimp only [φ]
    rw [h.tail_far hr hle (by simpa), map_zero]
  refine ⟨φ, hs, fun k x _ => ?_, fun {f} hf x => ?_⟩
  · have j := h.tail_jetNorm (.inr hle) (-x) k
    have hn := h.one_le
    exact (((j.map_of_le_one Q hQ).precomp (-ContinuousLinearMap.id ℝ R3)
      (by simp; pay [hr, hn])).weaken (by pay [hr, hn]))

  -- Transfer the representation along P.
  let I y := kernelTail K L r (x - y) (f y)
  have iL := h.conv_int zero_lt_one hf (.inl hL) x
  have ir := h.conv_int zero_lt_one hf (.inl hr) x
  have hi : Integrable I := iL.sub ir
  have e y : P (I y) = B (φ (-x + y)) (f y) := by
    dsimp only [φ]
    rw [eq, neg_add, neg_neg, ← sub_eq_add_neg]
  have conv : kconv (K L) f x - kconv (K r) f x = ∫ y, I y :=
    (integral_sub iL ir).symm

  -- Under periodicity the integrand periodizes; B need only respect zero as
  -- the sensor is supported in a ball that fits strictly inside the period box.
  rw [conv, ← P.integral_comp_comm hi]
  refine ⟨by simp_rw [e], fun hp => ?_⟩
  rw [← integral_perBox_periodize hL (P.integrable_comp hi)]
  refine setIntegral_congr_fun (measurableSet_perBox L) fun y _ => ?_
  have m := map_periodize hL (by linarith) hs (B · (f y)) (by simpa using eq 0 (f y))
  refine Eq.trans ?_ (congrFun m (-x + y)).symm
  refine tsum_congr fun k => ?_
  simp only [Function.comp_apply, e, hp.perShift, ← add_assoc]

variable [KernelTheory]

theorem kernel_exists : ∃ C : ℝ, 1 ≤ C ∧ KernelLaw C := by
  refine ⟨8 * newtonC, by linarith [newtonKernel_bound.one_le], ?_⟩
  intro 𝕜 _ L r hr hle
  have hL := hr.trans_le hle
  obtain ⟨φ, hs, hj, read⟩ := sensor (bsKernel_bound (𝕜 := 𝕜)) hr hle (ContinuousLinearMap.id ℝ _)
    (ContinuousLinearMap.id ℝ _) (by simp) (fun op v => op v) (fun _ _ => rfl)
  refine ⟨_, (isPer_periodize L φ).comp_neg, fun k x _ => ?_, fun hf hp x => ?_⟩
  · have j := JetBoundOn.periodize (hj := (hj k)) hL (by linarith) hs
    exact (j (-x) trivial).precomp (-ContinuousLinearMap.id ℝ R3) (by simp)
  · have m y : -(x - y) = -x + y := by abel
    simp_rw [m]
    exact (read hf x).2 hp

/-- Kernel test sensor for a single row, both Euclidean and periodic. -/
theorem row (hr : 0 < r) (hle : r ≤ L) (j : Fin 3) :
    ∃ φ : R3 → R3, Function.support φ ⊆ closedBall 0 (3 * L / 8) ∧
      (∀ k, JetBoundOn k 2 (r / (8 * newtonC)) φ univ ((8 * newtonC / r) ^ 2)) ∧
      ∀ {f : R3 → R3}, Continuous f → ∀ x,
        (biotSavart L f x - biotSavart r f x) j = (∫ y, dot (f y) (φ (-x + y))) ∧
        (IsPer L f → (biotSavart L f x - biotSavart r f x) j =
          ∫ y in perBox L, dot (f y) (periodize L φ (-x + y))) := by
  let Q := (ContinuousLinearMap.apply ℝ R3 (unitVec j)).comp (transpCLM ℝ (n := 3))
  have hQ : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun A => ?_
    change ‖transp A (unitVec j)‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm ..).trans (by simp)
  refine sensor bsKernel_bound hr hle (EuclideanSpace.proj j) Q hQ (fun u v => dot v u) ?_
  intro T v
  rw [dot_comm]
  exact (dot_transp T _ _).trans (dot_unitVec_left _ _)

end VorticityPreparation.LocalizedVorticity.Shield

end

end OAI.MathematicalPhysics.NavierStokes
