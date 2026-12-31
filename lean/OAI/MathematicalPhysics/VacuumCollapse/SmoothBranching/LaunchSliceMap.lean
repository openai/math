module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Naturality under changes of coordinates mapping a horizontal slice to another

Main results `Coord.sliceData_pullback'` and `Coord.sliceData_pullback_neg`.
These allow the marking on the slice to change by a local diffeomorphism, and
reversal of time orientation in the second lemma.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

open SmoothBranching.Extensions

open _root_.Filter Topology
open scoped _root_.Matrix _root_.ContDiff

variable {m : ℕ}

/-- Linear algebra: a block triangular Jacobian matrix. -/
def SliceJac (A : Mat (m+1) (m+1)) (B : Mat m m) : Prop :=
  A * sliceIncl m = sliceIncl m * B

namespace SliceJac

variable {A : Mat (m+1) (m+1)} {B : Mat m m} (h : SliceJac A B)
include h

lemma zero_succ (j : Fin m) : A 0 j.succ = 0 := by
  rw [← mul_sliceIncl_apply A, h, Matrix.mul_apply]
  simp [sliceIncl_apply_zero]

lemma succ_succ (i j : Fin m) : A i.succ j.succ = B i j := by
  rw [← mul_sliceIncl_apply A, h, Matrix.mul_apply]
  simp [sliceIncl_apply_succ, Matrix.one_apply]

lemma submatrix : A.submatrix Fin.succ Fin.succ = B :=
  Matrix.ext h.succ_succ

lemma det : A.det = A 0 0 * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h.zero_succ, h.submatrix]

lemma mulVec_zero (v : V (m+1)) : (A *ᵥ v) 0 = A 0 0 * v 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [h.zero_succ]

lemma sliceMetric_pull (g : Mat (m+1) (m+1)) :
    sliceMetric (pull g A) = pull (sliceMetric g) B := by
  rw [← pull_sliceIncl, ← pull_mul, h, pull_mul, pull_sliceIncl]

variable {g : Mat (m+1) (m+1)}

lemma sliced (hg : Sliced g) (hd : A.det ≠ 0) : Sliced (pull g A) :=
  hg.pull_of_zero hd (fun v hv => by rw [h.mulVec_zero, hv, mul_zero])

lemma sliceNormal_pull (hg : Sliced g) (hd : A.det ≠ 0) (ht : 0 < A 0 0) :
    A *ᵥ sliceNormal (pull g A) = sliceNormal g := by
  have hs := h.sliced hg hd
  have hu := hs.sliceNormal_unit
  rw [bil_pull] at hu
  refine hg.sliceNormal_unique ⟨hu.trans_lt (neg_lt_zero.mpr one_pos), ?_⟩ hu (fun w hw => ?_)
  · rw [h.mulVec_zero]
    exact mul_pos ht hs.sliceNormal_time.2
  · obtain ⟨v, rfl⟩ := mulVec_surjective_iff_det_ne.mpr hd w
    rw [h.mulVec_zero] at hw
    rw [← bil_pull, hs.bil_sliceNormal, (mul_eq_zero.mp hw).resolve_left ht.ne', mul_zero]

lemma neg : SliceJac (-A) (-B) := by
  rw [SliceJac, Matrix.neg_mul, h, Matrix.mul_neg]

lemma sliceNormal_pull_neg (hg : Sliced g) (hd : A.det ≠ 0) (ht : A 0 0 < 0) :
    A *ᵥ sliceNormal (pull g A) = -sliceNormal g := by
  have he : pull g (-A) = pull g A := by simp [pull]
  rw [← h.neg.sliceNormal_pull hg _ (neg_pos.mpr ht), he, Matrix.neg_mulVec, neg_neg]
  rw [Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd

end SliceJac

section Jacobian

variable {t t' : ℝ} {f : V (m+1) → V (m+1)} {ψ : V m → V m} {x : V m}

private lemma slice_germ (he : f ∘ tx t =ᶠ[𝓝 x] tx t' ∘ ψ) :
    ψ =ᶠ[𝓝 x] sp ∘ (f ∘ tx t) := he.mono fun _ hy => by
  rw [Function.comp_apply, hy, Function.comp_apply, sp_tx]

lemma contDiffAt_of_slice {k : ℕ∞ω} (hf : ContDiffAt ℝ k f (tx t x))
    (he : f ∘ tx t =ᶠ[𝓝 x] tx t' ∘ ψ) : ContDiffAt ℝ k ψ x :=
  (hf.comp x (contDiffAt_const.tx contDiffAt_id)).sp.congr_of_eventuallyEq (slice_germ he)

lemma differentiableAt_of_slice (hf : DifferentiableAt ℝ f (tx t x))
    (he : f ∘ tx t =ᶠ[𝓝 x] tx t' ∘ ψ) : DifferentiableAt ℝ ψ x :=
  (hf.comp x ((differentiableAt_const t).tx differentiableAt_id)).sp.congr_of_eventuallyEq
    (slice_germ he)

lemma sliceJac (hf : DifferentiableAt ℝ f (tx t x))
    (he : f ∘ tx t =ᶠ[𝓝 x] tx t' ∘ ψ) :
    SliceJac (jacmat f (tx t x)) (jacmat ψ x) := by
  have d (s : ℝ) (y : V m) : DifferentiableAt ℝ (tx s) y :=
    (differentiableAt_const s).tx differentiableAt_id
  have h := he.jacmat_eq
  rw [jacmat_comp hf (d _ _), jacmat_comp (d _ _) (differentiableAt_of_slice hf he),
    jacmat_tx_eq_sliceIncl, jacmat_tx_eq_sliceIncl] at h
  exact h

lemma Sliced.pullback_of_slice {g : V (m+1) → Mat (m+1) (m+1)}
    (hs : Sliced (g (tx t' (ψ x)))) (hf : DifferentiableAt ℝ f (tx t x))
    (he : f ∘ tx t =ᶠ[𝓝 x] tx t' ∘ ψ) (hd : (jacmat f (tx t x)).det ≠ 0) :
    Sliced (Coord.pullback f g (tx t x)) := by
  rw [Coord.pullback, show f (tx t x) = tx t' (ψ x) from he.eq_of_nhds]
  exact (sliceJac hf he).sliced hs hd

end Jacobian

namespace Coord

private lemma second_neg_vec {n : ℕ} (g : V n → Mat n n) (f : V m → V n)
    (x : V m) (ν : V n) : second g f x (-ν) = -second g f x ν := by
  ext i j
  rw [second, Matrix.of_apply, bil_neg_left]
  rfl

variable {t t' : ℝ} {f : V 4 → V 4} {ψ : V 3 → V 3} {x : V 3} {g : V 4 → Mat 4 4}

variable [SecondAPI]
    (hg : IsMetricAt 1 g (tx t' (ψ x)))
    (hs : Sliced (g (tx t' (ψ x))))
    (hf : ContDiffAt ℝ 2 f (tx t x)) (he : f ∘ tx t =ᶠ[𝓝 x] tx t' ∘ ψ)
    (hd : (jacmat f (tx t x)).det ≠ 0)

include hg hf he hd in
private lemma sliceData_aux :
    sliceData (pullback f g) t x =
      (pull (sliceMetric (g (tx t' (ψ x)))) (jacmat ψ x),
       second g (tx t' ∘ ψ) x
        (jacmat f (tx t x) *ᵥ sliceNormal (pull (g (tx t' (ψ x))) (jacmat f (tx t x))))) := by
  have heq : f (tx t x) = tx t' (ψ x) := he.eq_of_nhds
  have hfg : IsMetricAt 1 g (f (tx t x)) := heq.symm ▸ hg
  have htx : ContDiffAt ℝ 2 (tx t) x := contDiffAt_const.tx contDiffAt_id
  rw [sliceData, ← second_postcomp hfg htx hf hd .rfl, second_congr .rfl he, pullback,
    heq, (sliceJac (hf.differentiableAt (by decide)) he).sliceMetric_pull]

include hg hs hf he in
private lemma second_precomp_aux :
    second g (tx t' ∘ ψ) x (sliceNormal (g (tx t' (ψ x)))) =
      pull (second g (tx t') (ψ x) (sliceNormal (g (tx t' (ψ x))))) (jacmat ψ x) := by
  apply second_precomp hg (contDiffAt_const.tx contDiffAt_id) (contDiffAt_of_slice hf he)
  rw [jacmat_tx_eq_sliceIncl]
  exact hs.isUnitNormal.perp_zero

include hg hs hf he hd

/-- Naturality when the slices correspond with the same time orientation. -/
lemma sliceData_pullback' (ht : 0 < jacmat f (tx t x) 0 0) :
    sliceData (pullback f g) t x = (sliceData g t').pullback ψ x := by
  rw [sliceData_aux hg hf he hd,
    (sliceJac (hf.differentiableAt (by decide)) he).sliceNormal_pull hs hd ht,
    second_precomp_aux hg hs hf he]
  rfl

/-- Naturality with reversed time orientation. -/
lemma sliceData_pullback_neg (ht : jacmat f (tx t x) 0 0 < 0) :
    sliceData (pullback f g) t x = (sliceData g t').flipK.pullback ψ x := by
  rw [sliceData_aux hg hf he hd,
    (sliceJac (hf.differentiableAt (by decide)) he).sliceNormal_pull_neg hs hd ht,
    second_neg_vec, second_precomp_aux hg hs hf he, ← neg_pull]
  rfl

end Coord

namespace Data

variable {d d' : Data} {x : V 3} {f f' : V 3 → V 3}

lemma flipK_congr (he : d x = d' x) :
    d.flipK x = d'.flipK x := by
  rw [flipK, flipK, h, k, he]

lemma flipK_eq_flipK_iff : d.flipK x = d'.flipK x ↔ d x = d' x :=
  ⟨fun h => by simpa only [flipK_flipK] using flipK_congr h, flipK_congr⟩

lemma pullback_congr (he : d (f x) = d' (f x)) :
    d.pullback f x = d'.pullback f x := by
  rw [pullback, Coord.pullback, Coord.pullback, h, k, he]
  rfl

lemma pullback_congr_right (d : Data) (he : f =ᶠ[𝓝 x] f') :
    d.pullback f x = d.pullback f' x := by
  rw [pullback, Coord.pullback, Coord.pullback, he.eq_of_nhds, he.jacmat_eq]
  rfl

lemma pullback_eq_pullback_iff (hd : (jacmat f x).det ≠ 0) :
    d.pullback f x = d'.pullback f x ↔ d (f x) = d' (f x) := by
  refine ⟨fun h => ?_, pullback_congr⟩
  exact Prod.ext ((pull_eq_iff hd).mp (congrArg Prod.fst h))
    ((pull_eq_iff hd).mp (congrArg Prod.snd h))

lemma pullback_id (d : Data) : d.pullback id = d := by
  funext x
  rw [pullback, Coord.pullback, Coord.pullback, jacmat_id, pull_one, pull_one]
  rfl

lemma pullback_comp (d : Data) (hf' : DifferentiableAt ℝ f' (f x)) (hf : DifferentiableAt ℝ f x) :
    d.pullback (f' ∘ f) x = (d.pullback f').pullback f x := by
  rw [pullback, Coord.pullback, Coord.pullback, jacmat_comp hf' hf, pull_mul, pull_mul]
  rfl

end Data

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
