module

public import OAI.Analysis.VectorCalculus.LieDerivative
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Spatial jet estimates for Lie differentiation

For `IsTrAdv` we have an estimate in terms of `‖Z‖`. For concrete Lie
derivatives `lieBracket`, `lieOne`, `lieTwo` there are also direct
bounds.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

namespace JetBounds
open scoped FastVector FastNormed

variable {d k : ℕ} {𝕜 : Type} [RCLike 𝕜] {σ r A B : ℝ}
  {u v : V d → V d 𝕜} {x : V d} {S : Set (V d)}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {L : (V d → V d 𝕜) → (V d → E) → V d → E}
  {Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E} {f : V d → E}

theorem JetBoundAt.trAdv (h : IsTrAdv L Z) (hu : JetBoundAt (k + 1) σ r u x A)
    (hf : JetBoundAt (k + 1) σ r f x B) (hr : 0 < r) :
    JetBoundAt k σ r (L u f) x ((1 + ‖Z‖) * d * pdCost k σ r * A * B) := by
  have hk := k.le_succ
  rw [h.eq]
  refine (((hu.order hk).advect hf hr).add ((hu.jacobian hr).bilin (Z.bilinearRestrictScalars ℝ)
    (hf.order hk))).weaken (le_of_eq ?_)
  simp only [ContinuousLinearMap.norm_bilinearRestrictScalars, add_mul, one_mul, mul_assoc]

theorem JetBoundOn.trAdv (h : IsTrAdv L Z) (hu : JetBoundOn (k + 1) σ r u S A)
    (hf : JetBoundOn (k + 1) σ r f S B) (hr : 0 < r) :
    JetBoundOn k σ r (L u f) S ((1 + ‖Z‖) * d * pdCost k σ r * A * B) :=
  fun y hy => (hu y hy).trAdv h (hf y hy) hr

theorem BoundedContDiffOn.trAdv (h : IsTrAdv L Z)
    (hu : BoundedContDiffOn (k + 1) u S) (hf : BoundedContDiffOn (k + 1) f S) :
    BoundedContDiffOn k (L u f) S :=
  ⟨_, hu.bound.trAdv h hf.bound zero_lt_one⟩

end

theorem JetBoundAt.lieBracket (hu : JetBoundAt (k + 1) σ r u x A) (hv : JetBoundAt (k + 1) σ r v x B)
    (hr : 0 < r) :
    JetBoundAt k σ r (lieBracket u v) x (2 * d * pdCost k σ r * A * B) := by
  have hk := k.le_succ
  refine (((hu.order hk).advect hv hr).sub ((hv.order hk).advect hu hr)).weaken (le_of_eq ?_)
  rw [mul_right_comm _ B A]
  simp only [← two_mul, mul_assoc]

theorem JetBoundAt.lieTwo (hu : JetBoundAt (k + 1) σ r u x A) (hv : JetBoundAt (k + 1) σ r v x B)
    (hr : 0 < r) :
    JetBoundAt k σ r (lieTwo u v) x (3 * d * pdCost k σ r * A * B) := by
  refine ((hu.lieBracket hv hr).add
    ((hu.coordDivergence hr).smul (hv.order k.le_succ))).weaken (le_of_eq ?_)
  rw [show (3 : ℝ) = 2 + 1 from by norm_num]
  simp only [add_mul, one_mul]

theorem JetBoundAt.lieOne (hu : JetBoundAt (k + 1) σ r u x A) (hv : JetBoundAt (k + 1) σ r v x B)
    (hr : 0 < r) :
    JetBoundAt k σ r (lieOne u v) x (2 * d * pdCost k σ r * A * B) := by
  refine (hu.trAdv lieOne_op hv hr).weaken ?_
  have := pdCost_pos k σ hr
  have := hu.nonneg
  have := hv.nonneg
  rw [show (2 : ℝ) = 1 + 1 from by norm_num]
  gcongr
  exact norm_transpCLM_le

theorem JetBoundOn.lieBracket (hu : JetBoundOn (k + 1) σ r u S A) (hv : JetBoundOn (k + 1) σ r v S B)
    (hr : 0 < r) :
    JetBoundOn k σ r (lieBracket u v) S (2 * d * pdCost k σ r * A * B) :=
  fun y hy => (hu y hy).lieBracket (hv y hy) hr

theorem BoundedContDiffOn.lieBracket (hu : BoundedContDiffOn (k + 1) u S)
    (hv : BoundedContDiffOn (k + 1) v S) :
    BoundedContDiffOn k (lieBracket u v) S :=
  ⟨_, hu.bound.lieBracket hv.bound zero_lt_one⟩

theorem JetBoundOn.lieTwo (hu : JetBoundOn (k + 1) σ r u S A) (hv : JetBoundOn (k + 1) σ r v S B)
    (hr : 0 < r) :
    JetBoundOn k σ r (lieTwo u v) S (3 * d * pdCost k σ r * A * B) :=
  fun y hy => (hu y hy).lieTwo (hv y hy) hr

theorem BoundedContDiffOn.lieTwo (hu : BoundedContDiffOn (k + 1) u S)
    (hv : BoundedContDiffOn (k + 1) v S) :
    BoundedContDiffOn k (lieTwo u v) S :=
  ⟨_, hu.bound.lieTwo hv.bound zero_lt_one⟩

theorem JetBoundOn.lieOne (hu : JetBoundOn (k + 1) σ r u S A) (hv : JetBoundOn (k + 1) σ r v S B)
    (hr : 0 < r) :
    JetBoundOn k σ r (lieOne u v) S (2 * d * pdCost k σ r * A * B) :=
  fun y hy => (hu y hy).lieOne (hv y hy) hr

theorem BoundedContDiffOn.lieOne (hu : BoundedContDiffOn (k + 1) u S)
    (hv : BoundedContDiffOn (k + 1) v S) :
    BoundedContDiffOn k (lieOne u v) S :=
  ⟨_, hu.bound.lieOne hv.bound zero_lt_one⟩

end JetBounds

end

end OAI.Analysis.Calculus
