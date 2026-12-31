module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Pulling back a tiny displacement through a distorted motion

For the small shears in Paper I we have an outward path through the lens,
a tiny perturbation at the tip and then the return path. We need mild
behavior of the composite **everywhere**, even outside the part used
for the shear. Here we show that for a few derivatives this follows from
our two-ended distortion estimates for the outward path, by a finite
Taylor expansion. We implement the expansion by repeated FTC.

If `y = F x`, write `l` for the forward and `n` the backward rate of
stretching at this trajectory. Near `y`, think of the tip perturbation `v`
(as well as its derivatives) as having size `1/(l*n)`. We estimate
`G(F x + v(F x)) - x`, with `G` the inverse motion, in a jet norm at
scale `1/l`. The image scale of `F` is 1 here, whereas a priori the
symbol bounds on `G` have radius `1/n`. This loss would be disastrous in
a direct chain rule.

But we can treat `DG∘F` in that jet norm as having size `n`, precisely
the input-end distortion estimate on the inverse Jacobian. To access
higher derivatives, if `U∘F` has size `A`, reason
`DU(F x) = D(U∘F)(x) DG(F x)`, costing `l*n` (and a derivative).
So upon Taylor expanding `G` in `v`, every term really has size `1/l`.
The rough output-end distortion estimate suffices to bound the remainder:
high derivatives of `G` cost only powers of `n`, not `l*n`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

noncomputable section

open Metric Set
open scoped ContDiff FastVector

namespace VolumePreserving.Motion

namespace TinyShift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Variation along a small displacement. -/
private theorem variation {U : R3 → E} (hU : ContDiff ℝ ∞ U)
    {f w : R3 → R3} (hf : ContDiff ℝ ∞ f) {x : R3} {k : ℕ} {r D C : ℝ}
    (hw : JetBoundAt k 2 r w x D)
    (bound : ∀ v, JetBoundAt k 2 r v x D →
      JetBoundAt k 2 r (fun z => fderiv ℝ U (f z + v z)) x C) :
    JetBoundAt k 2 r (fun z => U (f z + w z) - U (f z)) x (C * D) := by
  have hs : ContDiffAt ℝ k f x := (contDiff_infty.mp hf k).contDiffAt
  let L (_ : R3) : R3 →L[ℝ] E := 0
  rw [show (fun z => U (f z + w z) - U (f z)) =
    fun z => U (f z + w z) - U (f z) - L z (f z + w z - f z) by simp [L]]
  refine jetAt_comp_sub_core contDiffAt_const hs (hs.add hw.smooth)
    (fun _ _ => (contDiff_infty.mp hU _).contDiffAt) ?_ (by simpa using hw.le)
  intro s hs
  have a := bound _ ((hw.const_smul s).weaken (by
    rw [Real.norm_of_nonneg hs.1]; exact mul_le_of_le_one_left hw.nonneg hs.2))
  simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left,
    sub_zero, add_comm (s • _)]
  exact a

structure Setting (F : Motion) (t : ℝ) (x : R3) (P l n : ℝ) : Prop extends Warp F t x P l n where
  large : 100 ≤ P
  high : P ^ 2 ≤ l

/-- The two estimates for a Taylor induction at remaining depth `k`.
We exploit slack `l^k` in the second estimate to absorb at the end
the `n^3` loss of naive composition. -/
structure Bounds (F : Motion) (t : ℝ) (x : R3) (P l n : ℝ)
    (k : ℕ) (U : R3 → E) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  sharp : JetBoundAt (3 + k) 2 (P ^ 2 * l)⁻¹ (U ∘ F t) x A
  rough : JetBoundOn (3 + k) 2 (P * n)⁻¹ U (closedBall (F t x) (P * n)⁻¹) (A * l ^ k / n ^ 3)

namespace Setting

variable {F : Motion} {t : ℝ} {x : R3} {P l n : ℝ} (h : Setting F t x P l n)
variable {A : ℝ} {U : R3 → E} {k : ℕ} {w : R3 → R3}

include h

theorem data : 100 ≤ P ∧ P ^ 2 ≤ l ∧ 1 ≤ n :=
  ⟨h.large, h.high, h.one_le_n⟩

theorem shrink : (P ^ 2 * l)⁻¹ ≤ (P * l)⁻¹ := by
  pay [h.data]

theorem fwd_jetSeminorm : jetSeminorm 3 2 (P ^ 2 * l)⁻¹ (F t) x ≤ P⁻¹ :=
  (h.jetSeminorm_le h.center 3 (by pay [h.data]) h.shrink).trans (by pay [h.data])

/-- Rough-only bound. Scale up the `1/(P*n)` symbol estimate to allow
composition with the winding, whose image scale is `1/P`; lose
`(2n)^3`, paid by `n⁻³` slack at the bottom of the induction. -/
theorem depth_zero (hu : Bounds F t x P l n 0 U A)
    (hw : JetBoundAt 3 2 (P ^ 2 * l)⁻¹ w x (P / (l * n))) :
    JetBoundAt 3 2 (P ^ 2 * l)⁻¹ (fun z => U (F t z + w z)) x (P * A) := by
  have small : P / (l * n) ≤ (P * n)⁻¹ := by pay [h.data]
  have hz : F t x + w x ∈ closedBall (F t x) (P * n)⁻¹ := by
    simpa using hw.norm_le.trans small
  have hF := F.finiteAt t 3 x
  refine (((hu.rough _ hz).scale (one_le_mul_of_one_le_of_one_le one_le_two h.one_le_n)).comp'
    (f := fun z => F t z + w z) (x := x) (hF.add hw.smooth) ?_).weaken ?_
  · exact (jetSeminorm_add hF hw.smooth).trans
      ((add_le_add h.fwd_jetSeminorm hw.hle).trans (by pay [h.data]))
  · rw [pow_zero, mul_one]
    pay [h.data, hu.sharp.nonneg]

/-- Feed the two bounds on `U` to get the two bounds on `DU`.
In the sharp one, differentiate at cost roughly `l`, insert
`B` (inverse Jacobian, size `n`). In the rough one just
differentiate at cost roughly `n`, increasing slack. -/
theorem differentiate (hk : k < 6) (hu : Bounds F t x P l n (k + 1) U A) :
    Bounds F t x P l n k (fderiv ℝ U) (P ^ 4 * l * n * A) := by
  have hA := hu.sharp.nonneg
  have loss : (((3 + k : ℕ) : ℝ) + 1) ^ max 1 (2 : ℝ) ≤ P := by
    refine le_trans ?_ h.large
    rw [max_eq_right one_le_two, Real.rpow_two]
    norm_cast
    exact le_trans (Nat.pow_le_pow_left (by omega : 3 + k + 1 ≤ 10) 2) (by decide)
  refine ⟨hu.smooth.fderiv_right (by simp), ?_, ?_⟩
  · have eq : (fderiv ℝ U) ∘ F t =
        fun z => (fderiv ℝ (U ∘ F t) z).comp (F.B t z) := by
      funext z
      rw [fderiv_comp z (hu.smooth.differentiable (by simp) _) (F.diff t z)]
      ext1 v
      exact congrArg (fderiv ℝ U (F t z)) (F.D_B_apply t z v).symm
    rw [eq]
    refine ((hu.sharp.fderiv (k := 3 + k) (by pay [h.data])).clm_comp
      ((h.jetNorm_B _).shrink h.shrink)).weaken ?_
    pay [h.data, loss, hA]
  · refine (hu.rough.fderiv (k := 3 + k) (by pay [h.data])).weaken ?_
    rw [pow_succ l]
    pay [h.data, loss, hA, pow_nonneg h.pos_l.le k]

/-- FTC induction. Pay roughly `P^6` per derivative. -/
theorem bound (hk : k ≤ 6) (hu : Bounds F t x P l n k U A)
    (hw : JetBoundAt 3 2 (P ^ 2 * l)⁻¹ w x (P / (l * n))) :
    JetBoundAt 3 2 (P ^ 2 * l)⁻¹ (fun z => U (F t z + w z)) x (P ^ (1 + 6 * k) * A) := by
  induction k generalizing E A w with
  | zero => simpa using h.depth_zero hu hw
  | succ k ih =>
    have diff := variation hu.smooth (F.smooth_at t) hw
      (fun _ => ih (Nat.le_of_succ_le hk) (h.differentiate hk hu))
    have init : JetBoundAt 3 2 (P ^ 2 * l)⁻¹ (fun z => U (F t z)) x A := hu.sharp.order (by omega)
    have sum := diff.add init
    simp only [sub_add_cancel] at sum
    refine sum.weaken ?_
    rw [Nat.mul_succ, ← add_assoc, pow_add _ _ 6]
    pay [h.data, hu.sharp.nonneg, one_le_pow₀ h.one_le (n := 1 + 6 * k)]

end Setting
end TinyShift

open TinyShift

/-- The pullback of a tiny displacement has size about `1/l` on the
natural scale about `1/l`, through three derivatives. Loss `P` in
the inputs, polynomial in `P` in the output. Use when `l` is large
and `n ≤ l^2`. -/
public theorem Warp.wiggle {F : Motion} {t : ℝ} {x : R3} {P l n : ℝ}
    (hf : Warp F t x P l n)
    (large : 100 ≤ P) (high : P ^ 2 ≤ l) (aspect : n ≤ l ^ 2)
    {v : R3 → R3} (hv : JetBoundAt 3 2 P⁻¹ v (F t x) (P / (l * n))) :
    JetBoundAt 3 2 (P ^ 2 * l)⁻¹ (fun z => F.symm t (F t z + v (F t z)) - z) x (P ^ 39 / l) := by
  have h : Setting F t x P l n := ⟨hf, large, high⟩
  have hu : Bounds F t x P l n 6 (fderiv ℝ (F.symm t)) (P * n) :=
    ⟨(F.symm.smooth_at t).fderiv_right (by simp), (h.jetNorm_B _).shrink h.shrink,
      (hf.bwd.jetNorm_D _).weaken (by pay [h.data, aspect])⟩
  have diff := variation (F.symm.smooth_at t) (F.smooth_at t)
    (hv.comp' (F.finiteAt t _ _) h.fwd_jetSeminorm)
    (fun _ => h.bound le_rfl hu)
  simp only [symm_apply_apply] at diff
  exact diff.weaken (by pay [h.data])

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
