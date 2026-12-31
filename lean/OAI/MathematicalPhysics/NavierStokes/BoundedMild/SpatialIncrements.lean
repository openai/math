module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.Volterra.PowerWeights

/-!
# Spatial translation estimates for a mild trajectory

The increment of the Duhamel term is controlled by the increment of the
velocity. The weighted estimate costs the same on every time interval.
It gives both interior smoothing and propagation of regularity from the
initial slice.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.BoundedMild

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild.Increments

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

-- Don't unfold kernel formulas in defeq comparisons.
attribute [local irreducible] oseen

abbrev Velocity := R3 → R3
local notation "J(" k ", " f ", " A ")" => JetBoundOn k 1 1 f univ A
local notation "χ" => (-1 / 2 : ℝ)

def delta {E : Type} [Sub E] (h : R3) (f : R3 → E) : R3 → E :=
  (fun x => f (h + x)) - f

variable {k : ℕ} {ν A B t : ℝ}

section Space

variable {f : Velocity}

lemma increment (hf : J(k + 1, f, A)) (h : R3) :
    J(k, delta h f, (k + 1 : ℝ) * A * ‖h‖) := by
  intro x _
  simpa using! (hf.subset (subset_univ _)).comp_sub zero_lt_one
    (contDiffAt_id (x := x)) (contDiffAt_const (c := h) |>.add contDiffAt_id)
    (jetSeminorm_id.trans (by norm_num))
    ((jetSeminorm_shift (f := fun z => z)).le.trans (jetSeminorm_id.trans (by norm_num)))
    (B := ‖h‖) (by simp)

lemma bump (hf : J(k, f, A)) (hs : ContDiff ℝ (k + 1 : ℕ) f)
    (hd : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖ ≤ B * k.factorial) (hB : 0 ≤ B) :
    J(k + 1, f, A + B) := by
  intro x _
  refine ⟨hs.contDiffAt, ?_⟩
  rw [jetNorm_succ, ← norm_fderiv_iteratedFDeriv]
  refine add_le_add (hf.everywhere x).le ?_
  simp only [jetWeight, max_eq_right zero_le_one, one_pow, max_self, Real.rpow_one]
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_comm]
  exact (hd x).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))) hB)

/-- Recovering the next derivative from increments, using a derivative bound by Lip. -/
lemma recover (hf : J(k, f, A)) (hs : ContDiff ℝ (k + 1 : ℕ) f)
    (hB : 0 ≤ B) (hd : ∀ h, J(k, delta h f, B * ‖h‖)) :
    J(k + 1, f, A + B) := by
  refine bump hf hs (fun x => norm_fderiv_le_of_lip' ℝ (by positivity)
    (Eventually.of_forall fun y => ?_)) hB
  have h := ((hd (y - x)).everywhere x).iter_unit le_rfl
  rw [delta, iteratedFDeriv_sub_apply (hf.shift _ |>.contDiff.contDiffAt)
    hf.contDiff.contDiffAt, iteratedFDeriv_comp_add_left, sub_add_cancel, mul_right_comm] at h
  exact h

lemma weight (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ t ^ χ :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht' (by norm_num)

/-- Gain one derivative using the anisotropic heat estimate at a scalar diffusion matrix. -/
lemma free (k : ℕ) (hν : 0 < ν) (hA : 0 < A) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ {f g : Velocity}, J(k, f, A) → J(k + 1, g, A) →
      ∀ h, J(k, delta h (heat (ν * t) f + g), C * ‖h‖ * t ^ χ) := by
  obtain ⟨C, hC, h⟩ := iteratedFDeriv_anisoHeat_le (d := 3) (E := R3 [×k]→L[ℝ] R3) 1
  refine ⟨(k + 1 : ℝ) * ((A + C * ν ^ χ * A) + A), by positivity, ?_⟩
  intro t ht ht' f g hf hg v
  have hp := mul_pos hν ht
  have bc : BoundedContDiff k f := ⟨_, hf⟩
  rw [← anisoHeat_scalar (bc.order (Nat.zero_le _)) hp.le]
  have hj : J(k + 1, anisoHeat ((ν * t) • 1) f, A + C * (ν * t) ^ χ * A) := by
    refine bump (anisoHeat_jetOn bc hf _) ((contDiff_anisoHeat
      (bc.order (Nat.zero_le _)) hp le_rfl).of_le (nat_le_infty _)) ?_ (by positivity)
    rw [iteratedFDeriv_anisoHeat bc]
    intro x
    rw [← norm_iteratedFDeriv_one]
    refine (h (hf.contDiff.continuous_iteratedFDeriv le_rfl)
      (fun y => (hf.everywhere y).iter_unit le_rfl) hp le_rfl x).trans ?_
    rw [pow_one, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, neg_div]
  have hg' := hg.weaken (le_mul_of_one_le_right hA.le (weight ht ht'))
  have hj' := hj.weaken (add_le_add (le_mul_of_one_le_right hA.le (weight ht ht')) le_rfl)
  refine (increment (hj'.add hg') v).weaken (le_of_eq ?_)
  rw [Real.mul_rpow hν.le ht.le]
  ring

open BoundedMild (tensor)

/-- Cost of the spatial convolution on an increment of the flux. -/
lemma forcing_est (k : ℕ) (hν : 0 < ν) (A : ℝ) :
    ∃ C, ∀ {f : Velocity}, J(k, f, A) → ∀ {h B}, J(k, delta h f, B) → ∀ {t : ℝ}, 0 < t →
      J(k, delta h (stokes (ν * t) (BoundedMild.tensor f)), C * B * t ^ χ) := by
  obtain ⟨C, _, h⟩ := oseen_estimate₀ hν
  refine ⟨C * (2 * A), ?_⟩
  intro f hf z B hd t ht
  have hp := mul_pos hν ht
  let g x := f (z + x)
  have hg : J(k, g, A) := hf.shift _
  have hj : J(k, BoundedMild.tensor g - BoundedMild.tensor f, 2 * A * B) :=
    fun x hx => BoundedMild.tensor_gap (hg x hx) (hf x hx) (hd x hx)
  have mem {f} (hf : J(k, f, A)) : MemLp (BoundedMild.tensor f) ⊤ volume :=
    KernelOperators.bc_memLp ((BoundedMild.tensor_jetNorm hf).bcOn zero_lt_one)
  rw [show delta z _ = stokes (ν * t) (tensor g - BoundedMild.tensor f) by
    rw [BoundedMild.stokes_sub hp (mem hg) (mem hf)]
    exact funext fun x => by simp only [delta, Pi.sub_apply, stokes, add_sub_assoc]; rfl]
  exact (BoundedMild.stokes_jet hp (h ht) zero_lt_one hj).weaken
    (le_of_eq (by rw [← neg_div]; ring))

end Space

/-- Cost of the Duhamel term in terms of a prior weighted increment bound. -/
lemma duhamel (k : ℕ) (hν : 0 < ν) (A : ℝ) :
    ∃ C, ∀ {s t : ℝ} {u : ℝ → Velocity}, s < t →
      let g := BoundedMild.source ν u t
      (∀ x, IntegrableOn (fun r => g r x) (Ioo s t)) →
      ∀ {h B}, (∀ r ∈ Ioo s t, J(k, u r, A) ∧ J(k, delta h (u r), B * (r - s) ^ χ)) →
      J(k, delta h (fun x => ∫ r in Ioo s t, g r x), C * B) := by
  obtain ⟨F, hf⟩ := forcing_est k hν A
  refine ⟨F * Volterra.beta χ χ, ?_⟩
  intro s t u hst g hi h B hj
  rw [mul_right_comm,
    ← show (t - s) ^ (1 + χ + χ) * Volterra.beta χ χ = Volterra.beta χ χ by norm_num,
    ← Volterra.integral_beta χ χ hst, ← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo]
  have hp : -1 < χ := by norm_num
  rw [show delta h (fun x => ∫ r in Ioo s t, g r x) =
      fun x => ∫ r in Ioo s t, delta h (g r) x from
    funext fun x => (integral_sub (hi _) (hi x)).symm]
  refine jetOn_integral isOpen_univ zero_lt_one
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp
      ((Volterra.intervalIntegrable_beta hp hp hst.le).const_mul _)) ?_
    (fun x _ => ((hi (h + x)).sub (hi x)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (hf (hj r hr).1 (hj r hr).2 (sub_pos.mpr hr.2)).weaken (le_of_eq (by ring))

lemma delta_sub (h : R3) (f g : Velocity) :
    delta h (f - g) = delta h f - delta h g :=
  funext fun _ => sub_sub_sub_comm _ _ _ _

end OAI.MathematicalPhysics.NavierStokes.BoundedMild.Increments
