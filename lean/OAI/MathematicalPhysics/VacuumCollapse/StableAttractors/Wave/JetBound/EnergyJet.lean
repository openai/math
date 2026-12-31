module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# More calculus of uniform jet bounds

`JetBound n f x m`: `Cⁿ` at `x` with derivatives through order `n` (including values)
bounded by `m` at `x`, in multilinear operator norm for positive orders. More API
(complements `Wave.Cauchy.Slice`); throughout, only local regularity needed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Set Filter
open scoped Topology

variable {E F G H : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {n : ℕ} {x : E} {f g : E → F} {m r : ℝ}

theorem const (n : ℕ) (x : E) (y : F) : JetBound n (fun _ => y) x ‖y‖ := by
  refine ⟨contDiffAt_const, fun k hk => ?_⟩
  by_cases h : k = 0
  · rw [h, norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne h, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

theorem zero (n : ℕ) (x : E) : JetBound n (0 : E → F) x 0 :=
  (const n x (0 : F)).mono (norm_zero.le)

theorem neg (hf : JetBound n f x m) : JetBound n (-f) x m :=
  ⟨hf.smooth.neg, fun k hk => by
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hf.bound k hk⟩

theorem add (hf : JetBound n f x m) (hg : JetBound n g x r) :
    JetBound n (f+g) x (m+r) := by
  refine ⟨hf.smooth.add hg.smooth, fun k hk => ?_⟩
  rw [iteratedFDeriv_add_apply]
  · exact (norm_add_le ..).trans (add_le_add (hf.bound k hk) (hg.bound k hk))
  · exact_mod_cast (hf.lower hk).smooth
  · exact_mod_cast (hg.lower hk).smooth

theorem sub (hf : JetBound n f x m) (hg : JetBound n g x r) :
    JetBound n (f-g) x (m+r) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → E → F} {r : ι → ℝ}
    (h : ∀ i ∈ s, JetBound n (f i) x (r i)) :
    JetBound n (∑ i ∈ s, f i) x (∑ i ∈ s, r i) :=
  sum_induction₂ (JetBound n · x ·) (fun ha hb => ha.add hb) (zero n x) h

theorem bound_apply (hf : JetBound n f x m) {k} (hk : k ≤ n) (z : Fin k → E) :
    ‖iteratedFDeriv ℝ k f x z‖ ≤ m * ∏ i, ‖z i‖ :=
  ((iteratedFDeriv ℝ k f x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hf.bound k hk) (by positivity))

theorem prodMk {g : E → G} (hf : JetBound n f x m) (hg : JetBound n g x m) :
    JetBound n (fun y => (f y, g y)) x m := by
  refine ⟨hf.smooth.prodMk hg.smooth, fun k hk => ?_⟩
  rw [iteratedFDeriv_prodMk hf.smooth hg.smooth (by exact_mod_cast hk)]
  exact ContinuousMultilinearMap.opNorm_le_bound hf.nonneg fun z =>
    max_le (hf.bound_apply hk z) (hg.bound_apply hk z)

theorem clm_unit (hf : JetBound n f x m) (L : F →L[ℝ] G) (hl : ‖L‖ ≤ 1) :
    JetBound n (L ∘ f) x m :=
  (hf.clm L).mono (mul_le_of_le_one_left hf.nonneg hl)

theorem fst {f : E → F × G} (hf : JetBound n f x m) :
    JetBound n (fun y => (f y).1) x m :=
  hf.clm_unit (.fst ℝ F G) (ContinuousLinearMap.norm_fst_le ..)

theorem snd {f : E → F × G} (hf : JetBound n f x m) :
    JetBound n (fun y => (f y).2) x m :=
  hf.clm_unit (.snd ℝ F G) (ContinuousLinearMap.norm_snd_le ..)

section
variable {ι : Type} [Fintype ι]
  {V : ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {f : E → ∀ i, V i}

theorem apply (hf : JetBound n f x m) (i : ι) :
    JetBound n (fun y => f y i) x m :=
  hf.clm_unit (ContinuousLinearMap.proj i) (by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    exact norm_le_pi_norm z i)

theorem pi (hm : 0 ≤ m) (h : ∀ i, JetBound n (fun y => f y i) x m) :
    JetBound n f x m := by
  have hc : CAt n f x := contDiffAt_pi.mpr fun i => (h i).smooth
  refine ⟨hc, fun k hk => ContinuousMultilinearMap.opNorm_le_bound hm fun z =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  let L : (∀ i, V i) →L[ℝ] V i := ContinuousLinearMap.proj i
  have hi : JetBound n (L ∘ f) x m := h i
  have hi' := hi.bound_apply hk z
  rw [L.iteratedFDeriv_comp_left hc (by exact_mod_cast hk)] at hi'
  exact hi'

end

/-! ## Chain rule -/

/-- Chain rule: polynomial cost for the inner function. -/
theorem comp {g : F → G} (hg : JetBound n g (f x) r) (hf : JetBound n f x m) :
    JetBound n (g ∘ f) x (n.factorial * r * (max 1 m)^n) := by
  refine ⟨hg.smooth.comp x hf.smooth, fun k hk => ?_⟩
  obtain ⟨t, ht', ht, hxt⟩ := mem_nhds_iff.mp hg.smooth.ev_nat
  obtain ⟨s, hs', hs, hxs⟩ := mem_nhds_iff.mp (hf.smooth.ev_nat.and
    (hf.smooth.continuousAt.eventually (ht.eventually_mem hxt)))
  have h1 : ContDiffOn ℝ (n : ℕ∞) g t :=
    fun y hy => (show CAt n g y from ht' hy).contDiffWithinAt
  have h2 : ContDiffOn ℝ (n : ℕ∞) f s := fun _ hy => (hs' hy).1.contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen _ hs hxs]
  refine (norm_iteratedFDerivWithin_comp_le (C := r) (D := max 1 m) h1 h2
    (by exact_mod_cast hk) ht.uniqueDiffOn hs.uniqueDiffOn (fun _ hy => (hs' hy).2) hxs
    ?_ ?_).trans ?_
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen _ ht hxt]
    exact hg.bound _ (hj.trans hk)
  · intro j hj hj'
    rw [iteratedFDerivWithin_of_isOpen _ hs hxs]
    refine (hf.bound _ (hj'.trans hk)).trans ((le_max_right 1 m).trans ?_)
    simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 m) hj
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hg.nonneg)
      (pow_le_pow_right₀ (le_max_left ..) hk) (by positivity)
      (mul_nonneg (by positivity) hg.nonneg)

/-- Leibniz rule: product cost, via binomial sum. -/
theorem bilin {g : E → G} (hf : JetBound n f x m) (hg : JetBound n g x r)
    (L : F →L[ℝ] G →L[ℝ] H) :
    JetBound n (fun y => L (f y) (g y)) x (‖L‖ * (2^n * m * r)) := by
  refine ⟨L.isBoundedBilinearMap.contDiff.comp₂_contDiffAt hf.smooth hg.smooth, fun k hk => ?_⟩
  obtain ⟨s, h, hs, hx⟩ := mem_nhds_iff.mp (hf.smooth.ev_nat.and hg.smooth.ev_nat)
  have h1 : ContDiffOn ℝ (n : ℕ∞) f s := fun _ hy => (h hy).1.contDiffWithinAt
  have h2 : ContDiffOn ℝ (n : ℕ∞) g s := fun _ hy => (h hy).2.contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen _ hs hx]
  refine (L.norm_iteratedFDerivWithin_le_of_bilinear h1 h2 hs.uniqueDiffOn hx
    (by exact_mod_cast hk)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
  refine (Finset.sum_le_sum (g := fun i => k.choose i * m * r) ?_).trans ?_
  · intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_of_isOpen _ hs hx]
    have hc : (0 : ℝ) ≤ k.choose i := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound _ (hi'.trans hk)) hc)
      (hg.bound _ ((Nat.sub_le ..).trans hk)) (norm_nonneg _) (mul_nonneg hc hf.nonneg)
  · rw [← Finset.sum_mul, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hf.nonneg) hg.nonneg
    exact_mod_cast (Nat.sum_range_choose k).le.trans (Nat.pow_le_pow_right (by decide) hk)

theorem bilin_unit {g : E → G} (hf : JetBound n f x m) (hg : JetBound n g x r)
    (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1) :
    JetBound n (fun y => L (f y) (g y)) x (2^n * m * r) :=
  (hf.bilin hg L).mono (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) hf.nonneg) hg.nonneg) hL)

theorem clm_apply {f : E → G →L[ℝ] H} {g : E → G}
    (hf : JetBound n f x m) (hg : JetBound n g x r) :
    JetBound n (fun y => f y (g y)) x (2^n * m * r) :=
  hf.bilin_unit hg (.id ℝ _) ContinuousLinearMap.norm_id_le

theorem smul {f : E → ℝ} (hf : JetBound n f x m) (hg : JetBound n g x r) :
    JetBound n (fun y => f y • g y) x (2^n * m * r) :=
  hf.bilin_unit hg (.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le

theorem mul {f g : E → ℝ} (hf : JetBound n f x m) (hg : JetBound n g x r) :
    JetBound n (fun y => f y * g y) x (2^n * m * r) :=
  hf.smul hg

/-! ## Induction in the regularity -/

theorem of_fderiv {n} (hc : CAt (n+1 : ℕ) f x)
    (hf : ‖f x‖ ≤ m) (hd : JetBound n (_root_.fderiv ℝ f) x m) :
    JetBound (n+1) f x m := by
  refine ⟨hc, fun k hk => ?_⟩
  cases k with
  | zero => rwa [norm_iteratedFDeriv_zero]
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact hd.bound k (Nat.le_of_succ_le_succ hk)

theorem order_zero (hc : CAt 0 f x) (hf : ‖f x‖ ≤ m) : JetBound 0 f x m := by
  refine ⟨by simpa using hc, fun k hk => ?_⟩
  rwa [hk.antisymm (Nat.zero_le _), norm_iteratedFDeriv_zero]

theorem id (n) (x : E) : JetBound n (fun y => y) x (max ‖x‖ 1) := by
  cases n with
  | zero => exact order_zero contDiffAt_id (le_max_left ..)
  | succ n =>
    refine of_fderiv contDiffAt_id (le_max_left ..) ?_
    have he : _root_.fderiv ℝ (fun y : E => y) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun _ => fderiv_id
    rw [he]
    exact (const n x _).mono (ContinuousLinearMap.norm_id_le.trans (le_max_right ..))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound
