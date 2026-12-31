module

public import OAI.Analysis.Calculus.JetBounds.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear jet calculus

Composition, products, and differentiation. In particular:

* `jetNorm_comp`, `Calculus.JetBounds.JetBoundAt.comp'`: sharp radius substitution in composition
* `jetNorm_bilin`: sharp product estimate; includes e.g. `Calculus.JetBounds.JetBoundAt.smul`
* `Calculus.JetBounds.JetBoundAt.multi`: multilinear operations
* `Calculus.JetBounds.JetBoundAt.iter`: cost of taking derivatives
* `Calculus.JetBounds.JetBoundAt.iter_shrink`: taking derivatives with a radius loss (no dependence on jet order)

For composition we use a majorant argument with *shifted factorials*. Fix σ ≥ 1.
For r ≥ 0 and shift a ≥ 0 integral, consider the polynomial in r

`Jᵃf(r) = ∑ᵢ rⁱ / (i! (a+i)!^(σ−1)) ‖Dⁱf‖`

truncated at some order k. Thus J⁰ is precisely the jet quantity.
Taking d/dr produces Jᵃ⁺¹ of the derivative, to order k−1. For a > 0,
Jᵃ of a product is bounded by Jᵃ of the first factor times J¹ of the second,
thanks to (a+i)! (1+j)! ≤ (a+i+j)! in the Leibniz sum.

We obtain

`Jᵃ(g ∘ f)(r) ≤ Jᵃg(R)`  with  `R = J⁰f(r) - ‖f‖`

by comparing radial derivatives and inducting on truncation degree. Indeed,

`Jᵃ⁺¹((Dg ∘ f) · Df)(r) ≤ Jᵃ⁺¹(Dg ∘ f)(r) * J¹(Df)(r) ≤ Jᵃ⁺¹(Dg)(R) * R'`.

So we need neither Faà di Bruno in full nor a radius loss.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

universe u v
variable {E : Type*} {F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {k l i : ℕ} {σ τ r s A : ℝ}
variable {f : E → F} {S : Set E} {x : E}

private lemma fact_mon {m : ℕ} (hi : i ≤ k) :
    k.factorial * (i + m).factorial ≤ (k + m).factorial * i.factorial := by
  rw [← Nat.factorial_mul_ascFactorial i, ← Nat.factorial_mul_ascFactorial k,
    mul_assoc, mul_comm _ i.factorial]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.ascFactorial_le _ (Nat.succ_le_succ hi)))

/-! ## Shifted majorants -/

namespace Shifted

def W (σ : ℝ) (a i : ℕ) (r : ℝ) : ℝ :=
  r ^ i / (i.factorial * ((a + i).factorial : ℝ) ^ (max 1 σ - 1))

def J (a k : ℕ) (σ : ℝ) (f : E → F) (x : E) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), W σ a i r * ‖iteratedFDeriv ℝ i f x‖

variable {a b : ℕ}

theorem W_nonneg (hr : 0 ≤ r) : 0 ≤ W σ a i r := by unfold W; positivity

theorem nonneg (hr : 0 ≤ r) : 0 ≤ J a k σ f x r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (W_nonneg hr) (norm_nonneg _)

theorem zero_shift : J 0 k σ f x (max 0 r) = jetNorm k σ r f x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [W, jetWeight, zero_add,
    mul_comm (i.factorial : ℝ), ← Real.rpow_add_one (by positivity), sub_add_cancel]

theorem zero_shift' (hr : 0 ≤ r) : J 0 k σ f x r = jetNorm k σ r f x := by
  rw [← zero_shift, max_eq_right hr]

theorem mono (hr : 0 ≤ r) (hs : r ≤ s) : J a k σ f x r ≤ J a k σ f x s := by
  unfold J W
  gcongr

theorem order_zero : J a 0 σ f x r = ‖f x‖ / (a.factorial : ℝ) ^ (max 1 σ - 1) := by
  simp [J, W, div_eq_mul_inv, mul_comm]

theorem radius_zero : J a k σ f x 0 = ‖f x‖ / (a.factorial : ℝ) ^ (max 1 σ - 1) := by
  unfold J
  rw [Finset.sum_range_succ']
  simp [W, div_eq_mul_inv, mul_comm]

theorem W_deriv :
    HasDerivAt (W σ a (i + 1)) (W σ (a + 1) i r) r := by
  unfold W
  convert! (hasDerivAt_pow (i + 1) r).div_const _ using 1
  rw [show a + 1 + i = a + (i + 1) by omega, Nat.factorial_succ]
  push_cast
  field_simp

@[simp] theorem W_zero : W σ a 0 r = 1 / (a.factorial : ℝ) ^ (max 1 σ - 1) := by simp [W]

theorem deriv : HasDerivAt (J a (k + 1) σ f x)
    (J (a + 1) k σ (fderiv ℝ f) x r) r := by
  unfold J
  simp_rw [Finset.sum_range_succ' (n := k + 1), W_zero]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  rw [norm_iteratedFDeriv_fderiv]
  exact W_deriv.mul_const _

theorem congr {g : E → F} (h : f =ᶠ[𝓝 x] g) :
    J a k σ f x r = J a k σ g x r :=
  Finset.sum_congr rfl fun _ _ => by rw [(h.iteratedFDeriv (𝕜 := ℝ) _).eq_of_nhds]

/-- Product bound in coefficient form. Valid when second shift b ≤ a and b ≤ 1. -/
theorem W_choose (hr : 0 ≤ r) (hb : b ≤ a) (hb' : b ≤ 1) {j : ℕ} :
    W σ a (i + j) r * (i + j).choose i ≤ W σ a i r * W σ b j r := by
  have hc : 0 ≤ max 1 σ - 1 := sub_nonneg.mpr (le_max_left ..)
  rw [W, W, W, Nat.cast_choose ℝ (Nat.le_add_right i j), Nat.add_sub_cancel_left]
  have hf : ((a + i).factorial : ℝ) * (b + j).factorial ≤ (a + (i + j)).factorial := by
    exact_mod_cast (by
      simpa [add_assoc, Nat.factorial_eq_one.mpr hb'] using
        fact_mon (m := j) (hb.trans (Nat.le_add_right a i)) :
        (a + i).factorial * (b + j).factorial ≤ (a + (i + j)).factorial)
  have hp := Real.rpow_le_rpow (by positivity) hf hc
  rw [Real.mul_rpow (by positivity) (by positivity)] at hp
  rw [pow_add]
  field_simp
  rw [mul_assoc (r ^ i * r ^ j)]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

open Finset in
lemma cauchy_sum_le (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    ∑ k ∈ range n, ∑ i ∈ range (k + 1), f i * g (k - i) ≤
    (∑ i ∈ range n, f i) * (∑ i ∈ range n, g i) := by
  rw [sum_comm' (t' := range n) (s' := fun i => Ico i n) (by simp; omega), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hf i)
  simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) fun k _ _ => hg k

variable (B : F →L[ℝ] G →L[ℝ] H) {g : E → G}

theorem iter_bilin_bound (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (fun y => B (f y) (g y)) x‖ ≤ ‖B‖ *
    ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ *
      ‖iteratedFDeriv ℝ (i - j) g x‖ := by
  obtain ⟨s, hs, ho, hx⟩ :=
    mem_nhds_iff.mp ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have hf' : ContDiffOn ℝ k f s := fun _ h => (hs h).1.contDiffWithinAt
  have hg' : ContDiffOn ℝ k g s := fun _ h => (hs h).2.contDiffWithinAt
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hx] using
    B.norm_iteratedFDerivWithin_le_of_bilinear hf' hg' ho.uniqueDiffOn hx (Nat.cast_le.mpr hi)

theorem bilin (hr : 0 ≤ r) (hb : b ≤ a) (hb' : b ≤ 1)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    J a k σ (fun y => B (f y) (g y)) x r ≤ ‖B‖ * (J a k σ f x r * J b k σ g x r) := by
  unfold J
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cauchy_sum_le _ _ (fun _ => mul_nonneg (W_nonneg hr) (norm_nonneg _))
      (fun _ => mul_nonneg (W_nonneg hr) (norm_nonneg _)) _) (norm_nonneg B))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left
    (iter_bilin_bound B hf hg (Finset.mem_range_succ_iff.mp hi)) (W_nonneg hr)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range_succ_iff.mp hj
  have hw := W_choose (i := j) (j := i - j) (σ := σ) hr hb hb'
  rw [Nat.add_sub_of_le hj'] at hw
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_right_comm _ _ (W σ b _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (norm_nonneg _)

private lemma compare {p q p' q' : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hr : 0 ≤ r) (h0 : p 0 = q 0)
    (h : ∀ t, 0 ≤ t → p' t ≤ q' t) : p r ≤ q r :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun t _ => (hp t).continuousAt.continuousWithinAt)
    (fun t _ => (hp t).hasDerivWithinAt) h0.le
    (fun t _ => (hq t).continuousAt.continuousWithinAt)
    (fun t _ => (hq t).hasDerivWithinAt)
    (fun t ht => h t ht.1) (right_mem_Icc.mpr hr)

private theorem comp {Y : Type (max u v)} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : F → Y} (hr : 0 ≤ r) (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    J a k σ (g ∘ f) x r ≤ J a k σ g (f x) (jetSeminorm k σ r f x) := by
  induction k generalizing r a Y with
  | zero => simp [order_zero]
  | succ k ih =>
    let R (t : ℝ) := J 0 (k + 1) σ f x t - ‖f x‖
    have R_eq t (ht : 0 ≤ t) : R t = jetSeminorm (k + 1) σ t f x := by
      simp [R, zero_shift' ht, jetSeminorm]
    rw [← R_eq _ hr]
    have hq t : HasDerivAt (fun t => J a (k + 1) σ g (f x) (R t))
        (J (a + 1) k σ (fderiv ℝ g) (f x) (R t) * J 1 k σ (fderiv ℝ f) x t) t :=
      HasDerivAt.comp t deriv (deriv.sub_const _)
    refine compare (fun t => deriv) hq hr ?_ ?_
    · rw [R_eq _ le_rfl, jetSeminorm_radius_zero, radius_zero, radius_zero]; rfl
    intro t ht
    have df : ContDiffAt ℝ k (fderiv ℝ f) x := hf.fderiv_right (by simp)
    have dg : ContDiffAt ℝ k (fderiv ℝ g) (f x) := hg.fderiv_right (by simp)
    have hf' : ContDiffAt ℝ k f x := hf.of_le (by simp)
    let L := ContinuousLinearMap.compL ℝ E F Y
    have eq : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] fun y => L ((fderiv ℝ g ∘ f) y) (fderiv ℝ f y) := by
      filter_upwards [hf.eventually (by simp),
        hf.continuousAt.eventually (hg.eventually (by simp))] with y hy hy'
      exact fderiv_comp _ (hy'.differentiableAt (by positivity))
        (hy.differentiableAt (by positivity))
    rw [congr eq, R_eq t ht]
    refine (bilin L ht (b := 1) (by omega) le_rfl (dg.comp x hf') df).trans ?_
    refine (mul_le_of_le_one_left (mul_nonneg (nonneg ht) (nonneg ht))
      (ContinuousLinearMap.norm_compL_le ..)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((ih ht hf' dg).trans (mono jetSeminorm_nonneg (jetSeminorm_mono (by omega) le_rfl le_rfl)))
      (nonneg ht)

end Shifted

/-! ## Composition -/

/-- Quantitative chain rule without constant or radius losses. -/
theorem jetNorm_comp {g : F → G} (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x) :
    jetNorm k σ r (fun y => g (f y)) x ≤ jetNorm k σ (jetSeminorm k σ r f x) g (f x) := by
  -- The induction in `Calculus.JetBounds.Shifted.comp` needs the universe containing F →L G.
  let L : G →ₗᵢ[ℝ] ULift.{u} G := (LinearIsometryEquiv.ulift ℝ G).symm.toLinearIsometry
  change jetNorm k σ r (g ∘ f) x ≤ _
  rw [← jetNorm_map_isometry L (hg.comp x hf), ← jetNorm_map_isometry L hg,
    ← Shifted.zero_shift, ← Shifted.zero_shift' jetSeminorm_nonneg]
  have he : jetSeminorm k σ (max 0 r) f x =
    jetSeminorm k σ r f x := by simp [jetSeminorm, jetNorm, jetWeight]
  rw [← he]
  exact Shifted.comp.{u, v} (g := fun y => L (g y)) (r := max 0 r) (a := 0) (σ := σ)
    (le_max_left ..) hf
    (L.contDiff.comp_contDiffAt _ hg)

theorem jetSeminorm_comp {g : F → G} (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x) :
    jetSeminorm k σ r (fun y => g (f y)) x ≤ jetSeminorm k σ (jetSeminorm k σ r f x) g (f x) :=
  sub_le_sub (jetNorm_comp hg hf) le_rfl

section Comp

variable {g : F → G} {T : Set F} {B : ℝ}

/-- Sharp composition bound: outer radius need only cover the positive-order inner jet. -/
theorem JetBoundAt.comp' (hg : JetBoundAt k σ s g (f x) A) (hf : ContDiffAt ℝ k f x)
    (hs : jetSeminorm k σ r f x ≤ s) : JetBoundAt k σ r (fun y => g (f y)) x A :=
  ⟨hg.smooth.comp x hf, (jetNorm_comp hg.smooth hf).trans (hg.shrink hs).le⟩

theorem JetBoundAt.comp (hg : JetBoundAt k σ B g (f x) A) (hf : JetBoundAt k σ r f x B) :
    JetBoundAt k σ r (fun y => g (f y)) x A :=
  hg.comp' hf.smooth hf.hle

theorem JetBoundOn.comp (hg : JetBoundOn k σ B g T A)
    (hf : JetBoundOn k σ r f S B) (hs : MapsTo f S T) :
    JetBoundOn k σ r (fun y => g (f y)) S A :=
  fun x hx => (hg _ (hs hx)).comp (hf x hx)

theorem BoundedContDiffOn.comp (hg : BoundedContDiffOn k g T)
    (hf : BoundedContDiffOn k f S) (hs : MapsTo f S T) :
    BoundedContDiffOn k (fun y => g (f y)) S :=
  ⟨_, hg.jetOn.comp hf.bound hs⟩

theorem BoundedContDiffOn.comp_univ (hg : BoundedContDiffOn k g univ) (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => g (f y)) S := hg.comp hf (mapsTo_univ ..)

/-- Variant paying larger inner radius excess rather than reducing scale. -/
theorem JetBoundAt.comp_scale (hg : JetBoundAt k σ s g (f x) A) (hf : ContDiffAt ℝ k f x)
    {d : ℝ} (hd : 1 ≤ d) (hs : jetSeminorm k σ r f x ≤ d * s) :
    JetBoundAt k σ r (fun y => g (f y)) x (d ^ k * A) := (hg.scale hd).comp' hf hs

theorem JetBoundAt.comp_unit (hg : JetBoundAt k σ 1 g (f x) A) (hf : JetBoundAt k σ r f x B) :
    JetBoundAt k σ r (fun y => g (f y)) x (max 1 B ^ k * A) :=
  hg.comp_scale hf.smooth (le_max_left ..) (by rw [mul_one]; exact hf.hle.trans (le_max_right ..))

theorem JetBoundOn.comp_unit (hg : JetBoundOn k σ 1 g T A) (hf : JetBoundOn k σ r f S B)
    (hs : MapsTo f S T) :
    JetBoundOn k σ r (fun y => g (f y)) S (max 1 B ^ k * A) :=
  fun x hx => (hg _ (hs hx)).comp_unit (hf x hx)

theorem jetSeminorm_comp_shrink (hg : ContDiffAt ℝ k g (f x)) (hf : ContDiffAt ℝ k f x)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hs : jetSeminorm k σ r f x ≤ d * s) :
    jetSeminorm k σ r (fun y => g (f y)) x ≤ d * jetSeminorm k σ s g (f x) :=
  (jetSeminorm_comp hg hf).trans
    ((jetSeminorm_mono le_rfl le_rfl hs).trans (jetSeminorm_shrink hd hd'))

end Comp

/-! ## Products -/

variable {B : ℝ}

section Bilinear

variable {g : E → G}

theorem jetNorm_bilin (L : F →L[ℝ] G →L[ℝ] H)
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jetNorm k σ r (fun y => L (f y) (g y)) x ≤
    ‖L‖ * (jetNorm k σ r f x * jetNorm k σ r g x) := by
  simp only [← Shifted.zero_shift]
  exact Shifted.bilin L (le_max_left ..) le_rfl (by omega) hf hg

theorem JetBoundAt.bilin (L : F →L[ℝ] G →L[ℝ] H)
    (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => L (f y) (g y)) x (‖L‖ * (A * B)) :=
  ⟨(L.contDiff.comp_contDiffAt x hf.smooth).clm_apply hg.smooth,
   (jetNorm_bilin L hf.smooth hg.smooth).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hf.le hg.le (jetNorm_nonneg ..) hf.nonneg) (norm_nonneg L))⟩

theorem JetBoundOn.bilin (L : F →L[ℝ] G →L[ℝ] H)
    (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => L (f y) (g y)) S (‖L‖ * (A * B)) :=
  fun x hx => JetBoundAt.bilin L (hf x hx) (hg x hx)

theorem BoundedContDiffOn.bilin (L : F →L[ℝ] G →L[ℝ] H)
    (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => L (f y) (g y)) S :=
  ⟨_, JetBoundOn.bilin L hf.bound hg.bound⟩

theorem JetBoundAt.bilin_one (L : F →L[ℝ] G →L[ℝ] H) (hL : ‖L‖ ≤ 1)
    (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => L (f y) (g y)) x (A * B) :=
  (hf.bilin L hg).weaken (mul_le_of_le_one_left (mul_nonneg hf.nonneg hg.nonneg) hL)

end Bilinear

section CLM

open ContinuousLinearMap

theorem JetBoundAt.clm_apply {f : E → F →L[ℝ] G} {g : E → F}
    (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => f y (g y)) x (A * B) :=
  hf.bilin_one (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (norm_id_le ..) hg

theorem JetBoundOn.clm_apply {f : E → F →L[ℝ] G} {g : E → F}
    (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => f y (g y)) S (A * B) :=
  fun x hx => (hf x hx).clm_apply (hg x hx)

theorem BoundedContDiffOn.clm_apply {f : E → F →L[ℝ] G} {g : E → F}
    (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => f y (g y)) S :=
  ⟨_, JetBoundOn.clm_apply hf.bound hg.bound⟩

theorem JetBoundAt.clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G}
    (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => (f y).comp (g y)) x (A * B) :=
  hf.bilin_one (compL ℝ F G H) (norm_compL_le ..) hg

theorem JetBoundOn.clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G}
    (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => (f y).comp (g y)) S (A * B) :=
  fun x hx => (hf x hx).clm_comp (hg x hx)

theorem BoundedContDiffOn.clm_comp {f : E → G →L[ℝ] H} {g : E → F →L[ℝ] G}
    (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => (f y).comp (g y)) S :=
  ⟨_, JetBoundOn.clm_comp hf.bound hg.bound⟩

end CLM

section Scalar

open ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {f : E → 𝕜} {g : E → F}

theorem JetBoundAt.smul (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => f y • g y) x (A * B) :=
  hf.bilin_one (lsmul ℝ 𝕜) opNorm_lsmul_le hg

theorem JetBoundOn.smul (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => f y • g y) S (A * B) :=
  fun x hx => (hf x hx).smul (hg x hx)

theorem BoundedContDiffOn.smul (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => f y • g y) S :=
  ⟨_, JetBoundOn.smul hf.bound hg.bound⟩

end Scalar

section Ring

open ContinuousLinearMap

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}

theorem JetBoundAt.mul (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => f y * g y) x (A * B) :=
  hf.bilin_one (ContinuousLinearMap.mul ℝ R) (opNorm_mul_le ..) hg

theorem JetBoundOn.mul (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => f y * g y) S (A * B) :=
  fun x hx => (hf x hx).mul (hg x hx)

theorem BoundedContDiffOn.mul (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => f y * g y) S :=
  ⟨_, JetBoundOn.mul hf.bound hg.bound⟩

variable [NormOneClass R]

private theorem jetAt_one : JetBoundAt k σ r (fun _ => (1 : R)) x 1 := by
  simpa using JetBoundAt.const (k := k) (σ := σ) (r := r) (x := x) (1 : R)

theorem JetBoundAt.pow (m : ℕ) (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => f y ^ m) x (A ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact jetAt_one
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

theorem JetBoundOn.pow (m : ℕ) (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => f y ^ m) S (A ^ m) :=
  fun x hx => JetBoundAt.pow m (hf x hx)

theorem BoundedContDiffOn.pow (m : ℕ) (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => f y ^ m) S :=
  ⟨_, JetBoundOn.pow m hf.bound⟩

end Ring

section Prod

variable {ι : Type*} {s : Finset ι}
variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
variable {f : ι → E → R} {B : ι → ℝ}

theorem JetBoundAt.prod (h : ∀ i ∈ s, JetBoundAt k σ r (f i) x (B i)) :
    JetBoundAt k σ r (fun y => ∏ i ∈ s, f i y) x (∏ i ∈ s, B i) := by
  rw [← Finset.prod_fn, ← Finset.prod_attach s f, ← Finset.prod_attach s B]
  exact Finset.prod_hom_rel (r := fun g => JetBoundAt k σ r g x) jetAt_one
    (fun i _ _ => (h i i.prop).mul)

theorem JetBoundOn.prod (h : ∀ i ∈ s, JetBoundOn k σ r (f i) S (B i)) :
    JetBoundOn k σ r (fun y => ∏ i ∈ s, f i y) S (∏ i ∈ s, B i) :=
  fun x hx => .prod fun i hi => h i hi x hx

theorem BoundedContDiffOn.prod (h : ∀ i ∈ s, BoundedContDiffOn k (f i) S) :
    BoundedContDiffOn k (fun y => ∏ i ∈ s, f i y) S :=
  ⟨_, .prod (B := fun i => bcNorm k (f i) S) (fun i hi => (h i hi).bound)⟩

end Prod

section Multi

theorem JetBoundAt.isom (hf : JetBoundAt k σ r f x A) (L : F ≃ₗᵢ[ℝ] G) :
    JetBoundAt k σ r (fun y => L (f y)) x A :=
  hf.map_of_le_one _ L.toLinearIsometry.norm_toContinuousLinearMap_le

variable {n : ℕ} {f : E → F [×n]→L[ℝ] G} {g : Fin n → E → F} {B : Fin n → ℝ}

/-- Evaluate a multilinear-map-valued function on a tuple of vector-valued ones. -/
theorem JetBoundAt.multi (hf : JetBoundAt k σ r f x A) (hg : ∀ i, JetBoundAt k σ r (g i) x (B i)) :
    JetBoundAt k σ r (fun y => f y (fun i => g i y)) x (A * ∏ i, B i) := by
  induction n generalizing A with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine (hf.isom (continuousMultilinearCurryFin0 ℝ F G)).congr (Eventually.of_forall fun y => ?_)
    change f y _ = f y _
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← mul_assoc]
    have hu : JetBoundAt k σ r (fun y => (f y).curryLeft (g 0 y)) x (A * B 0) :=
      (hf.isom (continuousMultilinearCurryLeftEquiv ℝ (fun _ => F) G)).clm_apply (hg 0)
    exact (ih hu (fun i => hg i.succ)).congr (Eventually.of_forall fun y => by
      simp only [ContinuousMultilinearMap.curryLeft_apply]
      rw [← Fin.cons_self_tail (fun i => g i y)]
      rfl)

theorem JetBoundOn.multi (hf : JetBoundOn k σ r f S A) (hg : ∀ i, JetBoundOn k σ r (g i) S (B i)) :
    JetBoundOn k σ r (fun y => f y (fun i => g i y)) S (A * ∏ i, B i) :=
  fun x hx => (hf x hx).multi fun i => hg i x hx

theorem BoundedContDiffOn.multi (hf : BoundedContDiffOn k f S)
    (hg : ∀ i, BoundedContDiffOn k (g i) S) :
    BoundedContDiffOn k (fun y => f y (fun i => g i y)) S :=
  ⟨_, hf.bound.multi (B := fun i => bcNorm k (g i) S) fun i => (hg i).bound⟩

end Multi

/-! ## Differentiation -/

variable {m : ℕ}

theorem norm_iter_iter :
    ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ m f) x‖ = ‖iteratedFDeriv ℝ (i + m) f x‖ := by
  induction m generalizing i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, add_zero]
  | succ m ih =>
    let L : (E →L[ℝ] E [×m]→L[ℝ] F) ≃ₗᵢ[ℝ] E [×(m + 1)]→L[ℝ] F :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
    exact (L.norm_iteratedFDeriv_comp_left (fderiv ℝ (iteratedFDeriv ℝ m f)) x i).trans
      (by rw [norm_iteratedFDeriv_fderiv, ih, add_right_comm i 1 m, add_assoc])

private lemma jetNorm_iter_aux {C : ℝ}
    (h : ∀ i ≤ k, C * jetWeight σ s i ≤ jetWeight σ r (i + m)) :
    C * jetNorm k σ s (iteratedFDeriv ℝ m f) x ≤ jetNorm (k + m) σ r f x := by
  unfold jetNorm
  rw [Finset.mul_sum, add_right_comm k m, add_comm (k + 1) m, Finset.sum_range_add _ m (k + 1)]
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (jetWeight_nonneg ..) (norm_nonneg _)
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_iter_iter, add_comm m i, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range_succ_iff.mp hi)) (norm_nonneg _)

section SameRadius

theorem jetNorm_iter (hr : 0 < r) :
    jetNorm k σ r (iteratedFDeriv ℝ m f) x ≤
      (((k + m).factorial : ℝ) / k.factorial) ^ (max 1 σ) / r ^ m * jetNorm (k + m) σ r f x := by
  rw [← inv_mul_le_iff₀ (by positivity)]
  apply jetNorm_iter_aux
  intro i hi
  rw [jetWeight, jetWeight, max_eq_right hr.le, pow_add,
    Real.div_rpow (by positivity) (by positivity)]
  field_simp
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast fact_mon (m := m) hi

theorem jetNorm_fderiv (hr : 0 < r) :
    jetNorm k σ r (fderiv ℝ f) x ≤ (k + 1 : ℝ) ^ (max 1 σ) / r * jetNorm (k + 1) σ r f x := by
  simpa [jetNorm, norm_iter_iter, norm_iteratedFDeriv_fderiv, Nat.factorial_succ,
    mul_div_cancel_right₀ _ (by positivity : (k.factorial : ℝ) ≠ 0)]
    using jetNorm_iter (k := k) (m := 1) (σ := σ) (f := f) (x := x) hr

/-- Taking m derivatives at radius r; cost polynomial in k (for fixed m). -/
theorem JetBoundAt.iter (hf : JetBoundAt (k + m) σ r f x A) (hr : 0 < r) :
    JetBoundAt k σ r (iteratedFDeriv ℝ m f) x
      ((((k + m).factorial : ℝ) / k.factorial) ^ (max 1 σ) / r ^ m * A) :=
  ⟨hf.smooth.iteratedFDeriv_right (by simp),
   (jetNorm_iter hr).trans (mul_le_mul_of_nonneg_left hf.le (by positivity))⟩

theorem JetBoundOn.iter (hf : JetBoundOn (k + m) σ r f S A) (hr : 0 < r) :
    JetBoundOn k σ r (iteratedFDeriv ℝ m f) S
      ((((k + m).factorial : ℝ) / k.factorial) ^ (max 1 σ) / r ^ m * A) :=
  fun x hx => (hf x hx).iter hr

theorem BoundedContDiffOn.iter (hf : BoundedContDiffOn (k + m) f S) :
    BoundedContDiffOn k (iteratedFDeriv ℝ m f) S :=
  ⟨_, hf.bound.iter zero_lt_one⟩

theorem JetBoundAt.fderiv (hf : JetBoundAt (k + 1) σ r f x A) (hr : 0 < r) :
    JetBoundAt k σ r (fderiv ℝ f) x ((k + 1 : ℝ) ^ (max 1 σ) / r * A) :=
  ⟨hf.smooth.fderiv_right (by simp),
   (jetNorm_fderiv hr).trans (mul_le_mul_of_nonneg_left hf.le (by positivity))⟩

theorem JetBoundOn.fderiv (hf : JetBoundOn (k + 1) σ r f S A) (hr : 0 < r) :
    JetBoundOn k σ r (fderiv ℝ f) S ((k + 1 : ℝ) ^ (max 1 σ) / r * A) :=
  fun x hx => (hf x hx).fderiv hr

theorem BoundedContDiffOn.fderiv (hf : BoundedContDiffOn (k + 1) f S) :
    BoundedContDiffOn k (fderiv ℝ f) S :=
  ⟨_, hf.bound.fderiv zero_lt_one⟩

end SameRadius

section ShrinkRadius

variable {t : ℝ}

/-- Shift m derivatives by spending a fraction t of the Gevrey radius. -/
theorem jetWeight_shift (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    jetWeight σ (t ^ (max 1 σ) * r) m * jetWeight σ ((1 - t) ^ (max 1 σ) * r) i ≤
    jetWeight σ r (i + m) := by
  have ht'' := sub_nonneg.mpr ht'
  have h : (1 - t) ^ i * t ^ m * (↑(i + m).factorial : ℝ) ≤ i.factorial * m.factorial := by
    have h' : (1 - t) ^ i * t ^ (i + m - i) * ↑((i + m).choose i) ≤ ((1 - t) + t) ^ (i + m) := by
      rw [add_pow]
      exact Finset.single_le_sum (f := fun j => (1 - t) ^ j * t ^ (i + m - j) * ↑((i + m).choose j))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : i < i + m + 1))
    rw [Nat.cast_choose ℝ (Nat.le_add_right i m), Nat.add_sub_cancel_left, sub_add_cancel,
      one_pow, ← mul_div_assoc, div_le_one (by positivity)] at h'
    exact h'
  have h' := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ max 1 σ)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul ht'', ← Real.rpow_natCast_mul ht,
    mul_comm (i : ℝ), mul_comm (m : ℝ), Real.rpow_mul_natCast ht'', Real.rpow_mul_natCast ht] at h'
  unfold jetWeight
  rw [max_eq_right hr, max_eq_right (by positivity : 0 ≤ t ^ max 1 σ * r),
    max_eq_right (by positivity : 0 ≤ (1 - t) ^ max 1 σ * r), mul_pow, mul_pow, pow_add,
    div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left h' (mul_nonneg (pow_nonneg hr i) (pow_nonneg hr m)) using 1 <;>
    ring

theorem jetNorm_iter_shrink (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    jetWeight σ (t ^ max 1 σ * r) m *
      jetNorm k σ ((1 - t) ^ max 1 σ * r) (iteratedFDeriv ℝ m f) x ≤ jetNorm (k + m) σ r f x :=
  jetNorm_iter_aux fun _ _ => jetWeight_shift hr ht ht'

/-- Taking m derivatives at smaller radius; cost independent of k. -/
theorem JetBoundAt.iter_shrink (hf : JetBoundAt (k + m) σ r f x A)
    (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ 1) :
    JetBoundAt k σ ((1 - t) ^ max 1 σ * r) (iteratedFDeriv ℝ m f) x
      (A / jetWeight σ (t ^ max 1 σ * r) m) :=
  ⟨(hf.iter hr).smooth,
   (le_div_iff₀' (jetWeight_pos (by positivity))).mpr
     ((jetNorm_iter_shrink hr.le ht.le ht').trans hf.le)⟩

theorem JetBoundAt.fderiv_shrink (hf : JetBoundAt (k + 1) σ r f x A)
    (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ 1) :
    JetBoundAt k σ ((1 - t) ^ max 1 σ * r) (_root_.fderiv ℝ f) x (A / (t ^ max 1 σ * r)) := by
  refine ⟨(hf.fderiv hr).smooth, ?_⟩
  simpa [jetNorm, norm_iter_iter, norm_iteratedFDeriv_fderiv, max_eq_right
    (by positivity : 0 ≤ t ^ max 1 σ * r)] using (hf.iter_shrink hr ht ht').le

theorem JetBoundAt.fderiv_half (hf : JetBoundAt (k + 1) σ r f x A) (hr : 0 < r) (hσ : 1 ≤ σ) :
    JetBoundAt k σ (r / 2 ^ σ) (_root_.fderiv ℝ f) x (A / (r / 2 ^ σ)) := by
  have hd := hf.fderiv_shrink hr (t := 2⁻¹) (by norm_num) (by norm_num)
  rwa [max_eq_right hσ, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.inv_rpow zero_le_two,
    inv_mul_eq_div] at hd

theorem JetBoundAt.fderiv_quarter (hf : JetBoundAt (k + 1) 2 r f x A) (hr : 0 < r) :
    JetBoundAt k 2 (r / 4) (_root_.fderiv ℝ f) x (4 * A / r) := by
  have hd := hf.fderiv_half hr one_le_two
  rwa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
    show A / (r / 4) = 4 * A / r by ring] at hd

end ShrinkRadius

/-- Controlling positive-order terms by the first derivative. -/
theorem jetSeminorm_le_fderiv :
    jetSeminorm (k + 1) σ r f x ≤ max 0 r * jetNorm k σ r (fderiv ℝ f) x := by
  rw [jetSeminorm_eq_sum, jetNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_iteratedFDeriv_fderiv, ← mul_assoc]
  gcongr
  rw [jetWeight, jetWeight, pow_succ', ← mul_div_assoc]
  gcongr
  exact Nat.le_succ _

theorem jetNorm_fderiv_h (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) (hr : 0 < r) :
    jetNorm k σ r (fderiv ℝ f) x ≤ (k + 1 : ℝ) ^ (max 1 σ) / r * jetSeminorm (k + 1) σ r f x := by
  rw [← jetNorm_center hf, ← show fderiv ℝ (fun y => f y - f x) = fderiv ℝ f from
    funext fun _ => fderiv_sub_const _]
  exact jetNorm_fderiv hr

theorem JetBoundAt.of_fderiv (hf : JetBoundAt k σ r (_root_.fderiv ℝ f) x A)
    (hs : ContDiffAt ℝ (k + 1 : ℕ) f x) :
    JetBoundAt (k + 1) σ r f x (‖f x‖ + max 0 r * A) :=
  ⟨hs, by
    rw [jetNorm_eq]
    exact add_le_add le_rfl (jetSeminorm_le_fderiv.trans
      (mul_le_mul_of_nonneg_left hf.le (le_max_left ..)))⟩

theorem JetBoundAt.dir (hf : JetBoundAt (k + 1) σ r f x A) (hr : 0 < r) (v : E) :
    JetBoundAt k σ r (fun y => _root_.fderiv ℝ f y v) x (((k + 1 : ℝ) ^ (max 1 σ) / r * A) * ‖v‖) :=
  (hf.fderiv hr).clm_apply (.const v)

theorem BoundedContDiffOn.dir (hf : BoundedContDiffOn (k + 1) f S) (v : E) :
    BoundedContDiffOn k (fun y => _root_.fderiv ℝ f y v) S :=
  hf.fderiv.clm_apply (.const v)

end JetBounds

end

end OAI.Analysis.Calculus
