module

public import OAI.Analysis.Calculus.JetBounds.Basic
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Jet distances and limits

* Distance `djet`; `djet_iff` to study it by rebasing at zero
* `of_iter_limit`: locally uniform C^k convergence criterion
* Passing limits through `jet` and `djet`
* Uniform continuity of derivatives in terms of `djet`
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {k l i : ℕ} {σ τ r s A : ℝ}
variable {f : E → F} {S : Set E} {x : E}

/-! ## Distance -/

section

variable {g h : E → F} {y z : E}

/-- Distance between jets, with the same weights as `jet`. -/
def djet (k : ℕ) (σ r : ℝ) (f : E → F) (x : E) (g : E → F) (y : E) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    jetWeight σ r i * dist (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i g y)

variable (k σ r f x g y) in
theorem djet_nonneg : 0 ≤ djet k σ r f x g y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (jetWeight_nonneg ..) dist_nonneg

@[simp] theorem djet_self : djet k σ r f x f x = 0 := by simp [djet]

@[simp] theorem djet_zero : djet k σ r f x (fun _ => 0) y = jetNorm k σ r f x := by
  change djet k σ r f x 0 y = _
  simp [djet, jetNorm]

@[simp] theorem djet_zero_order : djet 0 σ r f x g y = dist (f x) (g y) := by
  simp only [djet, Nat.zero_add, Finset.sum_range_one, jetWeight_zero, one_mul,
    iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  exact LinearIsometryEquiv.dist_map ..

theorem djet_comm : djet k σ r f x g y = djet k σ r g y f x := by simp [djet, dist_comm]

theorem djet_triangle (g : E → F) (y : E) :
    djet k σ r f x h z ≤ djet k σ r f x g y + djet k σ r g y h z := by
  unfold djet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle ..) (jetWeight_nonneg ..)

theorem djet_le_add : djet k σ r f x g y ≤ jetNorm k σ r f x + jetNorm k σ r g y := by
  refine (djet_triangle (fun _ => 0) x).trans ?_
  rw [djet_zero, djet_comm, djet_zero]

theorem jetNorm_le_add : jetNorm k σ r f x ≤ djet k σ r f x g y + jetNorm k σ r g y := by
  rw [← djet_zero (y := x), ← djet_zero (f := g) (y := x)]
  exact djet_triangle g y

@[gcongr] theorem djet_mono (hk : l ≤ k) (hσ : τ ≤ σ) (hr : r ≤ s) :
    djet l σ r f x g y ≤ djet k τ s f x g y := by
  unfold djet
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hk))
    (fun _ _ _ => mul_nonneg (jetWeight_nonneg ..) dist_nonneg))
    (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (jetWeight_mono hσ hr) dist_nonneg)

theorem dist_le_djet : dist (f x) (g y) ≤ djet k σ r f x g y :=
  djet_zero_order.ge.trans (djet_mono (Nat.zero_le k) le_rfl le_rfl)

theorem term_le_djet (hi : i ≤ k) :
    jetWeight σ r i * dist (iteratedFDeriv ℝ i f x) (iteratedFDeriv ℝ i g y)
      ≤ djet k σ r f x g y :=
  Finset.single_le_sum
    (f := fun j => jetWeight σ r j * dist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j g y))
    (fun _ _ => mul_nonneg (jetWeight_nonneg ..) dist_nonneg)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem djet_shift (a b : E) :
    djet k σ r (fun z => f (a + z)) x (fun z => g (b + z)) y = djet k σ r f (a + x) g (b + y) := by
  simp only [djet, iteratedFDeriv_comp_add_left]

theorem djet_eq_sub (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    djet k σ r f x g x = jetNorm k σ r (fun z => f z - g z) x := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : (i : ℕ∞ω) ≤ k := Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hi)
  rw [fun_iteratedFDeriv_sub_apply (hf.of_le hik) (hg.of_le hik), dist_eq_norm]

theorem JetBoundAt.rebase (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun z => f (x + z)) 0 A :=
  (show JetBoundAt k σ r f (x + 0) A by simpa).shift

theorem contDiffAt_rebase (hf : ContDiffAt ℝ k f x) :
    ContDiffAt ℝ k (fun z => f (x + z)) 0 :=
  (contDiffAt_jetAt hf (σ := 1) (r := 1)).rebase.smooth

theorem djet_eq (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g y) :
    djet k σ r f x g y = jetNorm k σ r (fun z => f (x + z) - g (y + z)) 0 := by
  rw [← djet_eq_sub (contDiffAt_rebase hf) (contDiffAt_rebase hg), djet_shift, add_zero, add_zero]

theorem djet_iff (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g y) :
    djet k σ r f x g y ≤ A ↔ JetBoundAt k σ r (fun z => f (x + z) - g (y + z)) 0 A := by
  rw [djet_eq hf hg]
  exact ⟨fun h => ⟨(contDiffAt_rebase hf).sub (contDiffAt_rebase hg), h⟩, JetBoundAt.le⟩

end

/-! ## Towers -/

variable (E F i) in
abbrev iterPeel : (E [×(i + 1)]→L[ℝ] F) ≃ₗᵢ[ℝ] E →L[ℝ] E [×i]→L[ℝ] F :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F

variable (E F) in
abbrev iterBase : (E [×0]→L[ℝ] F) ≃ₗᵢ[ℝ] F :=
  continuousMultilinearCurryFin0 ℝ E F

theorem iterPeel_eq : iterPeel E F i (iteratedFDeriv ℝ (i + 1) f x) =
    fderiv ℝ (iteratedFDeriv ℝ i f) x :=
  (iterPeel E F i).apply_symm_apply _

theorem iterBase_eq : iterBase E F (iteratedFDeriv ℝ 0 f x) = f x :=
  (iterBase E F).apply_symm_apply _

theorem iterHasDeriv {n : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (hi : i < n) :
    HasFDerivAt (iteratedFDeriv ℝ i f) (iterPeel E F i (iteratedFDeriv ℝ (i + 1) f x)) x := by
  rw [iterPeel_eq]
  exact (hf.differentiableAt_iteratedFDeriv hi).hasFDerivAt

/-- Producing the iterated derivatives inductively on an open set. -/
theorem of_iter_tower {n : ℕ∞ω} (hn : n ≠ ω) (hS : IsOpen S)
    (g : ∀ i, E → E [×i]→L[ℝ] F)
    (h₀ : ∀ x ∈ S, iterBase E F (g 0 x) = f x)
    (hc : ∀ (i : ℕ), i ≤ n → ContinuousOn (g i) S)
    (hd : ∀ (i : ℕ), i < n → ∀ x ∈ S, HasFDerivAt (g i) (iterPeel E F i (g (i + 1) x)) x) :
    ContDiffOn ℝ n f S ∧ ∀ (i : ℕ), i ≤ n → EqOn (iteratedFDeriv ℝ i f) (g i) S := by
  lift n to ℕ∞ using hn
  have h : HasFTaylorSeriesUpToOn n f (fun x i => g i x) S :=
    ⟨h₀, fun i hi x hx => (hd i hi x hx).hasFDerivWithinAt, hc⟩
  refine ⟨h.contDiffOn, fun i hi x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hS hx]
  exact (h.eq_iteratedFDerivWithin_of_uniqueDiffOn hi hS.uniqueDiffOn hx).symm

/-! ## Limits -/

variable {ι : Type*} {p : Filter ι} {u : ι → E → F}

theorem tendsto_jetNorm {a : ι → E}
    (h : ∀ i ≤ k, Tendsto (fun n => iteratedFDeriv ℝ i (u n) (a n)) p
      (𝓝 (iteratedFDeriv ℝ i f x))) :
    Tendsto (fun n => jetNorm k σ r (u n) (a n)) p (𝓝 (jetNorm k σ r f x)) :=
  tendsto_finsetSum _ fun i hi => tendsto_const_nhds.mul
    (h i (Finset.mem_range_succ_iff.mp hi)).norm

/-- If derivatives up to `k` have locally uniform limits on the open set,
they are the derivatives of the limit, which is C^k. -/
theorem of_iter_limit [NeBot p] (hS : IsOpen S) (g : ∀ i, E → E [×i]→L[ℝ] F)
    (h₀ : ∀ x ∈ S, iterBase E F (g 0 x) = f x)
    (hu : ∀ᶠ n in p, JetBoundOn k σ r (u n) S A)
    (hl : ∀ i ≤ k,
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (u n)) (g i) p S) :
    JetBoundOn k σ r f S A ∧ ∀ i ≤ k, EqOn (iteratedFDeriv ℝ i f) (g i) S := by
  suffices ContDiffOn ℝ k f S ∧ ∀ (i : ℕ), (i : ℕ∞ω) ≤ k →
      EqOn (iteratedFDeriv ℝ i f) (g i) S by
    refine ⟨fun x hx => ⟨this.1.contDiffAt (hS.mem_nhds hx), ?_⟩,
      fun i hi => this.2 i (Nat.cast_le.mpr hi)⟩
    refine le_of_tendsto (tendsto_jetNorm ?_) (hu.mono fun _ h => (h x hx).le)
    exact fun i hi => this.2 i (Nat.cast_le.mpr hi) hx ▸ (hl i hi).tendsto_at hx
  refine of_iter_tower (by simp) hS g h₀ (fun i hi => ?_) (fun i hi x hx => ?_)
  · refine (hl i (Nat.cast_le.mp hi)).continuousOn (hu.frequently.mono ?_)
    exact fun _ h _ hx => ((h.smooth hx).continuousAt_iteratedFDeriv hi).continuousWithinAt
  · have h := (iterPeel E F i).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
      (hl (i + 1) (Nat.cast_lt.mp hi))
    have h' := tendstoLocallyUniformlyOn_iff_filter.mp h x hx
    rw [hS.nhdsWithin_eq hx] at h'
    refine hasFDerivAt_of_tendstoUniformlyOnFilter h' ?_
      (eventually_of_mem (hS.mem_nhds hx) fun _ hy =>
        (hl i (Nat.cast_le.mp hi.le)).tendsto_at hy)
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually (hS.mem_nhds hx)]
      with z hz hy
    exact iterHasDeriv (hz.smooth hy) hi

variable {g : E → F} {y : E} {a b : ι → E} {v : ι → E → F}

theorem tendsto_djet
    (hf : ∀ i ≤ k, Tendsto (fun n => iteratedFDeriv ℝ i (u n) (a n)) p
      (𝓝 (iteratedFDeriv ℝ i f x)))
    (hg : ∀ i ≤ k, Tendsto (fun n => iteratedFDeriv ℝ i (v n) (b n)) p
      (𝓝 (iteratedFDeriv ℝ i g y))) :
    Tendsto (fun n => djet k σ r (u n) (a n) (v n) (b n)) p (𝓝 (djet k σ r f x g y)) :=
  tendsto_finsetSum _ fun i hi => tendsto_const_nhds.mul
    ((hf i (Finset.mem_range_succ_iff.mp hi)).dist (hg i (Finset.mem_range_succ_iff.mp hi)))

theorem tendsto_djet_zero_iff (hr : 0 < r) :
    Tendsto (fun n => djet k σ r (u n) (a n) (v n) (b n)) p (𝓝 0) ↔
    ∀ i ≤ k, Tendsto (fun n => dist (iteratedFDeriv ℝ i (u n) (a n))
      (iteratedFDeriv ℝ i (v n) (b n))) p (𝓝 0) := by
  constructor
  · intro h i hi
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun _ => (le_div_iff₀' (jetWeight_pos (k := i) (σ := σ) hr)).mpr (term_le_djet hi))
      (by simpa using h.div_const (jetWeight σ r i))
  · intro h
    rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (k + 1), (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i hi => ?_
    simpa using (h i (Finset.mem_range_succ_iff.mp hi)).const_mul (jetWeight σ r i)

open scoped Uniformity in
theorem uc_iff_djet (hr : 0 < r) :
    (∀ i ≤ k, UniformContinuous (iteratedFDeriv ℝ i f)) ↔
    Tendsto (fun p => djet k σ r f p.1 f p.2) (𝓤 E) (𝓝 0) := by
  rw [tendsto_djet_zero_iff hr]
  exact forall_congr' fun _ => forall_congr' fun _ => tendsto_uniformity_iff_dist_tendsto_zero

end JetBounds

end

end OAI.Analysis.Calculus
