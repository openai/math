module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Prod


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable {k l i : ℕ} {σ τ r s A : ℝ}
variable {f : E → F} {S : Set E} {x : E}

/-! ## Weights -/

variable (k σ r) in
theorem jetWeight_nonneg : 0 ≤ jetWeight σ r k := by unfold jetWeight; positivity

theorem jetWeight_pos (hr : 0 < r) : 0 < jetWeight σ r k := by unfold jetWeight; positivity

@[simp] theorem jetWeight_zero : jetWeight σ r 0 = 1 := by simp [jetWeight]

@[simp] theorem jetWeight_one : jetWeight σ r 1 = max 0 r := by simp [jetWeight]

@[gcongr] theorem jetWeight_mono (hσ : τ ≤ σ) (hr : r ≤ s) :
    jetWeight σ r k ≤ jetWeight τ s k := by
  unfold jetWeight
  have : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  gcongr

theorem jetWeight_mul {c : ℝ} (hc : 0 ≤ c) :
    jetWeight σ (c * r) k = c ^ k * jetWeight σ r k := by
  unfold jetWeight
  rw [show max 0 (c * r) = c * max 0 r by rw [mul_max_of_nonneg _ _ hc, mul_zero], mul_pow,
    mul_div_assoc]

/-! ## Elementary properties -/

variable (k σ r f x) in
theorem jetNorm_nonneg : 0 ≤ jetNorm k σ r f x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (jetWeight_nonneg ..) (norm_nonneg _)

@[simp] theorem jetNorm_zero_order : jetNorm 0 σ r f x = ‖f x‖ := by simp [jetNorm]

@[simp] theorem jetSeminorm_zero_order : jetSeminorm 0 σ r f x = 0 := by simp [jetSeminorm]

theorem jetSeminorm_eq_sum : jetSeminorm k σ r f x =
    ∑ i ∈ Finset.range k, jetWeight σ r (i + 1) * ‖iteratedFDeriv ℝ (i + 1) f x‖ := by
  unfold jetSeminorm jetNorm
  rw [Finset.sum_range_succ']
  simp

@[gcongr] theorem jetNorm_mono (hk : l ≤ k) (hσ : τ ≤ σ) (hr : r ≤ s) :
    jetNorm l σ r f x ≤ jetNorm k τ s f x := by
  unfold jetNorm
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hk))
    (fun _ _ _ => mul_nonneg (jetWeight_nonneg ..) (norm_nonneg _)))
    (Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (jetWeight_mono hσ hr) (norm_nonneg _))

@[gcongr] theorem jetSeminorm_mono (hk : l ≤ k) (hσ : τ ≤ σ) (hr : r ≤ s) :
    jetSeminorm l σ r f x ≤ jetSeminorm k τ s f x := by unfold jetSeminorm; gcongr

theorem norm_le_jetNorm : ‖f x‖ ≤ jetNorm k σ r f x :=
  jetNorm_zero_order.ge.trans (jetNorm_mono (Nat.zero_le k) le_rfl le_rfl)

theorem jetSeminorm_nonneg : 0 ≤ jetSeminorm k σ r f x := sub_nonneg.mpr norm_le_jetNorm

theorem jetSeminorm_le_jetNorm : jetSeminorm k σ r f x ≤ jetNorm k σ r f x :=
  sub_le_self _ (norm_nonneg _)

theorem jetNorm_eq : jetNorm k σ r f x = ‖f x‖ + jetSeminorm k σ r f x := by simp [jetSeminorm]

theorem jetNorm_succ : jetNorm (k + 1) σ r f x = jetNorm k σ r f x +
    jetWeight σ r (k + 1) * ‖iteratedFDeriv ℝ (k + 1) f x‖ := Finset.sum_range_succ _ _

theorem jetNorm_one : jetNorm 1 σ r f x = ‖f x‖ + (max 0 r) * ‖fderiv ℝ f x‖ := by
  rw [jetNorm_succ]
  simp

@[simp] theorem jetSeminorm_radius_zero : jetSeminorm k σ 0 f x = 0 := by
  simp [jetSeminorm_eq_sum, jetWeight]

@[simp] theorem jetNorm_radius_zero : jetNorm k σ 0 f x = ‖f x‖ := by rw [jetNorm_eq]; simp

theorem jetNorm_congr {g : E → F} (h : f =ᶠ[𝓝 x] g) : jetNorm k σ r f x = jetNorm k σ r g x :=
  Finset.sum_congr rfl fun _ _ => by rw [(h.iteratedFDeriv (𝕜 := ℝ) _).eq_of_nhds]

theorem jetSeminorm_congr {g : E → F} (h : f =ᶠ[𝓝 x] g) :
    jetSeminorm k σ r f x = jetSeminorm k σ r g x := by
  rw [jetSeminorm, jetSeminorm, jetNorm_congr h, h.eq_of_nhds]

theorem term_le_jetNorm (hi : i ≤ k) :
    jetWeight σ r i * ‖iteratedFDeriv ℝ i f x‖ ≤ jetNorm k σ r f x :=
  Finset.single_le_sum (f := fun j => jetWeight σ r j * ‖iteratedFDeriv ℝ j f x‖)
    (fun _ _ => mul_nonneg (jetWeight_nonneg ..) (norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-! ## Scaling -/

private theorem jetSeminorm_rescale {a C : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, i + 1 ≤ k → a ^ (i + 1) ≤ C) :
    jetSeminorm k σ (a * r) f x ≤ C * jetSeminorm k σ r f x := by
  rw [jetSeminorm_eq_sum, jetSeminorm_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [jetWeight_mul ha, mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.mp hi))
    (mul_nonneg (jetWeight_nonneg ..) (norm_nonneg _))

theorem jetSeminorm_scale {a : ℝ} (ha : 1 ≤ a) :
    jetSeminorm k σ (a * r) f x ≤ a ^ k * jetSeminorm k σ r f x :=
  jetSeminorm_rescale (zero_le_one.trans ha) (fun _ => pow_le_pow_right₀ ha)

theorem jetNorm_scale {a : ℝ} (ha : 1 ≤ a) :
    jetNorm k σ (a * r) f x ≤ a ^ k * jetNorm k σ r f x := by
  rw [jetNorm_eq, jetNorm_eq, mul_add]
  exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ha)) (jetSeminorm_scale ha)

theorem jetSeminorm_shrink {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    jetSeminorm k σ (a * r) f x ≤ a * jetSeminorm k σ r f x :=
  jetSeminorm_rescale ha (fun _ _ => pow_le_of_le_one ha ha' (by omega))

theorem jetSeminorm_shrink' (hs : 0 < s) (hr : s ≤ r) :
    jetSeminorm k σ s f x ≤ s / r * jetSeminorm k σ r f x :=
  have hr0 := hs.trans_le hr
  calc
    _ = jetSeminorm k σ (s / r * r) f x := by rw [div_mul_cancel₀ _ hr0.ne']
    _ ≤ _ := jetSeminorm_shrink (div_nonneg hs.le hr0.le) ((div_le_one hr0).mpr hr)

/-! ## The jet bound at a point -/

namespace JetBoundAt

variable {B : ℝ} {g : E → F}

theorem norm_le (h : JetBoundAt k σ r f x A) : ‖f x‖ ≤ A := norm_le_jetNorm.trans h.le

theorem nonneg (h : JetBoundAt k σ r f x A) : 0 ≤ A := (norm_nonneg _).trans h.norm_le

theorem hle (h : JetBoundAt k σ r f x A) :
    jetSeminorm k σ r f x ≤ A := jetSeminorm_le_jetNorm.trans h.le

theorem weaken (h : JetBoundAt k σ r f x A) (hA : A ≤ B) : JetBoundAt k σ r f x B :=
  ⟨h.smooth, h.le.trans hA⟩

theorem mono (h : JetBoundAt k σ r f x A) (hk : l ≤ k) (hσ : σ ≤ τ) (hr : s ≤ r) :
    JetBoundAt l τ s f x A :=
  ⟨h.smooth.of_le (by exact_mod_cast hk), (jetNorm_mono hk hσ hr).trans h.le⟩

theorem order (h : JetBoundAt k σ r f x A) (hk : l ≤ k) : JetBoundAt l σ r f x A :=
  h.mono hk le_rfl le_rfl

theorem shrink (h : JetBoundAt k σ r f x A) (hr : s ≤ r) : JetBoundAt k σ s f x A :=
  h.mono le_rfl le_rfl hr

theorem scale (h : JetBoundAt k σ r f x A) {a : ℝ} (ha : 1 ≤ a) :
    JetBoundAt k σ (a * r) f x (a ^ k * A) :=
  ⟨h.smooth, (jetNorm_scale ha).trans (mul_le_mul_of_nonneg_left h.le (by positivity))⟩

theorem congr (h : JetBoundAt k σ r f x A) (hg : g =ᶠ[𝓝 x] f) : JetBoundAt k σ r g x A :=
  ⟨h.smooth.congr_of_eventuallyEq hg, (jetNorm_congr hg).le.trans h.le⟩

theorem term (h : JetBoundAt k σ r f x A) (hi : i ≤ k) :
    jetWeight σ r i * ‖iteratedFDeriv ℝ i f x‖ ≤ A :=
  (term_le_jetNorm hi).trans h.le

theorem iter_le (h : JetBoundAt k σ r f x A) (hr : 0 < r) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ A * (i.factorial : ℝ) ^ max 1 σ / r ^ i := by
  have := h.term hi
  rw [jetWeight, max_eq_right hr.le, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm (r ^ i)] at this
  exact (le_div_iff₀ (by positivity)).mpr this

theorem fderiv_le (h : JetBoundAt k σ r f x A) (hr : 0 < r) (hk : 1 ≤ k) :
    ‖fderiv ℝ f x‖ ≤ A / r := by simpa using h.iter_le hr hk

theorem iter_unit (h : JetBoundAt k 1 1 f x A) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ A * i.factorial := by simpa using h.iter_le zero_lt_one hi

end JetBoundAt

/-- Homogeneous jet bound with a linear gain from going to a shorter length. -/
theorem JetBoundAt.taper (h : JetBoundAt k σ r f x A) (hs : 0 < s) (hr : s ≤ r) :
    jetSeminorm k σ s f x ≤ s / r * A :=
  (jetSeminorm_shrink' hs hr).trans
    (mul_le_mul_of_nonneg_left h.hle (div_nonneg hs.le (hs.le.trans hr)))

theorem JetBoundAt.tighten (h : JetBoundAt k σ r f x A) (hs : 0 < s) (hr : s ≤ r) :
    JetBoundAt k σ s f x (‖f x‖ + s / r * A) :=
  ⟨h.smooth, jetNorm_eq.trans_le (add_le_add le_rfl (h.taper hs hr))⟩

theorem contDiffAt_jetAt (hf : ContDiffAt ℝ k f x) :
    JetBoundAt k σ r f x (jetNorm k σ r f x) := ⟨hf, le_rfl⟩

/-! ## On a set -/

namespace JetBoundOn

variable {B : ℝ} {g : E → F} {s' : Set E}

theorem subset (h : JetBoundOn k σ r f S A) (hS : s' ⊆ S) : JetBoundOn k σ r f s' A :=
  fun x hx => h x (hS hx)

theorem weaken (h : JetBoundOn k σ r f S A) (hA : A ≤ B) : JetBoundOn k σ r f S B :=
  fun x hx => (h x hx).weaken hA

theorem mono (h : JetBoundOn k σ r f S A) (hk : l ≤ k) (hσ : σ ≤ τ) (hr : s ≤ r) :
    JetBoundOn l τ s f S A := fun x hx => (h x hx).mono hk hσ hr

theorem order (h : JetBoundOn k σ r f S A) (hk : l ≤ k) : JetBoundOn l σ r f S A :=
  h.mono hk le_rfl le_rfl

theorem shrink (h : JetBoundOn k σ r f S A) (hr : s ≤ r) : JetBoundOn k σ s f S A :=
  h.mono le_rfl le_rfl hr

theorem scale (h : JetBoundOn k σ r f S A) {a : ℝ} (ha : 1 ≤ a) :
    JetBoundOn k σ (a * r) f S (a ^ k * A) := fun x hx => (h x hx).scale ha

theorem smooth (h : JetBoundOn k σ r f S A) (hx : x ∈ S) : ContDiffAt ℝ k f x := (h x hx).smooth

theorem contDiffOn (h : JetBoundOn k σ r f S A) : ContDiffOn ℝ k f S :=
  fun _ hx => (h.smooth hx).contDiffWithinAt

theorem contDiff (h : JetBoundOn k σ r f univ A) : ContDiff ℝ k f :=
  contDiffOn_univ.mp h.contDiffOn

theorem everywhere (h : JetBoundOn k σ r f univ A) (x : E) : JetBoundAt k σ r f x A := h x trivial

theorem nonneg (h : JetBoundOn k σ r f S A) (hS : S.Nonempty) : 0 ≤ A :=
  hS.elim fun x hx => (h x hx).nonneg

theorem bddAbove (h : JetBoundOn k σ r f S A) : BddAbove (jetNorm k σ r f '' S) :=
  ⟨A, by rintro _ ⟨x, hx, rfl⟩; exact (h x hx).le⟩

theorem sup (h : JetBoundOn k σ r f S A) : JetBoundOn k σ r f S (jetSupNorm k σ r f S) :=
  fun _ hx => ⟨h.smooth hx, le_csSup h.bddAbove (mem_image_of_mem _ hx)⟩

theorem sup_le' (h : JetBoundOn k σ r f S A) (hA : 0 ≤ A) : jetSupNorm k σ r f S ≤ A :=
  Real.sSup_le (forall_mem_image.mpr fun x hx => (h x hx).le) hA

theorem sup_le (h : JetBoundOn k σ r f S A) (hS : S.Nonempty) : jetSupNorm k σ r f S ≤ A :=
  h.sup_le' (h.nonneg hS)

end JetBoundOn

variable (k σ r f S) in
theorem jetSupNorm_nonneg : 0 ≤ jetSupNorm k σ r f S :=
  Real.sSup_nonneg (forall_mem_image.mpr fun _ _ => jetNorm_nonneg ..)

/-! ## Lipschitz -/

variable {y : E}

theorem JetBoundOn.norm_sub_le (h : JetBoundOn k σ r f S A)
    (hr : 0 < r) (hk : 1 ≤ k) (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f x - f y‖ ≤ A / r * ‖x - y‖ :=
  hS.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((h z hz).order hk).smooth.differentiableAt (by decide))
    (fun z hz => (h z hz).fderiv_le hr hk) hy hx

theorem JetBoundOn.norm_sub_le_unit (h : JetBoundOn k σ 1 f S A)
    (hk : 1 ≤ k) (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f x - f y‖ ≤ A * ‖x - y‖ := by
  simpa using h.norm_sub_le zero_lt_one hk hS hx hy

/-! ## Bounding the derivatives one by one -/

theorem jetAt_of_terms (hf : ContDiffAt ℝ k f x) (C : ℕ → ℝ)
    (h : ∀ i ≤ k, jetWeight σ r i * ‖iteratedFDeriv ℝ i f x‖ ≤ C i) :
    JetBoundAt k σ r f x (∑ i ∈ Finset.range (k + 1), C i) :=
  ⟨hf, Finset.sum_le_sum fun i hi => h i (Finset.mem_range_succ_iff.mp hi)⟩

theorem jetAt_of_terms_half (hf : ContDiffAt ℝ k f x)
    (h : ∀ i ≤ k, jetWeight σ r i * ‖iteratedFDeriv ℝ i f x‖ ≤ (1 / 2) ^ i * A) :
    JetBoundAt k σ r f x (2 * A) := by
  have : 0 ≤ A := (norm_nonneg _).trans (by simpa using h 0 (Nat.zero_le k) : ‖f x‖ ≤ A)
  apply (jetAt_of_terms hf _ h).weaken
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) this

/-- Factorial growth gives a jet bound at radius 1/(2B). -/
theorem jetAt_of_growth (hf : ContDiffAt ℝ k f x) {B : ℝ}
    (hσ : 1 ≤ σ) (hr : 0 ≤ r) (hB : 0 ≤ B) (hrB : r * B ≤ 1 / 2)
    (h : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ A * B ^ i * (i.factorial : ℝ) ^ σ) :
    JetBoundAt k σ r f x (2 * A) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h 0 (Nat.zero_le k))
  apply jetAt_of_terms_half hf
  intro i hi
  refine (mul_le_mul_of_nonneg_left (h i hi) (jetWeight_nonneg ..)).trans ?_
  rw [jetWeight, max_eq_right hσ, max_eq_right hr, ← mul_assoc,
    mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  rw [mul_comm A, ← mul_assoc, ← mul_pow]
  gcongr

theorem jetAt_unit (hf : ContDiffAt ℝ k f x)
    (h : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ A) :
    JetBoundAt k 1 1 f x ((k + 1) * A) := by
  refine (jetAt_of_terms hf (fun _ => A) ?_).weaken (by simp)
  intro i hi
  refine le_trans ?_ (h i hi)
  apply mul_le_of_le_one_left (norm_nonneg _)
  simpa [jetWeight] using inv_le_one_of_one_le₀ (by exact_mod_cast i.factorial_pos :
    (1 : ℝ) ≤ i.factorial)

/-! ## Boundedness -/

theorem bcOn_iff :
    BoundedContDiffOn k f S ↔
    (∀ x ∈ S, ContDiffAt ℝ k f x) ∧
    ∀ i ≤ k, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  constructor
  · rintro ⟨A, h⟩
    exact ⟨fun _ hx => h.smooth hx, fun i hi => ⟨_, fun x hx => (h x hx).iter_unit hi⟩⟩
  · rintro ⟨hf, h⟩
    choose C hC using h
    let B i := if hi : i ≤ k then jetWeight 1 1 i * C i hi else 0
    refine ⟨_, fun x hx => jetAt_of_terms (hf x hx) B ?_⟩
    intro i hi
    simpa [B, hi] using mul_le_mul_of_nonneg_left (hC i hi x hx) (jetWeight_nonneg i 1 1)

theorem JetBoundOn.bcOn (h : JetBoundOn k σ r f S A) (hr : 0 < r) : BoundedContDiffOn k f S :=
  bcOn_iff.mpr ⟨fun _ => h.smooth, fun _ hi => ⟨_, fun x hx => (h x hx).iter_le hr hi⟩⟩

namespace BoundedContDiffOn

theorem bound (h : BoundedContDiffOn k f S) : JetBoundOn k 1 1 f S (bcNorm k f S) := h.choose_spec.sup

theorem smooth (h : BoundedContDiffOn k f S) (hx : x ∈ S) : ContDiffAt ℝ k f x := h.bound.smooth hx

theorem contDiffOn (h : BoundedContDiffOn k f S) : ContDiffOn ℝ k f S := h.bound.contDiffOn

theorem contDiff (h : BoundedContDiffOn k f univ) : ContDiff ℝ k f := h.bound.contDiff

theorem norm_le (h : BoundedContDiffOn k f S) (hx : x ∈ S) :
    ‖f x‖ ≤ bcNorm k f S := (h.bound x hx).norm_le

theorem everywhere (h : BoundedContDiffOn k f univ) (x : E) : JetBoundAt k 1 1 f x (bcNorm k f) :=
  h.bound.everywhere x

theorem order (h : BoundedContDiffOn k f S) (hk : l ≤ k) :
    BoundedContDiffOn l f S := ⟨_, h.bound.order hk⟩

theorem subset (h : BoundedContDiffOn k f S) {s' : Set E} (hs : s' ⊆ S) : BoundedContDiffOn k f s' :=
  ⟨_, h.bound.subset hs⟩

theorem bcNorm_mono (h : BoundedContDiffOn k f S) {s' : Set E} (hk : l ≤ k) (hs : s' ⊆ S) :
    bcNorm l f s' ≤ bcNorm k f S :=
  ((h.bound.order hk).subset hs).sup_le' (jetSupNorm_nonneg ..)

theorem jetOn (h : BoundedContDiffOn k f S) : JetBoundOn k σ r f S (jetSupNorm k σ r f S) := by
  have hm : JetBoundOn k (max 1 σ) r f S ((max 1 r) ^ k * bcNorm k f S) :=
    (h.bound.scale (le_max_left 1 r)).mono le_rfl (le_max_left ..) (by simp)
  refine JetBoundOn.sup (A := (max 1 r) ^ k * bcNorm k f S) fun x hx => ⟨h.smooth hx, ?_⟩
  simpa [jetNorm, jetWeight] using (hm x hx).le

end BoundedContDiffOn

/-! ## Compactness -/

theorem continuousAt_jetNorm_of_contDiffAt (hf : ContDiffAt ℝ k f x) :
    ContinuousAt (jetNorm k σ r f) x := by
  refine tendsto_finsetSum _ fun i hi => ?_
  exact continuousAt_const.mul
    (hf.continuousAt_iteratedFDeriv (Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hi))).norm

theorem continuousAt_jetSeminorm_of_contDiffAt (hf : ContDiffAt ℝ k f x) :
    ContinuousAt (jetSeminorm k σ r f) x :=
  (continuousAt_jetNorm_of_contDiffAt hf).sub hf.continuousAt.norm

theorem eventually_jetAt_of_contDiffAt (hf : ContDiffAt ℝ k f x)
    (h : jetNorm k σ r f x < A) :
    ∀ᶠ y in 𝓝 x, JetBoundAt k σ r f y A := by
  filter_upwards [hf.eventually
    (by simp), (continuousAt_jetNorm_of_contDiffAt hf).eventually (gt_mem_nhds h)]
    with y hy hy'
  exact ⟨hy, le_of_lt hy'⟩

theorem bcOn_of_compact (hS : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ k f x) : BoundedContDiffOn k f S := by
  have hc : ContinuousOn (jetNorm k 1 1 f) S :=
    fun x hx => (continuousAt_jetNorm_of_contDiffAt (hf x hx)).continuousWithinAt
  obtain ⟨A, hA⟩ := (hS.image_of_continuousOn hc).bddAbove
  exact ⟨A, fun x hx => ⟨hf x hx, hA (mem_image_of_mem _ hx)⟩⟩

/-! ## Constants; compact support -/

@[simp] theorem jetSeminorm_const (c : F) : jetSeminorm k σ r (fun _ => c) x = 0 := by
  simp [jetSeminorm_eq_sum, iteratedFDeriv_succ_const]

@[simp] theorem jetNorm_const (c : F) : jetNorm k σ r (fun _ => c) x = ‖c‖ := by rw [jetNorm_eq]; simp

theorem JetBoundAt.const (c : F) : JetBoundAt k σ r (fun _ => c) x ‖c‖ :=
  ⟨contDiffAt_const, (jetNorm_const c).le⟩

theorem JetBoundOn.const (c : F) : JetBoundOn k σ r (fun _ => c) S ‖c‖ := fun _ _ => .const c

theorem BoundedContDiffOn.const (c : F) : BoundedContDiffOn k (fun _ => c) S := ⟨_, .const c⟩

theorem JetBoundAt.zero : JetBoundAt k σ r (fun _ => (0 : F)) x 0 := by
  simpa using JetBoundAt.const (k := k) (σ := σ) (r := r) (x := x) (0 : F)

theorem JetBoundAt.zero_of_notMem (hx : x ∉ tsupport f) : JetBoundAt k σ r f x 0 :=
  JetBoundAt.zero.congr (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem JetBoundOn.global (h : JetBoundOn k σ r f S A) (hs : tsupport f ⊆ S) (hA : 0 ≤ A) :
    JetBoundOn k σ r f univ A := by
  intro x _
  by_cases hx : x ∈ tsupport f
  · exact h x (hs hx)
  · exact (JetBoundAt.zero_of_notMem hx).weaken hA

theorem contDiff_bc (hf : ContDiff ℝ k f) (hc : HasCompactSupport f) : BoundedContDiff k f :=
  ⟨_, (bcOn_of_compact hc (fun _ _ => hf.contDiffAt)).bound.global
    Subset.rfl (jetSupNorm_nonneg ..)⟩

end

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {k l i : ℕ} {σ τ r s A : ℝ}
variable {f : E → F} {S : Set E} {x : E}
variable {B : ℝ}

/-! ## Sums -/

section Add

variable {g : E → F}

@[simp] theorem jetNorm_neg : jetNorm k σ r (fun y => -f y) x = jetNorm k σ r f x := by
  change jetNorm k σ r (-f) x = _
  simp_rw [jetNorm, iteratedFDeriv_neg_apply, norm_neg]

@[simp] theorem jetSeminorm_neg : jetSeminorm k σ r
    (fun y => -f y) x = jetSeminorm k σ r f x := by simp [jetSeminorm]

theorem JetBoundAt.neg (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => -f y) x A :=
  ⟨hf.smooth.neg, jetNorm_neg.le.trans hf.le⟩

theorem JetBoundOn.neg (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => -f y) S A :=
  fun x hx => (hf x hx).neg

theorem BoundedContDiffOn.neg (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => -f y) S :=
  ⟨_, JetBoundOn.neg hf.bound⟩

theorem jetSeminorm_add (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jetSeminorm k σ r (fun y => f y + g y) x ≤ jetSeminorm k σ r f x + jetSeminorm k σ r g x := by
  simp_rw [jetSeminorm_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hin : ((i + 1 : ℕ) : ℕ∞ω) ≤ k := Nat.cast_le.mpr (Finset.mem_range.mp hi)
  rw [fun_iteratedFDeriv_add_apply (hf.of_le hin) (hg.of_le hin), ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (jetWeight_nonneg ..)

theorem jetNorm_add (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jetNorm k σ r (fun y => f y + g y) x ≤ jetNorm k σ r f x + jetNorm k σ r g x := by
  rw [jetNorm_eq, jetNorm_eq, jetNorm_eq, add_add_add_comm]
  exact add_le_add (norm_add_le ..) (jetSeminorm_add hf hg)

theorem JetBoundAt.add (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => f y + g y) x (A + B) :=
  ⟨hf.smooth.add hg.smooth, (jetNorm_add hf.smooth hg.smooth).trans (add_le_add hf.le hg.le)⟩

theorem JetBoundOn.add (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => f y + g y) S (A + B) :=
  fun x hx => (hf x hx).add (hg x hx)

theorem BoundedContDiffOn.add (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => f y + g y) S :=
  ⟨_, JetBoundOn.add hf.bound hg.bound⟩

theorem JetBoundAt.sub (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => f y - g y) x (A + B) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem JetBoundOn.sub (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => f y - g y) S (A + B) :=
  fun x hx => (hf x hx).sub (hg x hx)

theorem BoundedContDiffOn.sub (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => f y - g y) S :=
  ⟨_, JetBoundOn.sub hf.bound hg.bound⟩

theorem jetSeminorm_sub (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jetSeminorm k σ r (fun y => f y - g y) x ≤ jetSeminorm k σ r f x + jetSeminorm k σ r g x := by
  simpa [sub_eq_add_neg] using jetSeminorm_add (σ := σ) (r := r) hf hg.neg

theorem jetSeminorm_add_const (hf : ContDiffAt ℝ k f x) (c : F) :
    jetSeminorm k σ r (fun y => f y + c) x = jetSeminorm k σ r f x := by
  have hc : ContDiffAt ℝ k (fun _ => c) x := contDiffAt_const
  apply le_antisymm
  · simpa using jetSeminorm_add (σ := σ) (r := r) hf hc
  · simpa using jetSeminorm_sub (σ := σ) (r := r) (hf.add hc) hc

theorem jetSeminorm_sub_const (hf : ContDiffAt ℝ k f x) (c : F) :
    jetSeminorm k σ r (fun y => f y - c) x = jetSeminorm k σ r f x := by
  simp only [sub_eq_add_neg, jetSeminorm_add_const hf]

theorem jetSeminorm_const_sub (hf : ContDiffAt ℝ k f x) (c : F) :
    jetSeminorm k σ r (fun y => c - f y) x = jetSeminorm k σ r f x := by
  simp_rw [← neg_sub (f _) c]
  rw [jetSeminorm_neg, jetSeminorm_sub_const hf]

theorem jetNorm_center (hf : ContDiffAt ℝ k f x) :
    jetNorm k σ r (fun y => f y - f x) x =
      jetSeminorm k σ r f x := by rw [jetNorm_eq]; simp [jetSeminorm_sub_const hf]

/-- A jet bound for `f` minus its value uses only the positive-degree part. -/
theorem jetAt_center (hf : ContDiffAt ℝ k f x) :
    JetBoundAt k σ r (fun y => f y - f x) x (jetSeminorm k σ r f x) :=
  ⟨hf.sub contDiffAt_const, (jetNorm_center hf).le⟩

end Add

section Sum

variable {ι : Type*} {s : Finset ι} {f : ι → E → F} {B : ι → ℝ}

theorem JetBoundAt.sum (h : ∀ i ∈ s, JetBoundAt k σ r (f i) x (B i)) :
    JetBoundAt k σ r (fun y => ∑ i ∈ s, f i y) x (∑ i ∈ s, B i) := by
  rw [← Finset.sum_fn, ← Finset.sum_attach s f, ← Finset.sum_attach s B]
  exact Finset.sum_hom_rel (r := fun g => JetBoundAt k σ r g x) .zero
    (fun i _ _ => (h i i.prop).add)

theorem JetBoundOn.sum (h : ∀ i ∈ s, JetBoundOn k σ r (f i) S (B i)) :
    JetBoundOn k σ r (fun y => ∑ i ∈ s, f i y) S (∑ i ∈ s, B i) :=
  fun x hx => .sum fun i hi => h i hi x hx

theorem BoundedContDiffOn.sum (h : ∀ i ∈ s, BoundedContDiffOn k (f i) S) :
    BoundedContDiffOn k (fun y => ∑ i ∈ s, f i y) S :=
  ⟨_, .sum (B := fun i => bcNorm k (f i) S) (fun i hi => (h i hi).bound)⟩

end Sum

/-! ## Linear images -/

theorem jetSeminorm_map (L : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x) :
    jetSeminorm k σ r (fun y => L (f y)) x ≤ ‖L‖ * jetSeminorm k σ r f x := by
  simp_rw [jetSeminorm_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_left_comm ‖L‖]
  exact mul_le_mul_of_nonneg_left
    (L.norm_iteratedFDeriv_comp_left hf (Nat.cast_le.mpr (Finset.mem_range.mp hi)))
    (jetWeight_nonneg ..)

theorem jetNorm_map (L : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x) :
    jetNorm k σ r (fun y => L (f y)) x ≤ ‖L‖ * jetNorm k σ r f x := by
  rw [jetNorm_eq, jetNorm_eq, mul_add]
  exact add_le_add (L.le_opNorm _) (jetSeminorm_map L hf)

theorem JetBoundAt.map (L : F →L[ℝ] G) (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => L (f y)) x (‖L‖ * A) :=
  ⟨L.contDiff.comp_contDiffAt x hf.smooth,
   (jetNorm_map L hf.smooth).trans (mul_le_mul_of_nonneg_left hf.le (norm_nonneg _))⟩

theorem JetBoundOn.map (L : F →L[ℝ] G) (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => L (f y)) S (‖L‖ * A) :=
  fun x hx => JetBoundAt.map L (hf x hx)

theorem BoundedContDiffOn.map (L : F →L[ℝ] G) (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => L (f y)) S :=
  ⟨_, JetBoundOn.map L hf.bound⟩

theorem JetBoundAt.map_of_le_one (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (hf : JetBoundAt k σ r f x A) : JetBoundAt k σ r (fun y => L (f y)) x A :=
  (hf.map L).weaken (mul_le_of_le_one_left hf.nonneg hL)

section Prod
open ContinuousLinearMap

theorem JetBoundAt.fst {f : E → F × G} (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => (f y).1) x A :=
  hf.map_of_le_one (ContinuousLinearMap.fst ℝ F G) (ContinuousLinearMap.norm_fst_le ..)

theorem JetBoundOn.fst {f : E → F × G} (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => (f y).1) S A :=
  fun x hx => (hf x hx).fst

theorem BoundedContDiffOn.fst {f : E → F × G} (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => (f y).1) S :=
  ⟨_, JetBoundOn.fst hf.bound⟩

theorem JetBoundAt.snd {f : E → F × G} (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => (f y).2) x A :=
  hf.map_of_le_one (ContinuousLinearMap.snd ℝ F G) (ContinuousLinearMap.norm_snd_le ..)

theorem JetBoundOn.snd {f : E → F × G} (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => (f y).2) S A :=
  fun x hx => (hf x hx).snd

theorem BoundedContDiffOn.snd {f : E → F × G} (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => (f y).2) S :=
  ⟨_, JetBoundOn.snd hf.bound⟩

theorem JetBoundAt.prodMk {g : E → G} (hf : JetBoundAt k σ r f x A) (hg : JetBoundAt k σ r g x B) :
    JetBoundAt k σ r (fun y => (f y, g y)) x (A + B) := by
  simpa using (hf.map_of_le_one (inl ℝ F G) (norm_inl_le_one ..)).add
    (hg.map_of_le_one (inr ℝ F G) (norm_inr_le_one ..))

theorem JetBoundOn.prodMk {g : E → G} (hf : JetBoundOn k σ r f S A) (hg : JetBoundOn k σ r g S B) :
    JetBoundOn k σ r (fun y => (f y, g y)) S (A + B) :=
  fun x hx => (hf x hx).prodMk (hg x hx)

theorem BoundedContDiffOn.prodMk {g : E → G}
    (hf : BoundedContDiffOn k f S) (hg : BoundedContDiffOn k g S) :
    BoundedContDiffOn k (fun y => (f y, g y)) S :=
  ⟨_, JetBoundOn.prodMk hf.bound hg.bound⟩

theorem jetSeminorm_prodMk {g : E → G} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    jetSeminorm k σ r (fun y => (f y, g y)) x ≤ jetSeminorm k σ r f x + jetSeminorm k σ r g x := by
  rw [← jetNorm_center (hf.prodMk hg)]
  exact ((jetAt_center hf).prodMk (jetAt_center hg)).le

end Prod

section Scalar

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

theorem jetNorm_const_smul (c : 𝕜) (hf : ContDiffAt ℝ k f x) :
    jetNorm k σ r (fun y => c • f y) x = ‖c‖ * jetNorm k σ r f x := by
  unfold jetNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le
    (Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hi))), norm_smul, mul_left_comm]

theorem JetBoundAt.const_smul (c : 𝕜) (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => c • f y) x (‖c‖ * A) :=
  ⟨hf.smooth.const_smul c, (jetNorm_const_smul c hf.smooth).le.trans
    (mul_le_mul_of_nonneg_left hf.le (norm_nonneg _))⟩

theorem JetBoundOn.const_smul (c : 𝕜) (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => c • f y) S (‖c‖ * A) :=
  fun x hx => JetBoundAt.const_smul c (hf x hx)

theorem BoundedContDiffOn.const_smul (c : 𝕜) (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => c • f y) S :=
  ⟨_, JetBoundOn.const_smul c hf.bound⟩

theorem jetSeminorm_const_smul (c : 𝕜) (hf : ContDiffAt ℝ k f x) :
    jetSeminorm k σ r (fun y => c • f y) x = ‖c‖ * jetSeminorm k σ r f x := by
  rw [jetSeminorm, jetSeminorm, jetNorm_const_smul c hf, norm_smul, mul_sub]

end Scalar

theorem jetNorm_map_isometry (L : F →ₗᵢ[ℝ] G) (hf : ContDiffAt ℝ k f x) :
    jetNorm k σ r (fun y => L (f y)) x = jetNorm k σ r f x :=
  Finset.sum_congr rfl fun _ hi =>
    congrArg _ (L.norm_iteratedFDeriv_comp_left hf
      (Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hi)))

/-! ## Affine maps -/

section Affine

variable {a : E}

theorem jetNorm_shift : jetNorm k σ r (fun y => f (a + y)) x = jetNorm k σ r f (a + x) := by
  simp [jetNorm, iteratedFDeriv_comp_add_left]

theorem jetSeminorm_shift : jetSeminorm k σ r
    (fun y => f (a + y)) x = jetSeminorm k σ r f (a + x) := by
  simp [jetSeminorm, jetNorm_shift]

theorem JetBoundAt.shift (hf : JetBoundAt k σ r f (a + x) A) :
    JetBoundAt k σ r (fun y => f (a + y)) x A :=
  ⟨hf.smooth.comp x (contDiffAt_const.add contDiffAt_id), jetNorm_shift.le.trans hf.le⟩

theorem JetBoundOn.shift (a : E) (hf : JetBoundOn k σ r f univ A) :
    JetBoundOn k σ r (fun y => f (a + y)) univ A :=
  fun _ _ => (hf.everywhere _).shift

theorem BoundedContDiffOn.shift (a : E) (hf : BoundedContDiffOn k f univ) :
    BoundedContDiffOn k (fun y => f (a + y)) univ := ⟨_, hf.bound.shift a⟩

variable (L : G →L[ℝ] E) {z : G}

theorem iter_precomp (hf : ContDiffAt ℝ i f (L z)) :
    iteratedFDeriv ℝ i (fun y => f (L y)) z =
      (iteratedFDeriv ℝ i f (L z)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, ho, hz⟩ := mem_nhds_iff.mp (hf.eventually (by simp))
  have hp := ho.preimage L.continuous
  have hz' : z ∈ L ⁻¹' s := hz
  rw [← iteratedFDerivWithin_of_isOpen i hp hz', ← iteratedFDerivWithin_of_isOpen i ho hz]
  exact L.iteratedFDerivWithin_comp_right
    (fun x hx => (show ContDiffAt ℝ i f x from hs hx).contDiffWithinAt)
    ho.uniqueDiffOn hp.uniqueDiffOn hz le_rfl

theorem jetNorm_precomp (hf : ContDiffAt ℝ k f (L z)) :
    jetNorm k σ r (fun y => f (L y)) z ≤ jetNorm k σ (‖L‖ * r) f (L z) := by
  refine Finset.sum_le_sum fun i hi => ?_
  rw [iter_precomp L (hf.of_le (Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hi))),
    jetWeight_mul (norm_nonneg _), mul_comm (‖L‖ ^ i), mul_assoc, mul_comm (‖L‖ ^ i)]
  apply mul_le_mul_of_nonneg_left _ (jetWeight_nonneg ..)
  simpa using (iteratedFDeriv ℝ i f (L z)).norm_compContinuousLinearMap_le (fun _ => L)

theorem jetSeminorm_precomp (hf : ContDiffAt ℝ k f (L z)) :
    jetSeminorm k σ r (fun y => f (L y)) z ≤ jetSeminorm k σ (‖L‖ * r) f (L z) :=
  sub_le_sub (jetNorm_precomp L hf) le_rfl

theorem JetBoundAt.precomp (hf : JetBoundAt k σ s f (L z) A) (hs : ‖L‖ * r ≤ s) :
    JetBoundAt k σ r (fun y => f (L y)) z A :=
  ⟨hf.smooth.comp z L.contDiff.contDiffAt, (jetNorm_precomp L hf.smooth).trans (hf.shrink hs).le⟩

theorem JetBoundAt.clamp (hf : JetBoundAt k σ r f x A) : JetBoundAt k σ (max 0 r) f x A :=
  ⟨hf.smooth, by simpa [jetNorm, jetWeight] using hf.le⟩

theorem JetBoundAt.precomp_of_le {c : ℝ} (hf : JetBoundAt k σ s f (L z) A)
    (hL : ‖L‖ ≤ c) (hs : c * r ≤ s) :
    JetBoundAt k σ r (fun y => f (L y)) z A := by
  rcases le_total 0 r with hr | hr
  · exact hf.precomp L ((mul_le_mul_of_nonneg_right hL hr).trans hs)
  · exact hf.clamp.precomp L (le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hr))

theorem JetBoundAt.precomp_smul {c : ℝ} (hf : JetBoundAt k σ s f (c • x) A)
    (hc : 0 ≤ c) (hs : c * r ≤ s) :
    JetBoundAt k σ r (fun y => f (c • y)) x A := by
  refine hf.precomp_of_le (c • ContinuousLinearMap.id ℝ E) ?_ hs
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_right hc (ContinuousLinearMap.norm_id_le ..)

theorem JetBoundAt.pull (hf : JetBoundAt k σ s f (a + L z) A) (hs : ‖L‖ * r ≤ s) :
    JetBoundAt k σ r (fun y => f (a + L y)) z A := hf.shift.precomp L hs

theorem JetBoundOn.pull {T : Set G} (hf : JetBoundOn k σ s f S A) (hs : ‖L‖ * r ≤ s)
    (hst : MapsTo (fun y => a + L y) T S) :
    JetBoundOn k σ r (fun y => f (a + L y)) T A :=
  fun _ hx => (hf _ (hst hx)).pull L hs

theorem BoundedContDiffOn.pull {T : Set G} (hf : BoundedContDiffOn k f S)
    (hst : MapsTo (fun y => a + L y) T S) :
    BoundedContDiffOn k (fun y => f (a + L y)) T :=
  ⟨_, hf.jetOn.pull L le_rfl hst⟩

end Affine

section Id

variable (L : E →L[ℝ] F)

theorem jetSeminorm_clm_eq : jetSeminorm (k + 1) σ r L x = max 0 r * ‖L‖ := by
  induction k with
  | zero => simp [jetSeminorm, jetNorm_one]
  | succ k ih =>
    rw [← ih, jetSeminorm, jetNorm_succ]
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L by ext1; simp,
      iteratedFDeriv_succ_const]
    simp [jetSeminorm]

theorem jetSeminorm_clm : jetSeminorm k σ r L x ≤ max 0 r * ‖L‖ := by
  cases k with
  | zero => rw [jetSeminorm_zero_order]; positivity
  | succ _ => exact (jetSeminorm_clm_eq L).le

theorem JetBoundAt.clm : JetBoundAt k σ r L x (‖L x‖ + max 0 r * ‖L‖) :=
  ⟨L.contDiff.contDiffAt, by rw [jetNorm_eq]; gcongr; exact jetSeminorm_clm L⟩

theorem jetSeminorm_id : jetSeminorm k σ r (fun y => y) x ≤ max 0 r :=
  (jetSeminorm_clm (ContinuousLinearMap.id ℝ E)).trans
    (mul_le_of_le_one_right (le_max_left ..) (ContinuousLinearMap.norm_id_le ..))

theorem JetBoundAt.id : JetBoundAt k σ r (fun y => y) x (‖x‖ + max 0 r) :=
  ⟨contDiffAt_id, by rw [jetNorm_eq]; gcongr; exact jetSeminorm_id⟩

theorem jetSeminorm_id_le (hr : 0 ≤ r) : jetSeminorm k σ r (fun y => y) x ≤ r :=
  jetSeminorm_id.trans (max_eq_right hr).le

theorem JetBoundAt.smooth_of_displacement {f : E → E} (hf : JetBoundAt k σ r (fun y => f y - y) x A) :
    ContDiffAt ℝ k f x := by
  simpa using hf.smooth.add contDiffAt_id

theorem JetBoundAt.hle_of_displacement {f : E → E} (hf : JetBoundAt k σ r (fun y => f y - y) x A)
    (hr : 0 ≤ r) : jetSeminorm k σ r f x ≤ A + r := by
  simpa using (jetSeminorm_add hf.smooth contDiffAt_id).trans
    (add_le_add hf.hle (jetSeminorm_id_le hr))

end Id

/-! ## Finite tuples -/

section Pi

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, NormedSpace ℝ (H i)]

theorem JetBoundAt.proj {f : E → ∀ i, H i} (i : ι) (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => f y i) x A :=
  hf.map_of_le_one (ContinuousLinearMap.proj i) (by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact norm_le_pi_norm z i)

theorem JetBoundOn.proj {f : E → ∀ i, H i} (i : ι) (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => f y i) S A :=
  fun x hx => JetBoundAt.proj i (hf x hx)

theorem BoundedContDiffOn.proj {f : E → ∀ i, H i} (i : ι) (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => f y i) S :=
  ⟨_, JetBoundOn.proj i hf.bound⟩

variable {f : ∀ i, E → H i} {A : ι → ℝ}

theorem JetBoundAt.pi (hf : ∀ i, JetBoundAt k σ r (f i) x (A i)) :
    JetBoundAt k σ r (fun y i => f i y) x (∑ i, A i) := by
  classical
  have h : JetBoundAt k σ r (fun y => ∑ i, ContinuousLinearMap.single ℝ H i (f i y)) x (∑ i, A i) :=
    .sum fun i _ => (hf i).map_of_le_one _ (ContinuousLinearMap.norm_single_le_one ..)
  exact h.congr (.of_forall fun y => (Finset.univ_sum_single (fun i => f i y)).symm)

theorem JetBoundOn.pi (hf : ∀ i, JetBoundOn k σ r (f i) S (A i)) :
    JetBoundOn k σ r (fun y i => f i y) S (∑ i, A i) :=
  fun x hx => .pi fun i => hf i x hx

theorem BoundedContDiffOn.pi (hf : ∀ i, BoundedContDiffOn k (f i) S) :
    BoundedContDiffOn k (fun y i => f i y) S :=
  ⟨_, JetBoundOn.pi (A := fun i => bcNorm k (f i) S) (fun i => (hf i).bound)⟩

end Pi

/-! ## Slices -/

open ContinuousLinearMap

theorem JetBoundAt.pull_of_le_one (L : E →L[ℝ] F) {a : F} {f : F → G} {x : E}
    (hf : JetBoundAt k σ r f (a + L x) A) (hL : ‖L‖ ≤ 1) :
    JetBoundAt k σ r (fun z => f (a + L z)) x A :=
  hf.shift.precomp_of_le L hL (one_mul _).le

variable {f : E × F → G} {x : E} {y : F}

theorem JetBoundAt.slice_left (hf : JetBoundAt k σ r f (x, y) A) :
    JetBoundAt k σ r (fun z => f (z, y)) x A := by
  rw [show (x, y) = (0, y) + inl ℝ E F x by simp] at hf
  simpa using hf.pull_of_le_one (inl ℝ E F) (norm_inl_le_one ..)

theorem JetBoundAt.slice_right (hf : JetBoundAt k σ r f (x, y) A) :
    JetBoundAt k σ r (fun z => f (x, z)) y A := by
  rw [show (x, y) = (x, 0) + inr ℝ E F y by simp] at hf
  simpa using hf.pull_of_le_one (inr ℝ E F) (norm_inr_le_one ..)

end JetBounds

end

end OAI.Analysis.Calculus
