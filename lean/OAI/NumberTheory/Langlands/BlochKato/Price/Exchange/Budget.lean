module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Soft
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Sion

/-!
# Soft budgets and universal weights

Soft sum N at width d. A weight vector is `Valid a d` if multiplying by
it (then taking N at d) bounds N at larger width a+d above. Taking the
infimum over weights recovers N at larger width (variational formula).
By minimax there is even a single good weight across a d-convex set
within a given a+d soft bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Exchange
open scoped NNReal
open Set
variable {ι : Type} [Fintype ι]
variable {a d : ℝ≥0} {x y : ι → ℝ≥0}

@[expose] public section

def N (d : ℝ≥0) (x : ι → ℝ≥0) : ℝ≥0 :=
  ⟨softs d (fun i => (x i : ℝ)), softs_nonneg d (fun i => (x i).coe_nonneg)⟩

theorem coe_N (d) (x : ι → ℝ≥0) : (N d x : ℝ) = softs d (fun i => (x i : ℝ)) := rfl

/-- `mix d` on scalars. -/
def blend (d x y : ℝ≥0) : ℝ≥0 :=
  ⟨soft d x y, soft_nonneg d x.coe_nonneg y.coe_nonneg⟩

def mix (d : ℝ≥0) (x y : ι → ℝ≥0) : ι → ℝ≥0 :=
  fun i => blend d (x i) (y i)

theorem N_bound (d) (x : ι → ℝ≥0) (i) : x i ≤ N d x :=
  le_softs d.coe_nonneg (fun i => (x i).coe_nonneg) i

theorem N_mono (d) (h : x ≤ y) : N d x ≤ N d y :=
  softs_mono d.coe_nonneg (fun i => (x i).coe_nonneg) h

@[simp] theorem N_zero (d) : N d (0 : ι → ℝ≥0) = 0 :=
  NNReal.eq (softs_zero_fun d.coe_nonneg)

theorem N_smul (d r : ℝ≥0) (x : ι → ℝ≥0) : N d (r • x) = r * N d x :=
  NNReal.eq (softs_mul_left d.coe_nonneg r.coe_nonneg (fun i => (x i).coe_nonneg))

theorem N_max {r} : N 0 x ≤ r ↔ ∀ i, x i ≤ r :=
  softs_zero_le r.coe_nonneg

theorem blend_mono (d) {x x' y y' : ℝ≥0} (h : x ≤ x') (h' : y ≤ y') :
    blend d x y ≤ blend d x' y' :=
  soft_mono d.coe_nonneg x.coe_nonneg y.coe_nonneg h h'

theorem blend_max (x y) : blend 0 x y = max x y := by
  ext
  simp [blend, soft]
  rfl

theorem blend_mul (d x y z) : blend d (x * z) (y * z) = blend d x y * z :=
  NNReal.eq (soft_mul_right d.coe_nonneg z.coe_nonneg x.coe_nonneg y.coe_nonneg)

omit [Fintype ι] in
theorem mix_mul (d) (x y z : ι → ℝ≥0) :
    mix d x y * z = mix d (x * z) (y * z) :=
  funext fun _ => (blend_mul ..).symm

def Valid (a d : ℝ≥0) (k : ι → ℝ≥0) : Prop :=
  ∀ x, N (a + d) x ≤ N d (k * x)

end

private def pw (hd : 0 < d) : ℝ≥0 ≃o ℝ≥0 :=
  NNReal.orderIsoRpow (d : ℝ)⁻¹ (inv_pos.mpr hd)

private theorem pwr (hd : 0 < d) (x) : pw hd x = x ^ (d : ℝ)⁻¹ := rfl

private theorem pw_mul (hd : 0 < d) (x y) : pw hd (x * y) = pw hd x * pw hd y :=
  NNReal.mul_rpow ..

private theorem pw_N (hd : 0 < d) (x : ι → ℝ≥0) :
    pw hd (N d x) = ∑ i, pw hd (x i) := by
  ext
  simp only [pwr, NNReal.coe_sum, NNReal.coe_rpow, coe_N]
  exact softs_rpow (by positivity) (fun _ => by positivity)

private theorem pw_blend (hd : 0 < d) (x y) :
    pw hd (blend d x y) = pw hd x + pw hd y := by
  ext
  simp only [pwr, NNReal.coe_add, NNReal.coe_rpow]
  exact soft_rpow (by positivity) x.coe_nonneg y.coe_nonneg

public theorem N_mix (d) (x y : ι → ℝ≥0) :
    N d (mix d x y) = blend d (N d x) (N d y) := by
  rcases (zero_le : 0 ≤ d).eq_or_lt with rfl | hd
  · apply eq_of_forall_ge_iff
    intro z
    simp [N_max, blend_max, mix, forall_and]
  · apply (pw hd).injective
    simp [pw_blend, pw_N, mix, Finset.sum_add_distrib]

public theorem blend_cont (d) :
    Continuous (fun x : ℝ≥0 × ℝ≥0 => blend d x.1 x.2) := by
  rcases (zero_le : 0 ≤ d).eq_or_lt with rfl | hd
  · simp only [blend_max]
    exact continuous_fst.max continuous_snd
  apply Continuous.congr ((pw hd).symm.continuous.comp
    (((pw hd).continuous.comp continuous_fst).add
      ((pw hd).continuous.comp continuous_snd)))
  simp [← pw_blend]

private theorem N_cont (d) : Continuous (N d (ι := ι)) := by
  rcases (zero_le : 0 ≤ d).eq_or_lt with rfl | hd
  · rw [show N 0 = fun x : ι → ℝ≥0 => Finset.univ.sup x by
      exact funext fun _ => eq_of_forall_ge_iff (by simp [N_max])]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  apply Continuous.congr ((pw hd).symm.continuous.comp (continuous_finsetSum Finset.univ
    fun i _ => (pw hd).continuous.comp (continuous_apply (i : ι))))
  simp [← pw_N]

private theorem N_eq (hd : 0 < d) (x : ι → ℝ≥0) :
    N d x = (∑ i, x i ^ (d : ℝ)⁻¹) ^ (d : ℝ) := by
  simp_rw [← pwr hd, ← pw_N, pwr,
    NNReal.rpow_inv_rpow (show (d : ℝ) ≠ 0 from by positivity)]

private theorem N_holder (a d) (x y : ι → ℝ≥0) :
    N (a + d) (x * y) ≤ N a x * N d y := by
  rcases (zero_le : 0 ≤ a).eq_or_lt with rfl | ha
  · rw [zero_add, ← N_smul]
    exact N_mono d fun i => mul_le_mul_left (N_bound 0 x i) _
  rcases (zero_le : 0 ≤ d).eq_or_lt with rfl | hd
  · rw [add_zero, mul_comm, mul_comm (N _ _), ← N_smul]
    exact N_mono a fun i => mul_le_mul_left (N_bound 0 y i) _
  rw [N_eq (add_pos ha hd), N_eq ha, N_eq hd]
  simpa [one_div] using NNReal.Lr_le_Lp_mul_Lq Finset.univ x y
    (show Real.HolderTriple (a : ℝ)⁻¹ (d : ℝ)⁻¹ ((a + d : ℝ≥0) : ℝ)⁻¹ from
      ⟨by simp, by positivity, by positivity⟩)

private theorem N_prob (d) (p : ι → ℝ≥0) (h : ∑ i, p i ≤ 1) :
    N d (fun i => p i ^ (d : ℝ)) ≤ 1 := by
  rcases (zero_le : 0 ≤ d).eq_or_lt with rfl | hd
  · simp [N_max]
  rw [← (pw hd).le_iff_le, pw_N]
  simpa [pwr, NNReal.rpow_rpow_inv (show (d : ℝ) ≠ 0 by positivity)]

variable {D : ℝ≥0}
open Filter Topology

private theorem prob_cover (hd : 0 < d) (h : N d x < D) :
    ∃ p : ι → ℝ≥0, (∀ i, 0 < p i) ∧ (∑ i, p i ≤ 1) ∧
      ∀ i, x i ≤ D * p i ^ (d : ℝ) := by
  have pos : 0 < D := zero_le.trans_lt h
  have step : N d (D⁻¹ • x) < 1 := by
    simpa [N_smul, inv_mul_lt_iff₀ pos]
  let f (t : ℝ≥0) (i : ι) := pw hd ((D⁻¹ • x) i) + t
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), ∑ i, f t i < 1 := by
    have : Continuous fun t => ∑ i, f t i := by unfold f; fun_prop
    refine ((this.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds ?_)
    simpa [pw_N, f, pwr hd 1] using (pw hd).lt_iff_lt.mpr step
  obtain ⟨t, ht, ht'⟩ := (ev.and (eventually_mem_nhdsWithin)).exists
  refine ⟨f t, fun _ => add_pos_of_nonneg_of_pos zero_le ht', ht.le, ?_⟩
  intro i
  rw [← inv_mul_le_iff₀ pos, ← (pw hd).le_iff_le]
  simp [pwr, f, NNReal.rpow_rpow_inv (show (d : ℝ) ≠ 0 by positivity)]

public theorem weights (h : N (a + d) x < D) :
    ∃ k : ι → ℝ≥0, (∀ b, Valid a b k) ∧ N d (k * x) < D := by
  rcases (zero_le : 0 ≤ a).eq_or_lt with rfl | ha
  · exact ⟨1, fun _ _ => by simp, by simpa using h⟩
  obtain ⟨r, h₁, h₂⟩ := exists_between h
  obtain ⟨p, hp, hq, hx⟩ := prob_cover (add_pos_of_pos_of_nonneg ha zero_le) h₁
  let u : ι → ℝ≥0 := fun i => p i ^ (a : ℝ)
  have hp' (i) : 0 < u i := NNReal.rpow_pos (hp i)
  refine ⟨u⁻¹, fun b y => ?_, ?_⟩
  · calc N (a + b) y
        = N (a + b) (u * (u⁻¹ * y)) := by
          congr 1; funext i; exact (mul_inv_cancel_left₀ (hp' i).ne' (y i)).symm
      _ ≤ N a u * N b (u⁻¹ * y) := N_holder ..
      _ ≤ _ := mul_le_of_le_one_left zero_le (N_prob a p hq)
  · have : N d (r • (fun i => p i ^ (d : ℝ))) ≤ r := by
      rw [N_smul]; exact mul_le_of_le_one_right zero_le (N_prob d p hq)
    refine lt_of_le_of_lt (N_mono d ?_) (this.trans_lt h₂)
    intro i
    apply (inv_mul_le_iff₀ (hp' i)).mpr
    simpa only [NNReal.coe_add, NNReal.rpow_add_of_nonneg _ a.coe_nonneg d.coe_nonneg,
      Pi.smul_apply, smul_eq_mul, u, mul_left_comm r] using hx i

public theorem Valid.mono {k : ι → ℝ≥0} (hk : Valid a d k)
    {t} (h : d ≤ t) : Valid a t k := by
  obtain ⟨b, rfl⟩ := exists_add_of_le h
  rw [add_comm d]
  intro x
  by_contra! h'
  obtain ⟨u, hv, hu⟩ := weights h'
  have : N (a + (b + d)) x ≤ N d (u * (k * x)) := by
    rw [add_left_comm a, mul_left_comm u]
    exact (hv _ x).trans (hk _)
  exact hu.not_ge this

@[expose] public def NConvex (d : ℝ≥0) (X : Set (ι → ℝ≥0)) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X →
    ∀ r s : ℝ≥0, blend d r s = 1 → mix d (r • x) (s • y) ∈ X

private theorem valid_convex (a d) :
    NConvex d {k : ι → ℝ≥0 | Valid a d k} := by
  intro k hk l hl r s e x
  rw [mix_mul, smul_mul_assoc, smul_mul_assoc, N_mix, N_smul, N_smul]
  have := blend_mono d (mul_le_mul_right (hk x) r) (mul_le_mul_right (hl x) s)
  rwa [blend_mul, e, one_mul] at this

private theorem linear_minimax {X Y : Set (ι → ℝ)} (hne : X.Nonempty) (hk : IsCompact X)
    (hx : Convex ℝ X) (hy : Convex ℝ Y) (r : ℝ)
    (h : ∀ x ∈ X, ∃ y ∈ Y, ∑ i, x i * y i < r) :
    ∃ y ∈ Y, ∀ x ∈ X, ∑ i, x i * y i < r := by
  let f := fun x y : ι → ℝ => - ∑ i, x i * y i
  have cont (y : ι → ℝ) : Continuous (fun x => f x y) := by unfold f; fun_prop
  obtain ⟨s, hs, hfin, hcov⟩ := hk.elim_finite_subcover_image (b := Y) (c := fun y => {x | -r < f x y})
    (fun y _ => isOpen_lt continuous_const (cont y)) (by simpa [f, subset_def] using h)
  suffices ∃ y ∈ Y, ∀ x ∈ X, -r < f x y from by simpa [f]
  refine Sion.exists_lt_iInf_of_lt_iInf_of_finite hne hk
    (fun y _ => (cont y).continuousOn.lowerSemicontinuousOn)
    (fun y _ => ConvexOn.quasiconvexOn ⟨hx, ?_⟩) hy (fun x _ => ?_)
    (fun x _ => ConcaveOn.quasiconcaveOn ⟨hy, ?_⟩) hx hfin hs ?_
  · intros; simp [f, add_mul, Finset.mul_sum, mul_assoc, Finset.sum_add_distrib, add_comm]
  · have : Continuous (f x) := by unfold f; fun_prop
    exact this.continuousOn.upperSemicontinuousOn
  · intros; simp [f, mul_add, Finset.mul_sum, mul_left_comm, Finset.sum_add_distrib, add_comm]
  · simpa [subset_def] using hcov

private theorem nn_minimax {X Y : Set (ι → ℝ≥0)} (hne : X.Nonempty) (hk : IsCompact X)
    (hx : Convex ℝ≥0 X) (hy : Convex ℝ≥0 Y) (r : ℝ≥0)
    (h : ∀ x ∈ X, ∃ y ∈ Y, ∑ i, x i * y i < r) :
    ∃ y ∈ Y, ∀ x ∈ X, ∑ i, x i * y i < r := by
  let e := fun x : ι → ℝ≥0 => fun i => (x i : ℝ)
  have conv {Z} (hz : Convex ℝ≥0 Z) : Convex ℝ (e '' Z) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    refine ⟨_, hz hx hy (zero_le : 0 ≤ a) (zero_le : 0 ≤ b) (by exact_mod_cast hab), ?_⟩
    ext; simp [e]
  have H := linear_minimax (hne.image e) (hk.image (by unfold e; fun_prop))
    (conv hx) (conv hy) r
  revert h
  simpa [e, ← NNReal.coe_mul, ← NNReal.coe_sum] using H

private theorem minimax {X Y : Set (ι → ℝ≥0)} (hne : X.Nonempty) (hk : IsCompact X)
    (hx : NConvex d X) (hy : NConvex d Y)
    (h : ∀ x ∈ X, ∃ y ∈ Y, N d (y * x) < D) :
    ∃ y ∈ Y, ∀ x ∈ X, N d (y * x) < D := by
  rcases (zero_le : 0 ≤ d).eq_or_lt with rfl | hd
  · obtain ⟨x, hx', mx⟩ := hk.exists_isMaxOn hne (f := fun x => ∑ i, x i) (by fun_prop)
    obtain ⟨y, hy, b⟩ := h x hx'
    refine ⟨y, hy, fun z hz => lt_of_le_of_lt (N_mono 0 (fun i => mul_le_mul_right ?_ _)) b⟩
    have e := mx (hx hx' hz 1 1 (by simp [blend_max]))
    simp only [one_smul, mem_ofPred_eq, mix, blend_max] at e
    by_contra! hi
    exact e.not_gt (Finset.sum_lt_sum (by simp)
      ⟨i, Finset.mem_univ _, by simpa⟩)
  let p (x : ι → ℝ≥0) (i) := pw hd (x i)
  have conv {Z} (hz : NConvex d Z) : Convex ℝ≥0 (p '' Z) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r s _ _ e
    obtain ⟨r, rfl⟩ := (pw hd).surjective r
    obtain ⟨s, rfl⟩ := (pw hd).surjective s
    have E : blend d r s = 1 := (pw hd).injective (by simp [pw_blend, e, pwr hd 1])
    refine ⟨_, hz hx hy r s E, ?_⟩
    funext i
    simp [p, mix, pw_blend, pw_mul]
  have m := nn_minimax (hne.image p) (hk.image (continuous_pi
    fun i => (pw hd).continuous.comp (continuous_apply i)))
    (conv hx) (conv hy) (pw hd D)
  have eq (x y : ι → ℝ≥0) : ∑ i, p x i * p y i = pw hd (N d (y * x)) := by
    simp [p, pw_N, pw_mul, mul_comm]
  revert h
  simpa [eq] using m

variable {X : Set (ι → ℝ≥0)}

omit [Fintype ι] in
private theorem closed_convex (hx : NConvex d X) : NConvex d (closure X) := by
  intro x hx' y hy r s e
  refine map_mem_closure₂ (f := fun x y => mix d (r • x) (s • y)) ?_
    hx' hy (fun _ hx' _ hy => hx hx' hy _ _ e)
  exact continuous_pi fun i => (blend_cont d).comp (Continuous.prodMk
    (by fun_prop) (by fun_prop))

public theorem weights_set (hne : X.Nonempty) (hx : NConvex d X)
    (h : ∀ x ∈ X, N (a + d) x ≤ 1) (hD : 1 < D) :
    ∃ k, Valid a d k ∧ ∀ x ∈ X, N d (k * x) < D := by
  have h' : ∀ x ∈ closure X, N (a + d) x ≤ 1 :=
    fun _ hm => closure_minimal (t := {x | N (a + d) x ≤ 1})
      (by exact h) (isClosed_le (N_cont _) continuous_const) hm
  have hk : IsCompact (closure X) :=
    isCompact_Icc (a := 0) (b := 1) |>.of_isClosed_subset isClosed_closure
      (fun x hm => ⟨fun _ => zero_le, fun i => (N_bound _ _ i).trans (h' x hm)⟩)
  obtain ⟨k, v, b⟩ := minimax hne.closure hk (closed_convex hx)
    (valid_convex a d) (D := D) (by
      intro x hm
      obtain ⟨k, v, b⟩ := weights ((h' x hm).trans_lt hD)
      exact ⟨k, v d, b⟩)
  exact ⟨k, v, fun _ hm => b _ (subset_closure hm)⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Exchange
