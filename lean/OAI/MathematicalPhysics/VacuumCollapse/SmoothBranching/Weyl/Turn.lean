module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Size
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bounds for words and the primitive-page action

`WOp.turn` acts on an L-th primitive by first applying Dv ^ L, then the word,
then taking a new primitive. The moments hypothesis on the original
primitive suffices with loss just the depth of the word.

We give quantitative estimates on the loss of Schwartz seminorms, also
in terms of the input of a word with sufficiently many moments (not just
in terms of a primitive bound). And we include support statements adapted
to the possible longitudinal nonlocality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology
open scoped SchwartzMap FastInstances Fast

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n] {M N k : ℕ}

/-! ### Primitive bound -/

private theorem halfline {f f' : ℝ → E} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hz : Tendsto f atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C / (1 + t) ^ 2) :
    ‖f 0‖ ≤ C := by
  have d (t) := (hf t).sub_const (f 0)
  have b t (ht : 0 ≤ t) :
      HasDerivAt (fun u => C - C / (1 + u)) (C / (1 + t) ^ 2) t := by
    simpa [neg_div] using ((hasDerivAt_const t C).div ((hasDerivAt_id' t).const_add 1) (by positivity)).const_sub C
  suffices ‖(0 : E) - f 0‖ ≤ C by simpa
  apply le_of_tendsto (hz.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun u _ => (d u).continuousAt.continuousWithinAt)
    (fun u _ => (d u).hasDerivWithinAt)
    (by simp)
    (fun u hu => (b u hu.1).continuousAt.continuousWithinAt)
    (fun u hu => (b u hu.1).hasDerivWithinAt)
    (fun u hu => h u hu.1)
    ⟨ht, le_rfl⟩).trans (sub_le_self _ (by positivity))

private theorem outward (i : Fin 3) (x : V 3) :
    ∃ s : ℝ, ‖s‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t →
      max ‖x‖ t ≤ ‖x + t • s • Pi.single i 1‖ := by
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, ‖s‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → |x i| + t = |x i + t * s| := by
    rcases le_total 0 (x i) with h | h
    · exact ⟨1, by simp, fun _ ht => by rw [abs_of_nonneg h, mul_one, abs_of_nonneg (add_nonneg h ht)]⟩
    · exact ⟨-1, by simp, fun _ ht => by
        rw [abs_of_nonpos h, mul_neg_one, abs_of_nonpos (add_nonpos h (neg_nonpos.mpr ht))]
        ring⟩
  refine ⟨s, hs, fun t ht => ?_⟩
  set y := x + t • s • Pi.single i 1
  have b : ‖x i‖ + t ≤ ‖y‖ := by
    simpa [y, h t ht] using norm_le_pi_norm y i
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun j => ?_)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans b)
  obtain rfl | ne := eq_or_ne j i
  · exact (le_add_of_nonneg_right ht).trans b
  · simpa [y, ne] using norm_le_pi_norm y j

private theorem ray_bound (f : 𝓢(V 3, E)) (i) (x) (w s C : ℝ)
    (hw : 0 ≤ w) (hs : ‖s‖ = 1) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 ≤ t →
      w * (1 + t) ^ 2 * ‖D1 i f (x + t • s • Pi.single i 1)‖ ≤ C) :
    w * ‖f x‖ ≤ C := by
  let v : V 3 := s • Pi.single i 1
  have hv : ‖v‖ = 1 := by unfold v; rw [norm_smul, hs, Pi.norm_single]; simp
  have ht : Tendsto (fun t : ℝ => w • f (x + t • v)) atTop (𝓝 0) := by
    simpa using (ray_zero f x hv).const_smul w
  suffices ‖w • f (x + (0 : ℝ) • v)‖ ≤ C by simpa [norm_smul, abs_of_nonneg hw]
  refine halfline (fun t => (ray_deriv f x i s t).const_smul w) ht hC fun t ht => ?_
  rw [le_div_iff₀ (by positivity), norm_smul, norm_smul, hs, one_mul,
    Real.norm_of_nonneg hw, mul_right_comm]
  exact h t ht

open SchwartzMap in
theorem D1_fderiv (i) (f : 𝓢(V 3, E)) :
    D1 i (fderivCLM ℝ _ _ f) = fderivCLM ℝ _ _ (D1 i f) := by
  ext x v
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (fderivCLM ℝ _ _ f).differentiableAt (x := x)
  rw [D1_apply, fderivCLM_apply, funext (D1_apply i f),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using! (f.contDiffAt (x := x) 2).isSymmSndFDerivAt (by simp) (Pi.single i 1) v

open SchwartzMap in
private theorem inv_bound (i) (l j : ℕ) (f : 𝓢(V 3, E))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (1 + ‖x‖) ^ (l + 2) * ‖iteratedFDeriv ℝ j (D1 i f) x‖ ≤ C) (x) :
    ‖x‖ ^ l * ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  induction j generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at *
    obtain ⟨s, hs, b⟩ := outward i x
    refine ray_bound f i x _ s C (by positivity) hs hC fun t ht => ?_
    obtain ⟨b1, b2⟩ := max_le_iff.mp (b t ht)
    apply le_trans _ (h (x + t • s • Pi.single i 1))
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [pow_add]
    gcongr
    exact b1.trans (le_add_of_nonneg_left zero_le_one)
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    apply ih (fderivCLM ℝ _ _ f)
    rw [D1_fderiv]
    simp_rw [← norm_iteratedFDeriv_fderiv] at h
    exact h

theorem size_le_D1 (k : ℕ) (i) (f : 𝓢(V 3, E)) :
    size k f ≤ 2 ^ (k + 2) * size (k + 2) (D1 i f) := by
  have h := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 2)) (size_nonneg (k + 2) (D1 i f))
  exact size_le h fun l hl j hj => inv_bound i l j f h
    (one_add_le_size (by omega) (by omega) _)

theorem size_le_Dv (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(V 3, E), size k f ≤ C * size (k + 2 * N) (Dv N f) := by
  induction N with
  | zero => exact ⟨1, zero_le_one, by simp⟩
  | succ N ih =>
    obtain ⟨C, hC, h⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc, add_comm N 1]
    refine ⟨_, mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 2 * N + 2)), fun f => ?_⟩
    rw [mul_assoc, Dv_add, Dv_one]
    exact (h f).trans (mul_le_mul_of_nonneg_left (size_le_D1 ..) hC)

theorem size_primitive (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(V 3, E), Mom N f →
      size k (primitive N f) ≤ C * size (k + 2 * N) f := by
  obtain ⟨C, hC, h⟩ := size_le_Dv (E := E) k N
  exact ⟨C, hC, fun f hf => by simpa only [hf.dv_primitive] using h (primitive N f)⟩

/-! ### Generator bounds -/

open SchwartzMap in
theorem size_post (k : ℕ) (L : E →L[ℝ] F) (f : 𝓢(V 3, E)) :
    size k (postcompCLM L f) ≤ ‖L‖ * size k f := by
  refine size_le (mul_nonneg (norm_nonneg _) (size_nonneg ..)) fun l hl j hj x => ?_
  change ‖x‖ ^ l * ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (f := ⇑f) f.smooth'.contDiffAt (mod_cast le_top)]
  refine le_trans (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) (by positivity)) ?_
  rw [mul_left_comm]
  gcongr
  exact le_size hl hj f x

theorem size_D1 (k : ℕ) (i) (f : 𝓢(V 3, E)) :
    size k (D1 i f) ≤ size (k + 1) f := by
  refine size_le (size_nonneg ..) fun l hl j hj x => ?_
  have h : ContDiffAt ℝ j (fderiv ℝ f) x :=
    ((SchwartzMap.fderivCLM ℝ _ _ f).smooth' |>.of_le (mod_cast le_top)).contDiffAt
  rw [funext (D1_apply i f)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_clm_apply_const h le_rfl) (by positivity))
  rw [Pi.norm_single, norm_one, one_mul, norm_iteratedFDeriv_fderiv]
  exact le_size (by omega) (by omega) f x

theorem size_X1 (k : ℕ) (i) (f : 𝓢(V 3, E)) :
    size k (X1 i f) ≤ 2 ^ k * size (k + 1) f := by
  let L : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun x => (norm_le_pi_norm x i).trans_eq (one_mul _).symm
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := f.smooth'
  refine size_le (mul_nonneg (by positivity) (size_nonneg ..)) fun l hl j hj x => ?_
  rw [funext (X1_apply i f)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le L.contDiff hd x
    (mod_cast le_top)) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (size_nonneg ..))
  have hsum : (2 : ℝ) ^ j = ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose j).symm
  rw [hsum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_assoc (↑(j.choose t) : ℝ), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases t with
  | zero =>
    rw [← mul_assoc, norm_iteratedFDeriv_zero]
    apply le_trans _ (le_size (i := l + 1) (j := j - 0) (by omega) (by omega) f x)
    rw [pow_succ]; gcongr
    exact norm_le_pi_norm x i
  | succ t =>
    rw [mul_left_comm]
    apply le_trans (mul_le_of_le_one_left (by positivity) _)
    · exact le_size (by omega) (by omega) f x
    · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
      cases t with
      | zero => rw [norm_iteratedFDeriv_zero]; exact hL
      | succ _ => simp [iteratedFDeriv_succ_const]

theorem size_Dp (k : ℕ) (u : Multi) (f : 𝓢(V 3, E)) :
    size k (Dp u f) ≤ size (k + u.size) f := by
  induction u using Multi.induction generalizing f with
  | zero => simp
  | step u i ih =>
    rw [Dp_add, Dp_unit, Multi.size_add, Multi.size_single, ← add_assoc]
    exact (ih _).trans (size_D1 ..)

theorem size_Dv (k N : ℕ) (f : 𝓢(V 3, E)) :
    size k (Dv N f) ≤ size (k + N) f := by simpa [Dv] using size_Dp k (Pi.single 0 N) f

theorem size_Xp (k : ℕ) (u : Multi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(V 3, E), size k (Xp u f) ≤ C * size (k + u.size) f := by
  induction u using Multi.induction with
  | zero => exact ⟨1, zero_le_one, by simp⟩
  | step u i ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨C * 2 ^ (k + u.size), mul_nonneg hC (by positivity), fun f => ?_⟩
    rw [Xp_add, Xp_unit, Multi.size_add, Multi.size_single, ← add_assoc, mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left (size_X1 ..) hC)

theorem Mono.shift_depth (r : Mono) :
    Multi.size r.p + (r.shift r.need).size + r.need = r.depth := by
  rw [add_assoc, depth]
  congr 1
  rw [Multi.size, Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => (r.d i).natAbs), add_right_comm]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp [shift, need]; omega
  · have := r.valid i.succ (Fin.succ_ne_zero _)
    simp [shift]; omega

theorem Mono.size_act (k) (r : Mono) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(V 3, E), Mom r.need f →
      size k (r.act f) ≤ C * size (k + 2 * r.depth) f := by
  obtain ⟨C, hC, h⟩ := size_Xp (E := E) k r.p
  obtain ⟨B, hB, b⟩ := size_primitive (E := E)
    (k + Multi.size r.p + (r.shift r.need).size) r.need
  refine ⟨C * B, mul_nonneg hC hB, fun f hf => ?_⟩
  rw [act_def, diff_def, mul_assoc]
  apply (h _).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (size_Dp ..).trans
  apply (b _ hf).trans
  exact mul_le_mul_of_nonneg_left (size_mono (by have := r.shift_depth; omega) f) hB

open scoped Matrix.Norms.Elementwise

theorem size_mat (k : ℕ) (A : Matrix m n ℝ) (f : Profile n) :
    size k (mat A f) ≤ Fintype.card n * ‖A‖ * size k f := by
  apply (size_post ..).trans
  apply mul_le_mul_of_nonneg_right _ (size_nonneg ..)
  refine (matrixCL A).opNorm_le_bound (by positivity) fun x =>
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (Fintype.card n : ℝ) * ‖A‖ * ‖x‖)).mpr fun i => ?_
  change ‖∑ j, A i j * x j‖ ≤ _
  rw [mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) (norm_le_pi_norm x j)
    (norm_nonneg _) (norm_nonneg _)

theorem size_sum {ι : Type*} (k) (s : Finset ι) (f : ι → 𝓢(E, F)) :
    size k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (map_add_le_add ..).trans (add_le_add le_rfl ih)

variable (m n) in
theorem WOp.size_act (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WOp m n) (f), W.depth ≤ N → Mom W.depth f →
      size k (W.act f) ≤ C * ‖W‖ * size (k + 2 * N) f := by
  choose c hc h using Mono.size_act (E := n → ℝ) k
  let d := (Fintype.card n : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨∑ r ∈ Mono.box N, d * c r, Finset.sum_nonneg (fun _ _ => mul_nonneg hd (hc _)),
    fun W f hw hf => ?_⟩
  rw [act_eq_sum_box _ _ hw, Finset.sum_mul, Finset.sum_mul]
  refine (size_sum ..).trans (Finset.sum_le_sum fun r hr => (size_mat ..).trans ?_)
  have hd' : 0 ≤ d * ‖W.coeff r‖ := mul_nonneg hd (norm_nonneg _)
  by_cases hz : W.coeff r = 0
  · simp [hz]
    exact mul_nonneg (mul_nonneg (mul_nonneg hd (hc _)) (norm_nonneg _)) (size_nonneg ..)
  apply (mul_le_mul_of_nonneg_left (h r f (hf.mono (r.need_depth.trans (le_depth hz)))) hd').trans
  rw [← _root_.mul_assoc, mul_right_comm d]
  have := hc r
  refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_coeff_le ..) (mul_nonneg hd this))
    (size_mono (by have := Mono.mem_box.mp hr; omega) f)
    (size_nonneg ..) (mul_nonneg (mul_nonneg hd this) (norm_nonneg _))

/-! ### Support -/

open Function

/-- Longitudinally ray-convex enough to contain the support of primitives
of profiles supported here. -/
def Thick (K : Set (V 3)) : Prop :=
  ∀ x : V 3, x ∉ K → ∃ s : ℝ, ‖s‖ = 1 ∧
    ∀ t : ℝ, 0 ≤ t → x + t • s • Pi.single 0 1 ∉ K

namespace Thick

variable {K K' : Set (V 3)} {f : 𝓢(V 3, E)}

theorem inter (h : Thick K) (h' : Thick K') : Thick (K ∩ K') := by
  intro x hx
  by_cases h1 : x ∈ K
  · obtain ⟨s, hs, b⟩ := h' x (fun a => hx ⟨h1, a⟩)
    exact ⟨s, hs, fun t ht a => b t ht a.2⟩
  · obtain ⟨s, hs, b⟩ := h x h1
    exact ⟨s, hs, fun t ht a => b t ht a.1⟩

theorem angular (P : Set (V 2)) : Thick {x | (fun i : Fin 2 => x i.succ) ∈ P} := by
  intro x hx
  refine ⟨1, by simp, ?_⟩
  intro t ht
  simpa using hx

theorem vertical (R : ℝ) : Thick {x | |x 0| ≤ R} := by
  intro x hx
  simp only [Set.mem_ofPred_eq, not_le, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at *
  rcases lt_abs.mp hx with a | b
  · exact ⟨1, by simp, fun t ht => lt_abs.mpr (.inl (by linarith))⟩
  · exact ⟨-1, by simp, fun t ht => lt_abs.mpr (.inr (by linarith))⟩

theorem norm (R : ℝ) : Thick {x | ‖x‖ ≤ R} := by
  intro x hx
  obtain ⟨s, hs, b⟩ := outward 0 x
  exact ⟨s, hs, fun t ht a => hx ((max_le_iff.mp (b t ht)).1.trans a)⟩

theorem of_d1 (h : Thick K) (hf : support (D1 0 f) ⊆ K) : support f ⊆ K := by
  intro x hx
  by_contra hn
  obtain ⟨s, hs, b⟩ := h x hn
  have bz (t : ℝ) (ht : 0 ≤ t) :
      D1 0 f (x + t • s • Pi.single 0 1) = 0 := by
    by_contra he
    exact b t ht (hf he)
  apply hx
  simpa using ray_bound f 0 x 1 s 0 zero_le_one hs le_rfl (fun t ht => by simp [bz t ht])

theorem of_dv (h : Thick K) (hf : support (Dv N f) ⊆ K) : support f ⊆ K := by
  induction N with
  | zero => simpa using hf
  | succ N ih =>
    rw [add_comm N 1, Dv_add, Dv_one] at hf
    exact ih (h.of_d1 hf)

end Thick

variable {K : Set (V 3)}

theorem tsupport_D1_subset (i) (f : 𝓢(V 3, E)) : tsupport (D1 i f) ⊆ tsupport f :=
  SchwartzMap.tsupport_lineDerivOp_subset _ f

theorem tsupport_Dp_subset (u : Multi) (f : 𝓢(V 3, E)) : tsupport (Dp u f) ⊆ tsupport f := by
  induction u using Multi.induction with
  | zero => simp
  | step u i ih =>
    rw [add_comm, Dp_add, Dp_unit]
    exact (tsupport_D1_subset ..).trans ih

theorem support_Dp (hc : IsClosed K) (u : Multi) {f : 𝓢(V 3, E)} (hf : support f ⊆ K) :
    support (Dp u f) ⊆ K := fun _ hx =>
  closure_minimal hf hc (tsupport_Dp_subset u f (subset_closure hx))

theorem tsupport_Dv_subset (N) (f : 𝓢(V 3, E)) : tsupport (Dv N f) ⊆ tsupport f :=
  tsupport_Dp_subset _ _

theorem support_Dv (hc : IsClosed K) (N) {f : 𝓢(V 3, E)} (hf : support f ⊆ K) :
    support (Dv N f) ⊆ K := support_Dp hc _ hf

theorem Mono.support_act_Dv {r : Mono} (hc : IsClosed K) {f : 𝓢(V 3, E)}
    (hr : r.need ≤ N) (hf : support f ⊆ K) : support (r.act (Dv N f)) ⊆ K := by
  rw [act_Dv hr, support_subset_iff']
  intro x hx
  rw [Xp_apply, support_subset_iff'.mp (support_Dp hc _ hf) x hx, smul_zero]

theorem Mono.support_act {r : Mono} (hc : IsClosed K) (h : Thick K) {f : 𝓢(V 3, E)}
    (hr : Mom r.need f) (hf : support f ⊆ K) : support (r.act f) ⊆ K := by
  obtain ⟨p, rfl⟩ := hr
  exact support_act_Dv hc le_rfl (h.of_dv hf)

theorem WOp.support_act_Dv (hc : IsClosed K) {W : WOp m n}
    (hw : W.depth ≤ N) {f : Profile n} (hf : Function.support f ⊆ K) :
    Function.support (W.act (Dv N f)) ⊆ K := by
  rw [act_eq_sum, support_subset_iff']
  intro x hx
  rw [sum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hn := r.need_depth.trans ((le_depth (mem_support.mp hr)).trans hw)
  rw [mat_apply, support_subset_iff'.mp (Mono.support_act_Dv hc hn hf) x hx, Matrix.mulVec_zero]

theorem WOp.tsupport_act_Dv_subset {W : WOp m n} (hw : W.depth ≤ N) (f) :
    tsupport (W.act (Dv N f)) ⊆ tsupport f :=
  closure_minimal (support_act_Dv isClosed_closure hw subset_closure) isClosed_closure

theorem WOp.support_act (hc : IsClosed K) (h : Thick K) {W : WOp m n} {f : Profile n}
    (hw : Mom W.depth f) (hf : Function.support f ⊆ K) :
    Function.support (W.act f) ⊆ K := by
  obtain ⟨p, rfl⟩ := hw
  exact support_act_Dv hc le_rfl (h.of_dv hf)

/-! ### Passing through primitives -/

namespace WOp

/-- Action at primitive level `L`. On inputs with `W.depth` moments, commutes
with taking the waveform `Dv L`. -/
def turn (W : WOp m n) (L : ℕ) : Profile n →ₗ[ℝ] Profile m :=
  (primitive L).comp (W.act.comp (Dv L).toLinearMap)

variable (W U : WOp m n) (L : ℕ)

theorem turn_def (f) : W.turn L f = primitive L (W.act (Dv L f)) := rfl

@[simp] theorem turn_zero : (0 : WOp m n).turn L = 0 := by simp [turn]

@[simp] theorem turn_add : (W + U).turn L = W.turn L + U.turn L := by
  ext f : 1; simp [turn_def]

@[simp] theorem turn_smul (c : ℝ) : (c • W).turn L = c • W.turn L := by
  ext f : 1; simp [turn_def]

def turnₗ (L : ℕ) : WOp m n →ₗ[ℝ] Profile n →ₗ[ℝ] Profile m where
  toFun W := W.turn L
  map_add' _ _ := turn_add ..
  map_smul' _ _ := turn_smul ..

@[simp] theorem turnₗ_apply : turnₗ L W = W.turn L := rfl

@[simp] theorem turn_sub : (W - U).turn L = W.turn L - U.turn L := map_sub (turnₗ L) ..

@[simp] theorem turn_neg : (-W).turn L = -W.turn L := map_neg (turnₗ L) _

@[simp] theorem turn_sum {ι : Type*} (s : Finset ι) (w : ι → WOp m n) :
    (∑ i ∈ s, w i).turn L = ∑ i ∈ s, (w i).turn L := map_sum (turnₗ L) w s

@[simp] theorem zero_turn : W.turn 0 = W.act := by ext f : 1; simp [turn_def]

@[simp] theorem turn_one [DecidableEq n] (f : Profile n) :
    (1 : WOp n n).turn L f = f := by simp [turn_def]

@[simp] theorem turn_C (A : Matrix m n ℝ) (f) :
    (C A).turn L f = mat A f := by
  rw [turn_def, act_C]
  have : mat A (Dv L f) = Dv L (mat A f) := (Dp_post ..).symm
  rw [this, primitive_Dv]

variable {f : Profile n}

theorem mom_turn (h : Mom (W.depth + N) f) : Mom N (W.turn L f) :=
  (W.mom_act ((h.dv L).mono (by omega))).prim

theorem Dv_turn (h : Mom W.depth f) : Dv L (W.turn L f) = W.act (Dv L f) :=
  (W.mom_act ((h.dv L).mono (by omega))).dv_primitive

theorem support_turn (hc : IsClosed K) (h : Thick K) (hw : Mom W.depth f)
    (hf : Function.support f ⊆ K) : Function.support (W.turn L f) ⊆ K :=
  h.of_dv (N := L) <| by
    rw [Dv_turn W L hw]
    exact support_act hc h ((hw.dv L).mono (by omega)) (support_Dv hc _ hf)

theorem turn_mul (V : WOp l m) (h : Mom (V.depth + W.depth) f) :
    (V * W).turn L f = V.turn L (W.turn L f) := by
  rw [turn_def, turn_def V, Dv_turn _ _ (h.mono (by omega)), act_mul ((h.dv L).mono (by omega))]

theorem turn_dilate (a) (h : Mom W.depth f) :
    W.turn L (dilate a f) = dilate a ((W.scale a).turn L f) := by
  apply Dv_injective L
  rw [Dv_turn _ _ (h.dilate a), Dv_dilate, Dv_dilate,
    Dv_turn _ _ (by simpa using h), map_smul, act_dilate _ _ ((h.dv L).mono (by omega))]

theorem turn_Dv (N) (h : Mom W.depth f) :
    W.turn L (Dv N f) = Dv N (W.turn (L + N) f) := by
  apply Dv_injective L
  rw [Dv_turn _ _ ((h.dv N).mono (by omega)), ← Dv_add, ← Dv_add, Dv_turn _ _ h]

variable (m n) in
theorem size_turn (k N L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WOp m n) (f), W.depth ≤ N → Mom W.depth f →
      size k (W.turn L f) ≤ C * ‖W‖ * size (k + 2 * N + 3 * L) f := by
  obtain ⟨A, hA, a⟩ := size_act m n (k + 2 * L) N
  obtain ⟨B, hB, b⟩ := size_le_Dv (E := m → ℝ) k L
  refine ⟨B * A, mul_nonneg hB hA, fun W f hw hf => (b _).trans ?_⟩
  rw [Dv_turn _ _ hf, _root_.mul_assoc B, _root_.mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  apply (a _ _ hw ((hf.dv L).mono (by omega))).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (norm_nonneg _))
  exact (size_Dv ..).trans (size_mono (by omega) f)

/-! ### Evaluating a varying word (on a fixed page) -/

open scoped ContDiff FastInstances.Elementwise

section

variable {j : ℕ∞ω} {x : E} {w : E → WOp m n} {v : E → V 3}

private theorem eval_cd (A : WOp m n →ₗ[ℝ] Profile m)
    (hw : ContDiffAt ℝ j w x) (hv : ContDiffAt ℝ j v x)
    (hn : ∀ᶠ z in 𝓝 x, (w z).depth ≤ N) (hj : j ≤ ∞) :
    ContDiffAt ℝ j (fun z => A (w z) (v z)) x := by
  let B := WOp.box m n N
  let b := Module.finBasis ℝ B
  let p := boxProj (m := m) (n := n) N
  let L i := (b.coord i).toContinuousLinearMap.comp p
  have h (i) := (((A (b i)).smooth ⊤).of_le hj).contDiffAt.comp x hv
  have hs : ContDiffAt ℝ j (fun z => ∑ i, L i (w z) • A (b i) (v z)) x :=
    ContDiffAt.sum fun i _ => ((L i).contDiff.contDiffAt.comp x hw).smul (h i)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  conv_lhs => rw [← boxProj_eq hz, ← b.sum_repr (p (w z))]
  rw [Submodule.coe_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, map_smul]
  rfl

theorem act_cd (f : Profile n)
    (hw : ContDiffAt ℝ j w x) (hv : ContDiffAt ℝ j v x)
    (hn : ∀ᶠ z in 𝓝 x, (w z).depth ≤ N) (hj : j ≤ ∞) :
    ContDiffAt ℝ j (fun z => (w z).act f (v z)) x :=
  by simpa only [LinearMap.flip_apply, actₗ_apply] using eval_cd (actₗ.flip f) hw hv hn hj

theorem turn_cd (f : Profile n)
    (hw : ContDiffAt ℝ j w x) (hv : ContDiffAt ℝ j v x)
    (hn : ∀ᶠ z in 𝓝 x, (w z).depth ≤ N) (hj : j ≤ ∞) :
    ContDiffAt ℝ j (fun z => (w z).turn L f (v z)) x :=
  eval_cd ((turnₗ L).flip f) hw hv hn hj

end

theorem act_deriv (f : Profile n) (x)
    {w : ℝ → WOp m n} {w'} {t : ℝ} (hw : HasDerivAt w w' t)
    (hn : ∀ᶠ z in 𝓝 t, (w z).depth ≤ N) :
    HasDerivAt (fun z => (w z).act f x) (w'.act f x) t := by
  let A : WOp m n →ₗ[ℝ] (m → ℝ) :=
    { toFun := fun u => u.act f x
      map_add' := fun _ _ => by rw [act_add]; rfl
      map_smul' := fun _ _ => by rw [act_smul]; rfl }
  change HasDerivAt _ (A w') _
  rw [← boxL_eq A (depth_of_hasDerivAt hn hw)]
  exact ((boxL N A).hasFDerivAt.comp_hasDerivAt t hw).congr_of_eventuallyEq
    (hn.mono fun _ hz => (boxL_eq A hz).symm)

end WOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
