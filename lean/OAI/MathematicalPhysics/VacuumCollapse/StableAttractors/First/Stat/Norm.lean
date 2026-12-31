module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Matrix
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Elementary inequalities for matrix and vector norms

Our matrices are function-valued (input label first):
useful for frequent reindexing, rearranging tensor legs, etc.
The basic rules here are short to prove directly.

`rss`: root sum squares. `hs`: Frobenius norm.
`act`: action on a vector. `op`: operator norm.
`thenM`: composition in forward order.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

-- Local: avoid frequent attempts to prove index sets empty (expensive searches).

attribute [-simp] Finset.univ_eq_empty

open scoped ComplexConjugate

section rss

variable {ι κ E F : Type*} [Fintype ι] [Fintype κ]

theorem rss_nonneg [Norm E] (x : ι → E) : 0 ≤ rss x := Real.sqrt_nonneg _

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

theorem rss_sq (x : ι → E) : rss x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rss_le {x : ι → E} {r : ℝ} (hr : 0 ≤ r)
    (h : ∑ i, ‖x i‖ ^ 2 ≤ r ^ 2) : rss x ≤ r :=
  (Real.sqrt_le_iff.mpr ⟨hr, h⟩)

theorem rss_mono {x : ι → E} {y : ι → F} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : rss x ≤ rss y :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) _

theorem rss_eq_norm (x : ι → E) : rss x = ‖WithLp.toLp 2 x‖ :=
  (PiLp.norm_eq_of_L2 _).symm

theorem continuous_rss : Continuous (rss : (ι → E) → ℝ) := by
  simp_rw [show rss = (fun x : ι → E => ‖WithLp.toLp 2 x‖) from funext rss_eq_norm]
  exact (PiLp.continuous_toLp _ _).norm

@[simp] theorem rss_zero : rss (0 : ι → E) = 0 := by simp [rss]

theorem le_rss (x : ι → E) (i : ι) : ‖x i‖ ≤ rss x :=
  Real.le_sqrt_of_sq_le <| Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem rss_add (x y : ι → E) : rss (x + y) ≤ rss x + rss y := by
  simp_rw [rss_eq_norm]
  exact norm_add_le _ _

theorem rss_smul {K : Type*} [NormedField K] [NormedSpace K E] (c : K) (x : ι → E) :
    rss (fun i => c • x i) = ‖c‖ * rss x := by
  simp_rw [rss_eq_norm]
  exact norm_smul c _

theorem rss_mul {K : Type*} [NormedField K] (c : K) (x : ι → K) :
    rss (fun i => c * x i) = ‖c‖ * rss x := by simpa only [smul_eq_mul] using rss_smul c x

theorem rss_mul_right {K : Type*} [NormedField K] (x : ι → K) (c : K) :
    rss (fun i => x i * c) = rss x * ‖c‖ := by simp only [mul_comm _ c, rss_mul]; exact mul_comm ..

@[simp] theorem rss_norm (x : ι → E) : rss (fun i => ‖x i‖) = rss x := by simp [rss]

@[simp] theorem rss_conj (x : ι → ℂ) : rss (fun i => conj (x i)) = rss x := by simp [rss]

theorem rss_le_mul {x : ι → E} (y : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖x i‖ ≤ c * ‖y i‖) : rss x ≤ c * rss y := by
  calc
    _ ≤ rss (fun i => c * ‖y i‖) := rss_mono fun i => (h i).trans (le_abs_self _)
    _ = _ := by rw [rss_mul, rss_norm, Real.norm_of_nonneg hc]

theorem rss_reindex (x : κ → E) (e : ι ≃ κ) : rss (fun i => x (e i)) = rss x :=
  congrArg Real.sqrt (e.sum_comp (fun i => ‖x i‖ ^ 2))

theorem rss_restrict (x : κ → E) {f : ι → κ} (hf : Function.Injective f) :
    rss (fun i => x (f i)) ≤ rss x :=
  Real.sqrt_le_sqrt <| by
    simpa only [Finset.sum_map] using! (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => ‖x i‖ ^ 2) (Finset.subset_univ (Finset.univ.map (⟨f, hf⟩ : ι ↪ κ)))
      (fun _ _ _ => sq_nonneg _))

theorem rss_const (x : E) : rss (fun _ : ι => x) = √(Fintype.card ι) * ‖x‖ := by
  simp [rss, Real.sqrt_mul (Nat.cast_nonneg _)]

theorem rss_le_const {x : ι → E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖x i‖ ≤ c) : rss x ≤ √(Fintype.card ι) * c := by
  simpa only [rss_const, Real.norm_of_nonneg hc] using
    rss_mono (fun i => (h i).trans (show c ≤ ‖c‖ from le_abs_self c))

@[simp] theorem rss_unique [Unique ι] (x : ι → E) : rss x = ‖x default‖ := by simp [rss]

theorem rss_single [DecidableEq ι] (i : ι) (x : E) :
    rss (fun j => if i = j then x else 0) = ‖x‖ := by simp [rss, apply_ite]

theorem rss_sumType (x : ι → E) (y : κ → E) :
    rss (Sum.elim x y) ^ 2 = rss x ^ 2 + rss y ^ 2 := by
  simp only [rss_sq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem rss_prod (x : ι × κ → E) :
    rss x = rss (fun i => rss (fun j => x (i, j))) := by
  unfold rss
  simp only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type]

theorem rss_comm (x : ι → κ → E) :
    rss (fun i => rss (fun j => x i j)) = rss (fun j => rss (fun i => x i j)) := by
  simpa only [rss_prod, Equiv.prodComm_apply, Prod.swap_prod_mk] using
    rss_reindex (fun p => x p.2 p.1) (Equiv.prodComm ι κ)

theorem rss_sum {σ : Type*} (s : Finset σ) (x : σ → ι → E) :
    rss (fun i => ∑ a ∈ s, x a i) ≤ ∑ a ∈ s, rss (x a) := by
  rw [← Finset.sum_fn]
  simp only [rss_eq_norm, WithLp.toLp_sum]
  exact norm_sum_le _ _

theorem sum_norm_mul_le (x : ι → E) (y : ι → F) :
    ∑ i, ‖x i‖ * ‖y i‖ ≤ rss x * rss y :=
  Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem norm_sum_mul_le {K : Type*} [NormedField K] (x y : ι → K) :
    ‖∑ i, x i * y i‖ ≤ rss x * rss y := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact sum_norm_mul_le x y

theorem rss_le_dual {x : ι → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, ‖∑ i, x i * y i‖ ≤ c * rss y) : rss x ≤ c := by
  rcases (rss_nonneg x).eq_or_lt with h0 | hp
  · exact h0 ▸ hc
  apply le_of_mul_le_mul_right _ hp
  rw [← sq]
  specialize h (fun i => conj (x i))
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, ← rss_sq,
    Complex.norm_real, Real.norm_eq_abs, rss_conj] at h
  exact (le_abs_self _).trans h

end rss

section matrix

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

theorem hs_nonneg (m : A → B → ℂ) : 0 ≤ hs m := rss_nonneg _

theorem hs_swap (m : A → B → ℂ) : hs (fun b a => m a b) = hs m := (rss_comm m).symm

theorem rss_act_le_hs (m : A → B → ℂ) (x : A → ℂ) : rss (act m x) ≤ hs m * rss x := by
  rw [← hs_swap m, mul_comm]
  refine rss_le_mul (fun b => rss (fun a => m a b)) (rss_nonneg _) fun b => ?_
  rw [Real.norm_of_nonneg (rss_nonneg _)]
  exact norm_sum_mul_le _ _

theorem op_le {m : A → B → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, rss (act m x) ≤ c * rss x) : op m ≤ c := by
  unfold op
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, h⟩

theorem op_le_hs (m : A → B → ℂ) : op m ≤ hs m :=
  op_le (hs_nonneg _) (rss_act_le_hs m)

theorem op_nonneg (m : A → B → ℂ) : 0 ≤ op m := by
  unfold op
  exact le_csInf ⟨hs m, hs_nonneg _, rss_act_le_hs m⟩ fun _ h => h.1

theorem rss_act (m : A → B → ℂ) (x : A → ℂ) : rss (act m x) ≤ op m * rss x := by
  rcases (rss_nonneg x).eq_or_lt with h | h
  · exact (rss_act_le_hs m x).trans (by simp only [← h, mul_zero, le_refl])
  rw [← div_le_iff₀ h]
  unfold op
  refine le_csInf ⟨hs m, hs_nonneg _, rss_act_le_hs m⟩ ?_
  exact fun c hc => (div_le_iff₀ h).mpr (hc.2 _)

theorem rss_act_of {m : A → B → ℂ} {c : ℝ} (h : op m ≤ c) (x : A → ℂ) :
    rss (act m x) ≤ c * rss x :=
  (rss_act m x).trans (mul_le_mul_of_nonneg_right h (rss_nonneg _))

theorem op_le_ball {m : A → B → ℂ} {c : ℝ}
    (h : ∀ x, rss x ≤ 1 → rss (act m x) ≤ c) : op m ≤ c := by
  have hc : 0 ≤ c := (rss_nonneg _).trans (h 0 (by simp))
  refine op_le hc fun x => ?_
  rcases (rss_nonneg x).eq_or_lt with hz | hp
  · exact (rss_act _ _).trans (by simp [← hz])
  let z : ℂ := (rss x : ℂ)⁻¹
  have hn : ‖z‖ = (rss x)⁻¹ := by rw [norm_inv, Complex.norm_of_nonneg hp.le]
  have he : act m (fun i => z * x i) = fun j => z * act m x j := by
    funext j
    simp only [act, mul_assoc, Finset.mul_sum]
  specialize h (fun i => z * x i) (by rw [rss_mul, hn, inv_mul_cancel₀ hp.ne'])
  rwa [he, rss_mul, hn, inv_mul_le_iff₀ hp, mul_comm] at h

theorem op_swap_le (m : A → B → ℂ) : op (fun b a => m a b) ≤ op m := by
  refine op_le (op_nonneg _) fun x =>
    rss_le_dual (mul_nonneg (op_nonneg _) (rss_nonneg _)) fun y => ?_
  have e : (∑ a, act (fun b a => m a b) x a * y a) = ∑ b, x b * act m y b := by
    simp only [act, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm (m _ _)]
  rw [e, mul_comm (op m), mul_assoc]
  exact (norm_sum_mul_le x _).trans (mul_le_mul_of_nonneg_left (rss_act _ _) (rss_nonneg _))

theorem op_swap (m : A → B → ℂ) : op (fun b a => m a b) = op m :=
  (op_swap_le _).antisymm (op_swap_le (fun b a => m a b))

theorem op_add (m n : A → B → ℂ) : op (m + n) ≤ op m + op n := by
  refine op_le (add_nonneg (op_nonneg _) (op_nonneg _)) fun x => ?_
  rw [add_mul]
  have : act (m + n) x = act m x + act n x := by
    funext b
    simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [this]
  exact (rss_add _ _).trans (add_le_add (rss_act _ _) (rss_act _ _))

theorem op_smul_le (z : ℂ) (m : A → B → ℂ) :
    op (z • m) ≤ ‖z‖ * op m := by
  refine op_le (mul_nonneg (norm_nonneg _) (op_nonneg _)) fun x => ?_
  have : act (z • m) x = fun b => z * act m x b := by
    funext b
    simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm z]
  rw [this, rss_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rss_act _ _) (norm_nonneg _)

@[simp] theorem op_zero : op (0 : A → B → ℂ) = 0 := by
  exact (op_nonneg _).antisymm' (by simpa using op_smul_le 0 (0 : A → B → ℂ))

theorem op_smul (z : ℂ) (m : A → B → ℂ) :
    op (z • m) = ‖z‖ * op m := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine (op_smul_le _ _).antisymm ?_
  have h := op_smul_le z⁻¹ (z • m)
  rw [inv_smul_smul₀ hz, norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hz)).mp h

omit [Fintype C] in
theorem act_thenM (m : A → B → ℂ) (n : B → C → ℂ) (x : A → ℂ) :
    act (thenM m n) x = act n (act m x) := by
  funext c
  simp only [act, thenM, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem op_thenM (m : A → B → ℂ) (n : B → C → ℂ) :
    op (thenM m n) ≤ op m * op n := by
  refine op_le (mul_nonneg (op_nonneg _) (op_nonneg _)) fun x => ?_
  rw [act_thenM, mul_comm (op m), mul_assoc]
  exact (rss_act _ _).trans (mul_le_mul_of_nonneg_left (rss_act _ _) (op_nonneg _))

theorem hs_thenM_left (m : A → B → ℂ) (n : B → C → ℂ) :
    hs (thenM m n) ≤ hs m * op n := by
  rw [mul_comm]
  refine rss_le_mul (fun a => rss (m a)) (op_nonneg _) fun a => ?_
  simp only [Real.norm_of_nonneg (rss_nonneg _)]
  exact rss_act n (m a)

theorem hs_thenM_right (m : A → B → ℂ) (n : B → C → ℂ) :
    hs (thenM m n) ≤ op m * hs n := by
  rw [← hs_swap, mul_comm, ← hs_swap n, ← op_swap m]
  have e : (fun c a => thenM m n a c) = thenM (fun c b => n b c) (fun b a => m a b) := by
    funext c a
    simp only [thenM, mul_comm (n _ _)]
  rw [e]
  exact hs_thenM_left _ _

theorem rss_row (m : A → B → ℂ) (a : A) : rss (m a) ≤ op m := by
  classical
  have h := rss_act m (fun i => if a = i then 1 else 0)
  have e : act m (fun i => if a = i then 1 else 0) = m a := by
    funext b
    simp [act]
  rwa [e, rss_single, norm_one, mul_one] at h

theorem rss_col (m : A → B → ℂ) (b : B) : rss (fun a => m a b) ≤ op m := by
  rw [← op_swap m]
  exact rss_row (fun b a => m a b) b

theorem norm_entry (m : A → B → ℂ) (a : A) (b : B) : ‖m a b‖ ≤ op m :=
  (le_rss _ b).trans (rss_row _ _)

theorem hs_le_dim_mul_op (m : A → B → ℂ) :
    hs m ≤ √(Fintype.card A) * op m :=
  rss_le_const (op_nonneg _) fun a => by
    rw [Real.norm_of_nonneg (rss_nonneg _)]
    exact rss_row _ _

theorem op_unique (m : A → B → ℂ) [Unique A] : op m = rss (m default) := by
  refine le_antisymm ((op_le_hs _).trans ?_) (rss_row _ _)
  unfold hs
  rw [rss_unique, Real.norm_of_nonneg (rss_nonneg _)]

theorem op_unique' (m : A → B → ℂ) [Unique B] :
    op m = rss (fun a => m a default) := by rw [← op_swap, op_unique]

theorem op_restrict_out (m : A → B → ℂ) {f : C → B} (hf : Function.Injective f) :
    op (fun a c => m a (f c)) ≤ op m :=
  op_le (op_nonneg _) fun x => (rss_restrict (act m x) hf).trans (rss_act m _)

theorem op_restrict_in (m : A → B → ℂ) {f : C → A} (hf : Function.Injective f) :
    op (fun c b => m (f c) b) ≤ op m := by
  rw [← op_swap, ← op_swap m]
  exact op_restrict_out (fun b a => m a b) hf

theorem op_amp (m : A → B → ℂ) [DecidableEq C] :
    op (fun (i : A × C) (j : B × C) => if i.2 = j.2 then m i.1 j.1 else 0) ≤ op m := by
  refine op_le (op_nonneg _) fun x => ?_
  let xp : C → A → ℂ := fun c a => x (a, c)
  have ex : rss x = hs xp := (rss_prod x).trans (rss_comm _)
  rw [rss_prod, rss_comm, ex]
  have e : act (fun (i : A × C) (j : B × C) => if i.2 = j.2 then m i.1 j.1 else 0) x =
      fun j => thenM xp m j.2 j.1 := by
    funext j
    simp [act, Fintype.sum_prod_type, xp, thenM]
  rw [e, mul_comm]
  exact hs_thenM_left xp m

theorem op_conj (m : A → B → ℂ) :
    op (fun a b => conj (m a b)) = op m := by
  have aux (m : A → B → ℂ) : op (fun a b => conj (m a b)) ≤ op m := by
    refine op_le (op_nonneg _) fun x => ?_
    have e : act (fun a b => conj (m a b)) x = fun b => conj (act m (fun a => conj (x a)) b) := by
      funext b
      simp [act]
    rw [e, rss_conj]
    simpa only [rss_conj] using rss_act m (fun a => conj (x a))
  refine (aux m).antisymm ?_
  simpa using aux (fun a b => conj (m a b))

end matrix

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
