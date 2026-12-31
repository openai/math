module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# White estimates on finite matrices: inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

-- Local: avoid frequent attempts to prove index sets empty (expensive searches).

attribute [-simp] Finset.univ_eq_empty

variable {P Q A B C : Type} [Fintype A] [Fintype B] [Fintype C]
variable {c d : ℝ} {m n : P → A → B → ℂ}

theorem WW.mono (h : WW c m) (hcd : c ≤ d) : WW d m := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  exact ⟨ι, inferInstance, u, T, hu, hT.trans hcd, e⟩

theorem WW.nonneg (h : WW c m) : 0 ≤ c := by
  obtain ⟨_, _, _, T, _, hT, _⟩ := h
  exact (op_nonneg T).trans hT

theorem WW.compParam (h : WW c m) (f : Q → P) : WW c (fun q => m (f q)) := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  exact ⟨ι, inferInstance, u ∘ f, T, fun _ => hu _, hT, fun _ => e _⟩

theorem WW.restrict_out (h : WW c m) {f : C → B} (hf : Function.Injective f) :
    WW c (fun p a i => m p a (f i)) := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  exact ⟨ι, inferInstance, u, _, hu, (op_restrict_out T hf).trans hT, fun _ _ _ => e ..⟩

theorem WW.restrict_in (h : WW c m) {f : C → A} (hf : Function.Injective f) :
    WW c (fun p i b => m p (f i) b) := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  have hi : Function.Injective (fun x : ι × C => (x.1, f x.2)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    exact Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)
  exact ⟨ι, inferInstance, u, _, hu, (op_restrict_in T hi).trans hT, fun _ _ _ => e ..⟩

theorem WW.smul (h : WW c m) (z : ℂ) : WW (‖z‖*c) (z • m) := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  refine ⟨ι, inferInstance, u, z • T, hu,
    (op_smul_le ..).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _)), ?_⟩
  intro p a b
  simp only [Pi.smul_apply, smul_eq_mul, e, Finset.mul_sum, mul_left_comm z]

open scoped ComplexConjugate

theorem WW.conj (h : WW c m) : WW c (fun p a b => conj (m p a b)) := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  refine ⟨ι, inferInstance, fun p i => conj (u p i), _, fun p => by simpa using hu p,
    (op_conj T).le.trans hT, ?_⟩
  simp [e]

theorem rss_tensor (x : A → ℂ) (y : B → ℂ) :
    rss (fun i : A × B => x i.1 * y i.2) = rss x * rss y := by
  rw [rss_prod]
  simp_rw [rss_mul, rss_mul_right, rss_norm]
  rw [Real.norm_of_nonneg (rss_nonneg _)]

theorem WW.op_le (h : WW c m) (p : P) : op (m p) ≤ c := by
  have hc := h.nonneg
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  refine Stat.op_le hc fun x => ?_
  have eq : act (m p) x = act T (fun i => u p i.1 * x i.2) := by
    funext b
    simp only [act, Fintype.sum_prod_type, e, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm (x _)]
  rw [eq]
  refine (rss_act_of hT _).trans ?_
  rw [rss_tensor]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (rss_nonneg _) (hu p)) hc

theorem ww_const (P : Type) (m : A → B → ℂ) : WW (op m) (fun _ : P => m) := by
  have hi : Function.Injective (@Prod.snd Unit A) := fun _ _ => Prod.ext (Subsingleton.elim ..)
  exact ⟨Unit, inferInstance, fun _ _ => 1, _, by simp, op_restrict_in m hi, by simp⟩

theorem ww_zero : WW 0 (0 : P → A → B → ℂ) := by
  simpa only [op_zero] using! ww_const P (0 : A → B → ℂ)

theorem WW.eq_zero (h : WW 0 m) : m = 0 :=
  funext fun p => funext fun a => funext fun b =>
    norm_le_zero_iff.mp ((norm_entry (m p) a b).trans (h.op_le p))

/-- Scaled witnesses. -/
theorem ww_raw {ι : Type} [Fintype ι] (u : P → ι → ℂ) (T : ι × A → B → ℂ)
    (hu : ∀ p, rss (u p) ≤ c) (hc : 0 ≤ c) (hT : op T ≤ d)
    (e : ∀ p a b, m p a b = ∑ i, u p i * T (i, a) b) : WW (c*d) m := by
  rcases hc.eq_or_lt with h | h
  · subst c
    have : m = 0 := by
      funext p a b
      rw [e]
      have hu' (i) : u p i = 0 := norm_le_zero_iff.mp ((le_rss _ i).trans (hu p))
      simp [hu']
    rw [this, zero_mul]
    exact ww_zero
  have nz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  refine ⟨ι, inferInstance, fun p i => (c : ℂ)⁻¹ * u p i, (c : ℂ) • T, ?_, ?_, ?_⟩
  · intro p
    rw [rss_mul, norm_inv, Complex.norm_of_nonneg hc, inv_mul_le_iff₀ h, mul_one]
    exact hu p
  · rw [op_smul, Complex.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hT hc
  · intro p a b
    simp only [e, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc, mul_left_comm (u _ _) (↑c : ℂ), inv_mul_cancel_left₀ nz]

private theorem WW.balanced (h : WW c m) :
    ∃ (ι : Type) (_inst : Fintype ι) (u : P → ι → ℂ) (T : ι × A → B → ℂ),
    (∀ p, rss (u p) ≤ √c) ∧ op T ≤ √c ∧
    ∀ p a b, m p a b = ∑ i, u p i * T (i, a) b := by
  rcases h.nonneg.eq_or_lt with h0 | hc
  · subst c
    rw [h.eq_zero]
    exact ⟨Unit, inferInstance, 0, 0, by simp, by simp, by simp⟩
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  have hp := Real.sqrt_pos.mpr hc
  let z : ℂ := √c
  have hz : ‖z‖ = √c := Complex.norm_of_nonneg hp.le
  have nz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨ι, inferInstance, fun p i => z * u p i, z⁻¹ • T, ?_, ?_, ?_⟩
  · intro p
    rw [rss_mul, hz]
    exact mul_le_of_le_one_right hp.le (hu p)
  · rwa [op_smul, norm_inv, hz, inv_mul_le_iff₀ hp, Real.mul_self_sqrt hc.le]
  · intro p a b
    simp only [e, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_assoc, mul_left_comm (u _ _) z⁻¹, mul_inv_cancel_left₀ nz]

/-- Triangle inequality: weighted direct sum of features (√budget scaling). -/
theorem WW.add (hm : WW c m) (hn : WW d n) : WW (c+d) (m+n) := by
  have hc := hm.nonneg
  have hd := hn.nonneg
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := hm.balanced
  obtain ⟨κ, _, v, S, hv, hS, e'⟩ := hn.balanced
  rw [← Real.mul_self_sqrt (add_nonneg hc hd)]
  let R : (ι ⊕ κ) × A → B → ℂ := fun ia =>
    Sum.elim (fun i => T (i, ia.2)) (fun j => S (j, ia.2)) ia.1
  refine ww_raw (fun p => Sum.elim (u p) (v p)) R ?_ (Real.sqrt_nonneg _) ?_ ?_
  · intro p
    apply Real.le_sqrt_of_sq_le
    rw [rss_sumType]
    exact add_le_add
      ((Real.le_sqrt (rss_nonneg _) hc).mp (hu p))
      ((Real.le_sqrt (rss_nonneg _) hd).mp (hv p))
  · rw [← op_swap]
    refine Stat.op_le (Real.sqrt_nonneg _) fun x => ?_
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (rss_nonneg _))
    have h1 := pow_le_pow_left₀ (rss_nonneg _)
      (rss_act_of ((op_swap T).le.trans hT) x) 2
    have h2 := pow_le_pow_left₀ (rss_nonneg _)
      (rss_act_of ((op_swap S).le.trans hS) x) 2
    rw [mul_pow, Real.sq_sqrt hc, rss_sq, Fintype.sum_prod_type] at h1
    rw [mul_pow, Real.sq_sqrt hd, rss_sq, Fintype.sum_prod_type] at h2
    rw [mul_pow, Real.sq_sqrt (add_nonneg hc hd), add_mul, rss_sq, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
    exact add_le_add h1 h2
  · simp [R, e, e', Fintype.sum_sum_type]

theorem WW.sum {σ : Type*} {s : Finset σ}
    {m : σ → P → A → B → ℂ} {c : σ → ℝ}
    (hm : ∀ i ∈ s, WW (c i) (m i)) : WW (∑ i ∈ s, c i) (∑ i ∈ s, m i) :=
  sum_induction₂ _ WW.add ww_zero hm

theorem WW.amp (h : WW c m) (C : Type) [Fintype C] [DecidableEq C] :
    WW c (fun p (i : A × C) (j : B × C) => if i.2 = j.2 then m p i.1 j.1 else 0) := by
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := h
  exact ⟨ι, inferInstance, u, _, hu,
    (op_restrict_in _ (Equiv.prodAssoc ι A C).symm.injective).trans
      ((op_amp T (C := C)).trans hT),
    by intro p a b; by_cases eq : a.2 = b.2 <;> simp [eq, e]⟩

/-- Composition via tensoring feature vectors. -/
theorem WW.thenMat {n : P → B → C → ℂ}
    (hm : WW c m) (hn : WW d n) :
    WW (c*d) (fun p => thenM (m p) (n p)) := by
  classical
  have hc := hm.nonneg
  obtain ⟨ι, _, u, T, hu, hT, e⟩ := hm
  obtain ⟨κ, _, v, S, hv, hS, e'⟩ := hn
  let r : (ι × κ) × A → (ι × A) × κ := fun p => ((p.1.1, p.2), p.1.2)
  have hr : Function.Injective r := by
    intro a b h
    exact congrArg (fun (p : (ι × A) × κ) => ((p.1.1, p.2), p.1.2)) h
  let R : (ι × κ) × A → B × κ → ℂ :=
    fun x y => if x.1.2 = y.2 then T (x.1.1, x.2) y.1 else 0
  -- Amplify by the identity on κ.
  have hR : op R ≤ c :=
    (op_restrict_in
      (fun (x : (ι × A) × κ) (y : B × κ) => if x.2 = y.2 then T x.1 y.1 else 0) hr).trans
      ((op_amp T (C := κ)).trans hT)
  let S' : B × κ → C → ℂ := fun y => S (y.2, y.1)
  have hS' : op S' ≤ d := (op_restrict_in S (Equiv.prodComm B κ).injective).trans hS
  refine ⟨ι × κ, inferInstance, fun p i => u p i.1 * v p i.2, thenM R S', ?_,
    (op_thenM R S').trans (mul_le_mul hR hS' (op_nonneg _) hc), ?_⟩
  · intro p
    rw [rss_tensor]
    exact (mul_le_of_le_one_left (rss_nonneg _) (hu p)).trans (hv p)
  · intro p a c
    simp only [thenM, R, S', e, e', Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_comm_cycle]
    simp only [mul_assoc, mul_left_comm (T _ _) (v _ _)]

/-- Vector-valued data can be its own feature. -/
theorem ww_vector [Unique A] (hm : ∀ p, rss (m p default) ≤ c) (hc : 0 ≤ c) :
    WW c m := by
  classical
  let T : B × A → B → ℂ := fun i b => if i.1 = b then 1 else 0
  rw [← mul_one c]
  refine ww_raw _ T hm hc (op_le zero_le_one fun x => ?_) ?_
  · have hx : rss x = rss (fun b => x (b, default)) := by
      rw [rss_prod]
      simp
    have : act T x = fun b => x (b, default) := by
      funext b
      simp [act, T, Fintype.sum_prod_type]
    rw [this, one_mul, hx]
  · intro p a b
    simp [T, Subsingleton.elim a default]

/-- Rough estimate with dimension loss. -/
theorem ww_coarse (hc : 0 ≤ c) (hm : ∀ p a, rss (m p a) ≤ c) :
    WW ((Fintype.card A : ℝ) * c) m := by
  classical
  let v (a₀ : A) (p : P) (_ : Unit) := m p a₀
  have hv (a₀ : A) : WW c (v a₀) := ww_vector (fun p => hm p a₀) hc
  let T (a₀ : A) : A → Unit → ℂ := fun a _ => if a₀ = a then 1 else 0
  have ht (a₀ : A) : op (T a₀) = 1 := by rw [op_unique', rss_single, norm_one]
  have h (a₀ : A) : WW c (fun p => thenM (T a₀) (v a₀ p)) := by
    simpa only [ht, one_mul] using (ww_const P (T a₀)).thenMat (hv a₀)
  have e : m = ∑ a₀, (fun p => thenM (T a₀) (v a₀ p)) := by
    funext p a b
    simp [Finset.sum_apply, thenM, T, v, ite_mul]
  rw [e]
  simpa using WW.sum (s := Finset.univ) (fun a _ => h a)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
