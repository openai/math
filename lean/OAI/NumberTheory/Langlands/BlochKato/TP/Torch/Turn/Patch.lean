module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Deep

/-!
# Coordinate specialization for the torque tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

open MvPolynomial

variable {μ : Type}

lemma width_prod {ι : Type*} (s : Finset ι) (g : ι → Poly μ) (i : μ) :
    width (∏ j ∈ s, g j) i ≤ ∑ j ∈ s, width (g j) i := by
  unfold width
  exact_mod_cast degreeOf_prod_le i s g

lemma mass_prod {ι : Type*} (s : Finset ι) (g : ι → Poly μ) (σ : Emb) :
    mass (∏ j ∈ s, g j) σ ≤ ∏ j ∈ s, mass (g j) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    exact (mass_mul_le ..).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg ..))

lemma width_free {f : Poly μ} {i : μ} (hf : width f i = 0)
    {e : μ →₀ ℕ} (he : e ∈ f.support) : e i = 0 := by
  have h := (le_width he i).trans hf.le
  exact_mod_cast le_antisymm h (Nat.cast_nonneg _)

open Classical in
def patch (x : μ → K) (s : Finset μ) : Poly μ →ₐ[K] Poly μ :=
  aeval (fun i => if i ∈ s then C (x i) else X i)

lemma patch_X [DecidableEq μ] (x : μ → K) (s : Finset μ) (i : μ) :
    patch x s (X i) = if i ∈ s then C (x i) else X i := by
  by_cases h : i ∈ s <;> simp [patch,h]

lemma patch_C (x : μ → K) (s : Finset μ) (a : K) :
    patch x s (C a) = C a := by simp [patch]

lemma patch_empty (x : μ → K) (f : Poly μ) : patch x ∅ f = f := by
  classical
  have e : patch x ∅ = AlgHom.id _ _ := by ext : 1; simp [patch_X]
  exact DFunLike.congr_fun e f

lemma patch_insert [DecidableEq μ] (x : μ → K) (s : Finset μ) (i : μ) (f : Poly μ) :
    patch x (insert i s) f = plug i (x i) (patch x s f) := by
  have e : patch x (insert i s) = (plug i (x i)).comp (patch x s) := by
    ext j : 1
    by_cases h : j ∈ s
    · simp [patch_X,h]
    simp only [AlgHom.comp_apply,patch_X,Finset.mem_insert,h,or_false,ite_false]
    split
    · subst j; rw [plug_here]
    · rwa [plug_other]
  exact DFunLike.congr_fun e f

lemma patch_one (x : μ → K) (i : μ) (f : Poly μ) :
    patch x {i} f = plug i (x i) f := by
  classical
  rw [show ({i} : Finset μ) = insert i ∅ by simp,patch_insert,patch_empty]

def Low (a : K) : Prop := IsIntegral ℤ a ∧ ∀ σ : Emb, ‖σ a‖ ≤ 2

variable [Fintype μ]

lemma patch_all (x : μ → K) (f : Poly μ) :
    patch x Finset.univ f = C (eval x f) := by
  classical
  have e : patch x Finset.univ = (Algebra.ofId K (Poly μ)).comp (aeval x) := by
    ext j : 1
    simp [patch_X]
  rw [e,AlgHom.comp_apply,aeval_eq_eval]; rfl

lemma mapped_mono (p : Poly μ →ₐ[K] Poly μ) (e : μ →₀ ℕ) (a : K) :
    p (monomial e a) = C a * ∏ i, p (X i) ^ e i := by
  have pc : p (C a) = C a := p.commutes a
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,pc]
  simp_rw [map_pow]

lemma mapped (p : Poly μ →ₐ[K] Poly μ) (f : Poly μ) :
    p f = ∑ e ∈ f.support, C (f.coeff e) * ∏ i, p (X i) ^ e i := by
  conv_lhs => rw [f.as_sum]
  simp_rw [map_sum,mapped_mono]

lemma mapped_width (p : Poly μ →ₐ[K] Poly μ) (f : Poly μ) (i : μ)
    (h : ∀ j, j ≠ i → width (p (X j)) i = 0) :
    width (p f) i ≤ width f i * width (p (X i)) i := by
  rw [mapped p f]
  refine width_sum _ _ (mul_nonneg (width_nonneg _ _) (width_nonneg _ _)) ?_
  intro e he
  refine (width_mul_le _ _ i).trans ?_
  rw [Pi.add_apply,width_C,Pi.zero_apply,zero_add]
  refine (width_prod ..).trans ?_
  simp_rw [width_pow]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro j _ hj; rw [h j hj,mul_zero])]
  exact mul_le_mul_of_nonneg_right (le_width he i) (width_nonneg _ _)

lemma width_focus (x : μ → K) (f : Poly μ) : width (focus x f) = width f := by
  classical
  have one (x : μ → K) (f : Poly μ) : width (focus x f) ≤ width f := by
    intro i
    simpa [focus_X,width_add_C,width_X] using
      mapped_width (focus x) f i (fun j hj => by rw [focus_X,width_add_C,width_X,ite_eq_right (Ne.symm hj)])
  apply le_antisymm (one x f)
  simpa [defocus] using one (-x) (focus x f)

lemma patch_width_aux [DecidableEq μ] (x : μ → K) (s : Finset μ) (f : Poly μ) (i : μ) :
    width (patch x s f) i ≤ if i ∈ s then 0 else width f i := by
  refine (mapped_width _ f i ?_).trans ?_
  · intro j hj
    rw [patch_X]
    split <;> simp [width_C,width_X,Ne.symm hj]
  · by_cases h : i ∈ s <;> simp [patch_X,h,width_C,width_X]

lemma patch_width (x : μ → K) (s : Finset μ) (f : Poly μ) :
    width (patch x s f) ≤ width f := fun i => by
  classical
  exact (patch_width_aux _ _ _ _).trans (by split; exact width_nonneg _ _; exact le_rfl)

lemma patch_free (x : μ → K) {s : Finset μ} (f : Poly μ) {i : μ} (hi : i ∈ s) :
    width (patch x s f) i = 0 := by
  classical
  exact le_antisymm (by simpa [hi] using patch_width_aux x s f i) (width_nonneg _ _)

lemma mapped_eq_of_free (p q : Poly μ →ₐ[K] Poly μ) (f : Poly μ)
    (h : ∀ i, width f i = 0 ∨ p (X i) = q (X i)) : p f = q f := by
  rw [mapped p f,mapped q f]
  refine Finset.sum_congr rfl fun e he => congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rcases h i with hf | heq
  · rw [width_free hf he,pow_zero,pow_zero]
  · rw [heq]

lemma patch_eq_of_free (x : μ → K) {s : Finset μ} {f : Poly μ}
    (h : ∀ i ∈ s, width f i = 0) : patch x s f = f := by
  classical
  exact mapped_eq_of_free _ (AlgHom.id ..) _ (fun i => by
    by_cases hi : i ∈ s
    · exact .inl (h i hi)
    · exact .inr (by simp [patch_X,hi]))

variable {x : μ → K} {s : Finset μ} {f : Poly μ}

lemma patch_integral (hx : ∀ i ∈ s, Low (x i)) (hf : Integral f) :
    Integral (patch x s f) := by
  classical
  rw [mapped]
  refine integral_sum _ _ fun e _ => (integral_C (hf e)).mul ?_
  exact (integral μ).prod_mem fun i _ => Integral.pow (by
    rw [patch_X]; split
    · exact integral_C (hx _ ‹_›).1
    · exact integral_X _) _

/-- Per-specialization mass cap. -/
def part (f : Poly μ) : ℝ := Real.exp (h f) * 2 ^ f.totalDegree

omit [Fintype μ] in
lemma part_pos (f : Poly μ) : 0 < part f := by unfold part; positivity

lemma premium_exp (f : Poly μ) :
    Real.exp (premium f) = part f * (1 + 2 * Fintype.card μ) := by
  rw [premium,part,Nat.card_eq_fintype_card,Real.exp_add,Real.exp_add,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log (by positivity)]

lemma patch_mass (hx : ∀ i ∈ s, Low (x i)) (σ : Emb) :
    mass (patch x s f) σ ≤ part f := by
  classical
  unfold part
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass_exp f σ) (by positivity))
  rw [mapped,mass_eq_sum σ (show f.support ⊆ f.support from le_rfl),Finset.sum_mul]
  refine (mass_sum_le ..).trans (Finset.sum_le_sum fun e he => ?_)
  refine (mass_mul_le ..).trans ?_
  rw [mass_C]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have len := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp)] at len
  refine (mass_prod ..).trans (le_trans ?_ (pow_le_pow_right₀ (by norm_num) len))
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => mass_nonneg ..) fun i _ => ?_
  refine (mass_pow ..).trans (pow_le_pow_left₀ (mass_nonneg ..) ?_ _)
  rw [patch_X]; split
  · rw [mass_C]; exact (hx _ ‹_›).2 σ
  · rw [mass_X]; norm_num

lemma patch_zero_mono (s : Finset μ) (e : μ →₀ ℕ) (a : K) :
    patch 0 s (monomial e a) = monomial e a ∨ patch 0 s (monomial e a) = 0 := by
  classical
  rw [mapped_mono]
  by_cases h : ∀ i ∈ s, e i = 0
  · left
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
    rw [patch_X]
    split
    · rw [h _ ‹_›,pow_zero,pow_zero]
    · rfl
  · right
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i),mul_zero]
    simp [patch_X,hi,he]

lemma patch_zero_support (s : Finset μ) (f : Poly μ) :
    (patch 0 s f).support ⊆ f.support := by
  intro e
  contrapose
  intro he
  rw [mem_support_iff,not_not,f.as_sum,map_sum,coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases patch_zero_mono s i (f.coeff i) with H|H
  · rw [H]
    by_contra hn
    have := Finset.mem_singleton.mp (support_monomial_subset (mem_support_iff.mpr hn))
    exact he (this ▸ hi)
  · rw [H,AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

lemma High.patch_out {y : μ → K} {w : μ → ℝ} {c : ℝ}
    (hf : High x w c f) (hy : ∀ i ∉ s, y i = x i) :
    High y w c (patch x s f) := by
  classical
  have eq : (focus y).comp (patch x s) = (patch 0 s).comp (focus x) := by
    ext i : 1
    rw [AlgHom.comp_apply,AlgHom.comp_apply,focus_X,map_add,patch_X,patch_X,patch_C]
    split
    · rw [focus_C,Pi.zero_apply,map_zero,zero_add]
    · rw [focus_X,hy i ‹_›]
  intro e he
  have ef : focus y (patch x s f) = patch 0 s (focus x f) :=
    DFunLike.congr_fun eq f
  rw [ef] at he
  exact hf _ (patch_zero_support _ _ he)

lemma High.shrink (s : Finset μ) {w : μ → ℝ} {c : ℝ} (hf : High x w c f) :
    High x w c (patch x s f) :=
  hf.patch_out (fun _ _ => rfl)

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
