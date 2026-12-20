module

public import OAI.NumberTheory.BSD.AG.FMat.Contract
public import OAI.NumberTheory.BSD.AG.FMat.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Real Gram contraction of widths

For use in the BSD rank proof.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace

namespace OAI.NumberTheory.BSD

variable {ι κ : Type*}

section row
variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Evaluate a complex row against real vectors, taking real parts of coefficients. -/
def dotV (v : ι → V) : (ι →₀ ℂ) →ₗ[ℝ] V :=
  Finsupp.lsum ℝ (fun i => Complex.reLm.smulRight (v i))

lemma dotV_eq_sum (v : ι → V) {x : ι →₀ ℂ} {s : Finset ι} (hx : x.support ⊆ s) :
    dotV v x = ∑ i ∈ s, (x i).re • v i := by
  rw [dotV, Finsupp.lsum_apply, x.sum_of_support_subset hx _ (fun _ _ => map_zero _)]
  rfl

@[simp] lemma dotV_single (v : ι → V) (i : ι) (z : ℂ) :
    dotV v (Finsupp.single i z) = z.re • v i := by
  rw [dotV, Finsupp.lsum_single]
  rfl

lemma dotV_congr {v w : ι → V} {x : ι →₀ ℂ} {s : Finset ι}
    (hx : x.support ⊆ s) (h : ∀ i ∈ s, v i = w i) :
    dotV v x = dotV w x := by
  rw [dotV_eq_sum v hx, dotV_eq_sum w hx]
  exact Finset.sum_congr rfl (fun i hi => by rw [h i hi])

@[simp] lemma dotV_zero : dotV (0 : ι → V) = 0 := by
  apply LinearMap.ext
  intro x
  rw [dotV_eq_sum _ (Finset.Subset.refl _)]
  simp

lemma dotV_I (v : ι → V) {x : ι →₀ ℂ} (hx : ∀ i, (x i).im = 0) :
    dotV v (Complex.I • x) = 0 := by
  rw [dotV_eq_sum _ Finsupp.support_smul]
  simp only [Finsupp.smul_apply, smul_eq_mul, Complex.I_mul_re, hx, neg_zero, zero_smul,
    Finset.sum_const_zero]

lemma dotV_vecMul (v : κ → V) (x : ι →₀ ℂ)
    {M : FMat ι κ ℂ} (hM : ∀ i j, (M i j).im = 0) :
    dotV v (FMat.vecMul x M) = dotV (fun i => dotV v (M.rf i)) x := by
  obtain ⟨t, ht⟩ := M.exists_cols
  have hx : (FMat.vecMul x M).support ⊆ t := ht.mul.support_rf _
  have hr := FMat.Cols.row (Finset.Subset.refl x.support)
  rw [dotV_eq_sum _ hx, dotV_eq_sum _ (Finset.Subset.refl x.support)]
  simp only [FMat.vecMul, FMat.rf_apply, hr.mul_apply, FMat.row_apply, Complex.re_sum,
    Complex.mul_re, hM, mul_zero, sub_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotV_eq_sum _ (ht.support_rf i)]
  simp only [FMat.rf_apply, mul_smul, Finset.smul_sum]

lemma dotV_rf_graph (v : κ → V) (f : ι → κ) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    dotV v ((FMat.graph s f).rf i) = v (f i) := by
  classical
  have : (FMat.graph (R := ℂ) s f).rf i = Finsupp.single (f i) 1 := by
    ext; simp [FMat.graph_apply, hi, Finsupp.single_apply]
  simp [this]

end row

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma inner_dotV_dotV (v : ι → V) (w : κ → V)
    {x : ι →₀ ℂ} {y : κ →₀ ℂ} {s : Finset ι} {t : Finset κ}
    (hx : x.support ⊆ s) (hy : y.support ⊆ t) :
    ⟪dotV v x, dotV w y⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ t, (x i).re * (y j).re * ⟪v i, w j⟫_ℝ := by
  rw [dotV_eq_sum _ hx, dotV_eq_sum _ hy, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]

/-- Gram contraction of a complex matrix against real vectors. -/
def gram (v : ι → V) : FMat ι ι ℂ →ₗ[ℝ] ℝ :=
  FMat.contract (fun i j => Complex.reLm.smulRight ⟪v i, v j⟫_ℝ)

@[simp] lemma gram_single (v : ι → V) (i j : ι) (z : ℂ) :
    gram v (FMat.single i j z) = z.re * ⟪v i, v j⟫_ℝ := by
  rw [gram, FMat.contract_single]
  rfl

lemma gram_eq_sum (v : ι → V) {A : FMat ι ι ℂ} {s t : Finset ι} (hA : A.On s t) :
    gram v A = ∑ i ∈ s, ∑ j ∈ t, (A i j).re * ⟪v i, v j⟫_ℝ := by
  rw [gram, FMat.contract_eq_sum _ hA]
  rfl

variable {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

lemma gram_congr_inner {v : ι → V} {w : ι → U}
    {A : FMat ι ι ℂ} {s t : Finset ι} (hA : A.On s t)
    (h : ∀ i ∈ s, ∀ j ∈ t, ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ) :
    gram v A = gram w A := by
  rw [gram_eq_sum _ hA, gram_eq_sum _ hA]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [h i hi j hj]

lemma gram_congr {v w : ι → V} {A : FMat ι ι ℂ} {s : Finset ι} (hA : A.In s)
    (h : ∀ i ∈ s, v i = w i) :
    gram v A = gram w A :=
  gram_congr_inner hA fun i hi j hj => by rw [h i hi, h j hj]

@[simp] lemma gram_zero : gram (0 : ι → V) = 0 := by
  apply LinearMap.ext
  intro A
  obtain ⟨s, hA⟩ := A.exists_in
  rw [gram_eq_sum _ hA]
  simp

lemma gram_star (v : ι → V) (A : FMat ι ι ℂ) :
    gram v (star A) = gram v A := by
  obtain ⟨s, hA⟩ := A.exists_in
  rw [gram_eq_sum _ hA.star, gram_eq_sum _ hA, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [FMat.star_apply, Complex.star_def, Complex.conj_re, real_inner_comm]

lemma gram_outer_complex (v : ι → V) (x : ι →₀ ℂ) :
    gram v (FMat.outer x) =
      ‖dotV v x‖ ^ 2 + ‖dotV v (Complex.I • x)‖ ^ 2 := by
  have hx := Finset.Subset.refl x.support
  rw [gram_eq_sum _ (FMat.In.outer hx), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_dotV_dotV _ _ hx hx,
    inner_dotV_dotV _ _ Finsupp.support_smul Finsupp.support_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FMat.outer_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp only [Finsupp.smul_apply, smul_eq_mul, Complex.I_mul_re]
  ring

lemma gram_outer (v : ι → V) {x : ι →₀ ℂ} (hx : ∀ i, (x i).im = 0) :
    gram v (FMat.outer x) = ‖dotV v x‖ ^ 2 := by
  simp [gram_outer_complex, dotV_I v hx]

lemma gram_adj_mul (v : κ → V) {M : FMat ι κ ℂ} (hM : ∀ i j, (M i j).im = 0)
    (A : FMat ι ι ℂ) :
    gram v (M.adj * A * M) = gram (fun i => dotV v (M.rf i)) A := by
  classical
  obtain ⟨s, hA⟩ := A.exists_in
  obtain ⟨t, ht⟩ := M.exists_cols
  rw [← hA.sum_single]
  simp only [FMat.mul_sum, FMat.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (M.adj * FMat.single i j (A i j) * M).In t :=
    ⟨ht.adj.mul.mul, ht.mul⟩
  rw [gram_single, gram_eq_sum _ h,
    inner_dotV_dotV _ _ (ht.support_rf i) (ht.support_rf j)]
  simp only [FMat.rf_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hj : (M.adj * FMat.single i j (A i j)).Cols {j} :=
    (FMat.Cols.single (Finset.mem_singleton_self _)).mul
  rw [hj.mul_apply, Finset.sum_singleton, FMat.mul_single_apply, ite_eq_left rfl,
    FMat.adj_apply, Complex.star_def]
  rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hM, hM]
  ring

lemma gram_graph (v : κ → V) (f : ι → κ) {A : FMat ι ι ℂ} {s : Finset ι} (hA : A.In s) :
    gram v ((FMat.graph (R := ℂ) s f).adj * A * FMat.graph (R := ℂ) s f) =
      gram (v ∘ f) A := by
  classical
  rw [gram_adj_mul]
  · exact gram_congr hA fun i hi => dotV_rf_graph v f hi
  · intro i j; rw [FMat.graph_apply]; split <;> simp

lemma gram_restrict [DecidableEq ι] (v : ι → V) (A : FMat ι ι ℂ) (s : Finset ι) :
    gram v (A.restrict s s) = gram (fun i => if i ∈ s then v i else 0) A := by
  have h (i j) : (FMat.proj (R := ℂ) s i j).im = 0 := by
    rw [FMat.proj_apply]; split <;> simp
  have he : (fun i => dotV v ((FMat.proj s).rf i)) = (fun i => if i ∈ s then v i else 0) := by
    funext i
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      exact dotV_rf_graph v id hi
    · have : (FMat.proj (R := ℂ) s).rf i = 0 := by
        ext; simp [FMat.proj_apply, hi]
      rw [this, map_zero, ite_eq_right hi]
  simpa only [FMat.restrict, FMat.adj_proj, he] using gram_adj_mul v h A

lemma gram_restrict_of_zero {v : ι → V} (A : FMat ι ι ℂ) {s : Finset ι}
    (hv : ∀ i, i ∉ s → v i = 0) :
    gram v (A.restrict s s) = gram v A := by
  classical
  have : (fun i => if i ∈ s then v i else 0) = v := by
    funext i
    split
    · rfl
    · exact (hv i ‹_›).symm
  rw [gram_restrict, this]

lemma gram_diag (v : ι → V) (s : Finset ι) (f : ι → ℂ) :
    gram v (FMat.diag s f) = ∑ i ∈ s, (f i).re * ‖v i‖ ^ 2 := by
  simp only [FMat.diag, map_sum, gram_single, real_inner_self_eq_norm_sq]

lemma gram_proj (v : ι → V) (s : Finset ι) :
    gram v (FMat.proj s) = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  simp [FMat.proj, gram_diag]

end OAI.NumberTheory.BSD
