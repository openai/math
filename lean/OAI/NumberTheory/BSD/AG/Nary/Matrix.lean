module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Many-factor Kronecker product

Elementary matrix/vector API, to be used for n-ary tensor products of
pointwise vector bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Tensor

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
  {a b c : ι → Type*}

/-- Tensor product coordinates for a pure tensor. -/
def vec (v : ∀ i, a i → R) : (∀ i, a i) → R := fun k ↦ ∏ i, v i (k i)

theorem vec_apply (v : ∀ i, a i → R) (k) : vec v k = ∏ i, v i (k i) := rfl

def mat (f : ∀ i, Matrix (b i) (a i) R) : Matrix (∀ i, b i) (∀ i, a i) R :=
  .of fun j k ↦ ∏ i, f i (j i) (k i)

theorem mat_apply (f : ∀ i, Matrix (b i) (a i) R) (j k) :
    mat f j k = ∏ i, f i (j i) (k i) := rfl

@[simp] theorem mat_one [∀ i, DecidableEq (a i)] :
    mat (fun i ↦ (1 : Matrix (a i) (a i) R)) = 1 := by
  ext j k
  simp [mat_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff]

@[simp] theorem vec_single [∀ i, DecidableEq (a i)] (k : ∀ i, a i) :
    vec (a := a) (R := R) (fun i ↦ Pi.single (k i) (1 : R)) = Pi.single k (1 : R) := by
  funext j
  simp [vec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]

theorem map_mat {S : Type*} [CommRing S] (φ : R →+* S)
    (f : ∀ i, Matrix (b i) (a i) R) :
    (mat f).map φ = mat (fun i ↦ (f i).map φ) := by
  ext j k
  simp [mat_apply]

theorem map_vec {S : Type*} [CommRing S] (φ : R →+* S) (v : ∀ i, a i → R) :
    (φ ∘ vec v) = vec (fun i ↦ φ ∘ v i) := by
  funext k
  simp [vec_apply]

theorem mat_smul (r : ι → R) (f : ∀ i, Matrix (b i) (a i) R) :
    mat (fun i ↦ r i • f i) = (∏ i, r i) • mat f := by
  ext
  simp [mat_apply, Finset.prod_mul_distrib]

theorem vec_smul (r : ι → R) (v : ∀ i, a i → R) :
    vec (fun i ↦ r i • v i) = (∏ i, r i) • vec v := by
  funext k
  simp [vec_apply, Finset.prod_mul_distrib]

private theorem prod_add (i : ι) (x y z : ι → R)
    (hi : x i = y i + z i)
    (h : ∀ j ≠ i, x j = y j ∧ x j = z j) :
    (∏ j, x j) = ∏ j, y j + ∏ j, z j := by
  classical
  have hy : ∏ j ∈ Finset.univ.erase i, x j = ∏ j ∈ Finset.univ.erase i, y j :=
    Finset.prod_congr rfl (fun j hj ↦ (h j (Finset.mem_erase.mp hj).1).1)
  have hz : ∏ j ∈ Finset.univ.erase i, x j = ∏ j ∈ Finset.univ.erase i, z j :=
    Finset.prod_congr rfl (fun j hj ↦ (h j (Finset.mem_erase.mp hj).1).2)
  rw [← Finset.mul_prod_erase _ x (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ y (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ z (Finset.mem_univ i), hi, ← hy, ← hz, add_mul]

theorem mat_add (i : ι) {x y z : ∀ j, Matrix (b j) (a j) R}
    (hi : x i = y i + z i)
    (h : ∀ j ≠ i, x j = y j ∧ x j = z j) :
    mat x = mat y + mat z := by
  ext k l
  simp only [Matrix.add_apply, mat_apply]
  exact prod_add i _ _ _ (by simp [hi]) (fun j hj ↦
    ⟨by simp [(h j hj).1], by simp [(h j hj).2]⟩)

theorem vec_add (i : ι) {x y z : ∀ j, a j → R}
    (hi : x i = y i + z i)
    (h : ∀ j ≠ i, x j = y j ∧ x j = z j) :
    vec x = vec y + vec z := by
  funext k
  simp only [Pi.add_apply, vec_apply]
  exact prod_add i _ _ _ (by simp [hi]) (fun j hj ↦
    ⟨by simp [(h j hj).1], by simp [(h j hj).2]⟩)

theorem mat_eq_zero (i : ι) {f : ∀ i, Matrix (b i) (a i) R} (hi : f i = 0) : mat f = 0 := by
  ext k l
  simp only [mat_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

variable [DecidableEq ι]

theorem mat_mul [∀ i, Fintype (b i)] (g : ∀ i, Matrix (c i) (b i) R)
    (f : ∀ i, Matrix (b i) (a i) R) :
    mat (fun i ↦ g i * f i) = mat g * mat f := by
  ext k l
  simp [mat_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem mat_mulVec [∀ i, Fintype (a i)] (f : ∀ i, Matrix (b i) (a i) R)
    (v : ∀ i, a i → R) :
    mat f *ᵥ vec v = vec (fun i ↦ f i *ᵥ v i) := by
  funext k
  simp [vec_apply, Matrix.mulVec, dotProduct, mat_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

variable [∀ i, Fintype (a i)] [∀ i, DecidableEq (a i)]

def lin (f : ∀ i, (a i → R) →ₗ[R] (b i → R)) :
    ((∀ i, a i) → R) →ₗ[R] ((∀ i, b i) → R) :=
  Matrix.toLin' (mat (fun i ↦ LinearMap.toMatrix' (f i)))

@[simp] theorem lin_toMatrix (f : ∀ i, (a i → R) →ₗ[R] (b i → R)) :
    LinearMap.toMatrix' (lin f) = mat (fun i ↦ LinearMap.toMatrix' (f i)) := by
  simp [lin]

@[simp] theorem lin_vec (f : ∀ i, (a i → R) →ₗ[R] (b i → R)) (v : ∀ i, a i → R) :
    lin f (vec v) = vec (fun i ↦ f i (v i)) := by
  simp [lin, mat_mulVec]

@[simp] theorem lin_id : lin (fun i ↦ (LinearMap.id : (a i → R) →ₗ[R] _)) = .id := by
  simp [lin]

theorem lin_comp [∀ i, Fintype (b i)] [∀ i, DecidableEq (b i)]
    (g : ∀ i, (b i → R) →ₗ[R] (c i → R))
    (f : ∀ i, (a i → R) →ₗ[R] (b i → R)) :
    lin (fun i ↦ (g i).comp (f i)) = (lin g).comp (lin f) := by
  simp [lin, LinearMap.toMatrix'_comp, mat_mul, Matrix.toLin'_mul]

theorem lin_smul (r : ι → R) (f : ∀ i, (a i → R) →ₗ[R] (b i → R)) :
    lin (fun i ↦ r i • f i) = (∏ i, r i) • lin f := by
  simp [lin, mat_smul]

theorem lin_add (i : ι) {x y z : ∀ j, (a j → R) →ₗ[R] (b j → R)}
    (hi : x i = y i + z i)
    (h : ∀ j ≠ i, x j = y j ∧ x j = z j) :
    lin x = lin y + lin z := by
  apply LinearMap.toMatrix'.injective
  rw [map_add, lin_toMatrix, lin_toMatrix, lin_toMatrix]
  exact mat_add i (by simp [hi]) (fun j hj ↦
    ⟨by simp [(h j hj).1], by simp [(h j hj).2]⟩)

theorem lin_eq_zero (i : ι) {f : ∀ j, (a j → R) →ₗ[R] (b j → R)}
    (hi : f i = 0) : lin f = 0 := by
  apply LinearMap.toMatrix'.injective
  rw [map_zero, lin_toMatrix]
  exact mat_eq_zero i (by simp [hi])

omit [DecidableEq ι] [∀ i, DecidableEq (a i)] in
theorem ext_vec {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : ((∀ i, a i) → R) →ₗ[R] M}
    (h : ∀ v : ∀ i, a i → R, f (vec v) = g (vec v)) : f = g := by
  classical
  apply LinearMap.pi_ext
  intro k r
  have he : Pi.single k r = r • (Pi.single k (1 : R) : (∀ i, a i) → R) := by
    funext j
    simp [Pi.single_apply]
  rw [he, map_smul, map_smul, ← vec_single, h]

/-- Tensor invertible matrices. -/
def unit (f : ∀ i, (Matrix (a i) (a i) R)ˣ) :
    (Matrix (∀ i, a i) (∀ i, a i) R)ˣ where
  val := mat (fun i ↦ (f i).val)
  inv := mat (fun i ↦ (f i).inv)
  val_inv := by simp [← mat_mul]
  inv_val := by simp [← mat_mul]

open Function

variable [∀ i, Fintype (b i)] {f : ∀ i, (a i → R) →ₗ[R] (b i → R)}

theorem lin_surjective (hf : ∀ i, Surjective (f i)) : Surjective (lin f) := by
  classical
  choose g hg using fun i ↦ Module.projective_lifting_property (f i) .id (hf i)
  have he : (lin f).comp (lin g) = .id := by rw [← lin_comp]; simp [hg]
  exact fun x ↦ ⟨lin g x, LinearMap.congr_fun he x⟩

theorem lin_split_injective (hf : ∀ i, ∃ r, LinearMap.comp r (f i) = .id) :
    ∃ r, LinearMap.comp r (lin f) = .id := by
  classical
  choose g hg using hf
  refine ⟨lin g, ?_⟩
  rw [← lin_comp]
  simp [hg]

theorem lin_bijective (hf : ∀ i, Bijective (f i)) : Bijective (lin f) := by
  refine ⟨?_, lin_surjective (fun i ↦ (hf i).2)⟩
  have hall : ∀ i, ∃ r, LinearMap.comp r (f i) = .id := by
    intro i
    let e := LinearEquiv.ofBijective _ (hf i)
    exact ⟨e.symm.toLinearMap, LinearMap.ext fun x ↦ e.symm_apply_apply x⟩
  obtain ⟨r, hr⟩ := lin_split_injective hall
  exact LeftInverse.injective (g := r) (fun x ↦ LinearMap.congr_fun hr x)

section
variable {M N P : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private theorem split_aux {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    [Module.Projective R P]
    (hf : Injective f) (h : Function.Exact f g) (hg : Surjective g) :
    ∃ (r : N →ₗ[R] M) (s : P →ₗ[R] N),
      r.comp f = .id ∧ f.comp r + s.comp g = .id := by
  obtain ⟨s₀, hs₀⟩ := Module.projective_lifting_property g .id hg
  obtain ⟨e, rfl, rfl⟩ := h.splitSurjectiveEquiv hf ⟨s₀, hs₀⟩
  refine ⟨(LinearMap.fst R M P).comp e.toLinearMap,
    e.symm.toLinearMap.comp (LinearMap.inr R M P), ?_, ?_⟩
  · exact LinearMap.ext fun x ↦ by simp
  · apply LinearMap.ext
    intro x
    apply e.injective
    simp
end

theorem lin_ses [∀ i, DecidableEq (b i)] [∀ i, Fintype (c i)]
    {g : ∀ i, (b i → R) →ₗ[R] (c i → R)}
    (i : ι) (hf : Injective (f i)) (h : Function.Exact (f i) (g i)) (hg : Surjective (g i))
    (hf' : ∀ j ≠ i, Bijective (f j)) (hg' : ∀ j ≠ i, Bijective (g j)) :
    Injective (lin f) ∧ Function.Exact (lin f) (lin g) ∧ Surjective (lin g) := by
  classical
  have spl (j : ι) :
      ∃ (r : (b j → R) →ₗ[R] (a j → R)) (s : (c j → R) →ₗ[R] (b j → R)),
        r.comp (f j) = .id ∧
        (j = i → (f j).comp r + s.comp (g j) = .id) ∧
        (j ≠ i → (f j).comp r = .id ∧ s.comp (g j) = .id) := by
    by_cases hj : j = i
    · subst j
      obtain ⟨r,s,hr,hs⟩ := split_aux hf h hg
      exact ⟨r,s,hr,fun _ ↦ hs, fun hi ↦ (hi rfl).elim⟩
    · let e := LinearEquiv.ofBijective _ (hf' j hj)
      let d := LinearEquiv.ofBijective _ (hg' j hj)
      exact ⟨e.symm.toLinearMap, d.symm.toLinearMap, LinearMap.ext e.symm_apply_apply,
        fun hi ↦ (hj hi).elim, fun _ ↦
        ⟨LinearMap.ext e.apply_symm_apply, LinearMap.ext d.symm_apply_apply⟩⟩
  choose r s hr hs hu using spl
  refine ⟨?_, ?_, lin_surjective (fun j ↦ ?_)⟩
  · obtain ⟨r',hr'⟩ := lin_split_injective (f := f) (fun j ↦ ⟨_, hr j⟩)
    exact LeftInverse.injective (g := r') (fun x ↦ LinearMap.congr_fun hr' x)
  · have h0 : (lin g).comp (lin f) = 0 := by
      rw [← lin_comp]
      exact lin_eq_zero i (LinearMap.ext h.apply_apply_eq_zero)
    have h1 : LinearMap.id = (lin f).comp (lin r) + (lin s).comp (lin g) := by
      rw [← lin_id, ← lin_comp, ← lin_comp]
      exact lin_add i (hs i rfl).symm (fun j hj ↦ ⟨(hu j hj).1.symm, (hu j hj).2.symm⟩)
    intro x
    constructor
    · intro hx
      exact ⟨lin r x, by simpa [hx] using LinearMap.congr_fun h1.symm x⟩
    · rintro ⟨y,rfl⟩
      exact LinearMap.congr_fun h0 y
  · by_cases hj : j = i
    · exact hj ▸ hg
    · exact (hg' j hj).2

end OAI.NumberTheory.BSD.AG.Tensor
