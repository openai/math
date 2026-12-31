module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.WordRepresentation

/-! Exterior powers as alternating tensors. In particular multiplicativity
of the matrix of minors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open scoped Matrix
open Equiv

variable {n r : ℕ} {R : Type} [CommRing R]

lemma inc_mono (I : Picks n r) : StrictMono (inc I) :=
  (I.val.orderEmbOfFin I.property).strictMono

lemma range_inc (I : Picks n r) : Set.range (inc I) = I.val :=
  Finset.range_orderEmbOfFin ..

lemma inc_mem (I : Picks n r) (i : Fin r) : inc I i ∈ I.val := by
  exact (range_inc I).le ⟨_, rfl⟩

lemma inc_perm {I J : Picks n r} {σ τ : Perm (Fin r)} :
    inc I ∘ σ = inc J ∘ τ ↔ I = J ∧ σ = τ := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have e := congrArg Set.range h
  rw [σ.surjective.range_comp, τ.surjective.range_comp, range_inc, range_inc] at e
  have eq : I = J := Subtype.ext (Finset.coe_injective e)
  subst J
  exact ⟨rfl, Equiv.ext (fun i => (inc_mono I).injective (congrFun h i))⟩

lemma exists_inc_perm {x : Fin r → Fin n} (hx : Function.Injective x) :
    ∃ (I : Picks n r) (σ : Perm (Fin r)), x = inc I ∘ σ := by
  let I : Picks n r := ⟨Finset.univ.image x, by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]⟩
  have h (i : Fin r) : x i ∈ Set.range (inc I) := by rw [range_inc]; simp [I]
  choose f hf using h
  have inj : Function.Injective f := fun i j e =>
    hx (by rw [← hf i, ← hf j, e])
  exact ⟨I, Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), (funext hf).symm⟩

/-- Antisymmetrization inclusion. -/
def antisym (n r : ℕ) : Matrix (Fin r → Fin n) (Picks n r) R :=
  Matrix.of fun x I =>
    ∑ σ : Perm (Fin r), if x = inc I ∘ σ then ((σ.sign : ℤ) : R) else 0

/-- Tensor power. -/
def copies (r : ℕ) (M : Sq n R) : Matrix (Fin r → Fin n) (Fin r → Fin n) R :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

lemma antisym_inc_perm (I J : Picks n r) (σ : Perm (Fin r)) :
    antisym n r (inc I ∘ σ) J = if I = J then ((σ.sign : ℤ) : R) else 0 := by
  simp [antisym, inc_perm, @and_comm (I = J), ite_and]

lemma antisym_not_inj {x : Fin r → Fin n} (h : ¬ Function.Injective x) (I : Picks n r) :
    antisym n r x I = (0 : R) := by
  apply Finset.sum_eq_zero
  intro σ _
  apply ite_eq_right
  rintro rfl
  exact h ((inc_mono I).injective.comp σ.injective)

lemma sum_antisym (f : (Fin r → Fin n) → R) (I : Picks n r) :
    ∑ x, f x * antisym n r x I =
      ∑ σ : Perm (Fin r), f (inc I ∘ σ) * (σ.sign : ℤ) := by
  simp only [antisym, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma antisym_inc (I J : Picks n r) :
    antisym n r (inc I) J = if I = J then (1 : R) else 0 := by
  simpa using antisym_inc_perm (R := R) I J 1

lemma antisym_cancel {ι : Type} {f g : Matrix (Picks n r) ι R}
    (h : antisym (R := R) n r * f = antisym (R := R) n r * g) : f = g := by
  ext I j
  simpa [Matrix.mul_apply, antisym_inc] using Matrix.ext_iff.mpr h (inc I) j

lemma sign_mul (u : ℤˣ) : ((u : ℤ) : R) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

lemma transpose_antisym :
    (antisym n r)ᵀ * antisym n r = (r.factorial : R) • (1 : Matrix (Picks n r) _ R) := by
  ext I J
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, sum_antisym (fun x => antisym (R := R) n r x I), antisym_inc_perm]
  by_cases h : J = I
  · simp [h, sign_mul, Fintype.card_perm]
  · simp [h, Ne.symm h]

lemma copies_mul_antisym (M : Sq n R) :
    copies r M * antisym (R := R) n r = antisym (R := R) n r * compound r M := by
  ext x J
  rw [Matrix.mul_apply, sum_antisym]
  have e : ∑ σ : Perm (Fin r), copies r M x (inc J ∘ σ) * (σ.sign : ℤ) =
      (M.submatrix x (inc J)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, Matrix.mul_apply]
  by_cases hx : Function.Injective x
  · obtain ⟨I, σ, rfl⟩ := exists_inc_perm hx
    simpa [antisym_inc_perm, compound, Matrix.submatrix_submatrix] using
      (M.submatrix (inc I) (inc J)).det_permute σ
  · simp only [antisym_not_inj hx, zero_mul, Finset.sum_const_zero]
    obtain ⟨i, j, h, hne⟩ := Function.not_injective_iff.mp hx
    exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [h])

lemma pi_delta {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, DecidableEq (T i)]
    [DecidableEq (∀ i, T i)] (x y : ∀ i, T i) :
    (∏ i, if x i = y i then (1 : R) else 0) = if x = y then 1 else 0 := by
  split
  · subst y; simp
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma copies_one : copies r (1 : Sq n R) = 1 := by
  ext x y
  simp [copies, Matrix.one_apply, pi_delta]

lemma copies_mul (M N : Sq n R) : copies r (M * N) = copies r M * copies r N := by
  ext x y
  simp only [copies, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma compound_one : compound r (1 : Sq n R) = 1 := by
  apply antisym_cancel
  rw [← copies_mul_antisym, copies_one, Matrix.one_mul, Matrix.mul_one]

lemma compound_mul (M N : Sq n R) :
    compound r (M * N) = compound r M * compound r N := by
  apply antisym_cancel
  rw [← copies_mul_antisym, copies_mul, Matrix.mul_assoc, copies_mul_antisym,
    ← Matrix.mul_assoc, copies_mul_antisym, Matrix.mul_assoc]

lemma compound_transpose (M : Sq n R) : compound r Mᵀ = (compound r M)ᵀ :=
  Matrix.ext fun I J => (M.submatrix (inc J) (inc I)).det_transpose

lemma map_compound {S : Type} [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (M : Sq n R) : (compound r M).map φ = compound r (M.map φ) :=
  Matrix.ext fun I J => (φ : R →+* S).map_det (M.submatrix (inc I) (inc J))

lemma map_antisym {S : Type} [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (φ : F) : (antisym n r).map φ = antisym n r := by
  ext x I
  simp [antisym, apply_ite φ]

/-- Singletons index the first exterior power. -/
def singlePick : Fin n ≃ Picks n 1 where
  toFun i := ⟨{i}, Finset.card_singleton _⟩
  invFun I := inc I 0
  left_inv i := Finset.mem_singleton.mp (inc_mem (r := 1) ⟨{i}, Finset.card_singleton _⟩ 0)
  right_inv I := Subtype.ext (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (inc_mem I 0)) (by simp [I.property]))

lemma inc_singlePick (i : Fin n) (j : Fin 1) : inc (singlePick i) j = i :=
  Finset.mem_singleton.mp (inc_mem (singlePick i) j)

lemma compound_single (M : Sq n R) (i j : Fin n) :
    compound 1 M (singlePick i) (singlePick j) = M i j := by
  simp [compound, inc_singlePick]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
