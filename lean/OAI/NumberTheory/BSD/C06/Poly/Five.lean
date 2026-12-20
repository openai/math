module

public import OAI.NumberTheory.BSD.C06.Poly.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.BSD.C06.Poly.Calc
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.EP
open Equiv

variable {I : Type*} [DecidableEq I] {i j k : I}

def symThree (f : Perm I → Op) (i j k : I) : Op :=
  (f 1 + f (swap i j * swap j k) + f (swap j k * swap i j)) +
    (f (swap i j) + f (swap i k) + f (swap j k))

lemma symThree_mul (f : Perm I → Op) (i j k : I) (z : Op) :
    symThree (fun σ => f σ * z) i j k = symThree f i j k * z := by
  simp only [symThree, add_mul]

lemma symThree_sum {α : Type*} (s : Finset α) (f : α → Perm I → Op) (i j k : I) :
    symThree (fun σ => ∑ a ∈ s, f a σ) i j k = ∑ a ∈ s, symThree (f a) i j k := by
  simp only [symThree, Finset.sum_add_distrib]

lemma symThree_congr {f g : Perm I → Op} (h : ∀ σ, (∀ l ∉ ({i,j,k} : Finset I), σ l = l) →
    f σ = g σ) : symThree f i j k = symThree g i j k := by
  unfold symThree
  rw [h 1, h (swap i j * swap j k), h (swap j k * swap i j),
    h (swap i j), h (swap i k), h (swap j k)]
  all_goals
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [swap_apply_def, hl]

variable {c d : Color}

lemma triple {u v w x y z : MarkRow} (hu : RealRow c u) (hv : RealRow c v) (hw : RealRow c w)
    (hx : RealRow c x) (hy : RealRow c y) (hz : RealRow c z) :
    (e u x * e v y * e w z + e u y * e v z * e w x + e u z * e v x * e w y) +
    (e u y * e v x * e w z + e u z * e v y * e w x + e u x * e v z * e w y) = 0 := by
  -- expand three Plücker relations on u,v, residual one on w.
  linear_combination
    e w z * plucker hu hv hx hy + e w x * plucker hu hv hy hz + e w y * plucker hu hv hx hz -
    e u v * plucker hw hx hy hz

variable {a b x y : I → MarkRow}

lemma symThree_trip (ha : ∀ l, RealRow c (a l)) (hx : ∀ l, RealRow c (x l))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symThree (fun σ =>
      e (a i) (x (σ i)) * e (a j) (x (σ j)) * e (a k) (x (σ k))) i j k = 0 := by
  have fix_i := swap_apply_of_ne_of_ne hij hik
  have fix_j := swap_apply_of_ne_of_ne hij.symm hjk
  have fix_k := swap_apply_of_ne_of_ne hik.symm hjk.symm
  simp only [symThree, Perm.one_apply, Perm.mul_apply, swap_apply_left, swap_apply_right,
    fix_i, fix_j, fix_k]
  exact triple (ha i) (ha j) (ha k) (hx i) (hx j) (hx k)

variable [Fintype I]

lemma symThree_prod (ha : ∀ l, RealRow c (a l)) (hx : ∀ l, RealRow c (x l))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symThree (fun σ => ∏ l, e (a l) (x (σ l))) i j k = 0 := by
  let s : Finset I := {i,j,k}
  let z := ∏ l ∈ sᶜ, e (a l) (x l)
  have fac (σ : Perm I) (hσ : ∀ l ∉ s, σ l = l) :
      ∏ l, e (a l) (x (σ l)) =
        (e (a i) (x (σ i)) * e (a j) (x (σ j)) * e (a k) (x (σ k))) * z := by
    rw [← Finset.prod_mul_prod_compl s]
    apply congrArg₂ (· * ·)
    · simp [s, hij, hik, hjk, mul_assoc]
    · exact Finset.prod_congr rfl fun l hl => by rw [hσ l (Finset.mem_compl.mp hl)]
  rw [symThree_congr fac, symThree_mul, symThree_trip ha hx hij hik hjk, zero_mul]

def delta (a b x y : I → MarkRow) : Op :=
  (Matrix.of fun r l => e (a r) (x l) * e (b r) (y l)).det

lemma delta_sum (a b x y : I → MarkRow) :
    delta a b x y = ∑ τ : Perm I,
      (∏ l, e (a (τ l)) (x l)) *
      (((Perm.sign τ : ℤ) : Op) * ∏ l, e (b (τ l)) (y l)) := by
  simp only [delta, Matrix.det_apply', Matrix.of_apply, Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma symThree_delta (ha : ∀ l, RealRow c (a l)) (hx : ∀ l, RealRow c (x l))
    (b y : I → MarkRow) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    symThree (fun σ => delta a b (x ∘ σ) y) i j k = 0 := by
  simp only [delta_sum, Function.comp_apply]
  rw [symThree_sum]
  apply Finset.sum_eq_zero
  intro τ _
  rw [symThree_mul, symThree_prod (fun l => ha (τ l)) hx hij hik hjk, zero_mul]

lemma delta_rotate (a b x y : I → MarkRow) (σ : Perm I) :
    delta b a (y ∘ σ) x =
      ((Perm.sign σ : ℤ) : Op) * delta a b (x ∘ (σ⁻¹ : Perm I)) y := by
  unfold delta
  rw [← Matrix.det_permute']
  congr 1
  ext r l : 1
  simp [mul_comm]

lemma triangle {f : Perm I → Op} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : symThree f i j k = 0)
    (hm : symThree (fun σ => ((Perm.sign σ : ℤ) : Op) * f σ⁻¹) i j k = 0) :
    f (swap i j) + f (swap i k) + f (swap j k) = 0 := by
  unfold symThree at hp hm
  simp only [map_one, map_mul, Perm.sign_swap hij, Perm.sign_swap hik, Perm.sign_swap hjk,
    one_mul, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    neg_mul, inv_one, mul_inv_rev, swap_inv] at hm
  apply (nsmul_right_inj (by decide : 2 ≠ 0)).mp
  rw [smul_zero, two_smul]
  linear_combination hp - hm

lemma k_five (g : Fin 5 → Fin 5 → Op)
    (h : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      g i j + g i k + g j k = 0) :
    g 0 1 = 0 := by
  have t (i j k : Fin 5) (hijk : i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
    h i j k hijk.1 hijk.2.1 hijk.2.2
  apply (nsmul_right_inj (by decide : 6 ≠ 0)).mp
  rw [smul_zero, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination
    2 * t 0 1 2 (by decide) + 2 * t 0 1 3 (by decide) + 2 * t 0 1 4 (by decide)
    - t 0 2 3 (by decide) - t 0 2 4 (by decide) - t 0 3 4 (by decide)
    - t 1 2 3 (by decide) - t 1 2 4 (by decide) - t 1 3 4 (by decide)
    + 2 * t 2 3 4 (by decide)

lemma edge_zero {f : Perm I → Op} (l : Fin 5 ↪ I)
    (hp : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → symThree f i j k = 0)
    (hm : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      symThree (fun σ => ((Perm.sign σ : ℤ) : Op) * f σ⁻¹) i j k = 0) :
    f (swap (l 0) (l 1)) = 0 := by
  apply k_five (fun i j => f (swap (l i) (l j)))
  intro i j k hij hik hjk
  replace hij := l.injective.ne hij
  replace hik := l.injective.ne hik
  replace hjk := l.injective.ne hjk
  exact triangle hij hik hjk (hp _ _ _ hij hik hjk) (hm _ _ _ hij hik hjk)

/-- Five-by-five determinant vanishing of bracket products. -/
public theorem det_e_mul_e (ha : ∀ r, RealRow c (a r)) (hb : ∀ r, RealRow d (b r))
    (hx : ∀ r, RealRow c (x r)) (hy : ∀ r, RealRow d (y r)) (h : 5 ≤ Fintype.card I) :
    (Matrix.of fun r l => e (a r) (x l) * e (b r) (y l)).det = 0 := by
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 5)
    (by rwa [Fintype.card_fin] : Fintype.card (Fin 5) ≤ Fintype.card I)
  let x' := x ∘ swap (l 0) (l 1)
  have hx' : ∀ r, RealRow c (x' r) := fun _ => hx _
  change delta a b x y = 0
  rw [show x = x' ∘ swap (l 0) (l 1) from funext fun _ => by simp [x', swap_apply_self]]
  refine edge_zero (f := fun σ => delta a b (x' ∘ σ) y) l
    (fun _ _ _ => symThree_delta ha hx' b y) ?_
  intro i j k
  simp_rw [← delta_rotate]
  exact symThree_delta hb hy a x'

/-! ## Extracting the sparse terms -/

omit [Fintype I] in
lemma sparse_perm (σ : Perm (Option I))
    (h : ∀ i j : I, σ (some i) = some j → i = j) :
    σ = swap none (σ none) := by
  -- Entries not sent to none agree, hence all.
  let τ := swap none (σ none)
  have hpoint (i : Option I) : σ i ≠ none → σ i = τ i := by
    cases i with
    | none => exact fun _ => (swap_apply_left ..).symm
    | some i =>
      intro hi
      cases eq : σ (some i) with
      | none => exact (hi eq).elim
      | some j =>
        obtain rfl := h i j eq
        have ne : some i ≠ σ none := eq ▸ σ.injective.ne (by simp)
        exact (swap_apply_of_ne_of_ne (by simp) ne).symm
  apply Equiv.ext
  intro i
  change σ i = τ i
  by_cases hi : σ i = none
  · by_cases hj : τ i = none
    · exact hi.trans hj.symm
    obtain ⟨j, he⟩ := σ.surjective (τ i)
    obtain rfl : j = i := τ.injective ((hpoint j (he ▸ hj)).symm.trans he)
    exact he
  · exact hpoint i hi

open Finset

lemma sparse_sum (f : Perm (Option I) → ℝ)
    (h : ∀ σ, ∀ i j : I, σ (some i) = some j → i ≠ j → f σ = 0) :
    ∑ σ, f σ = f 1 + ∑ i, f (swap none (some i)) := by
  classical
  let p : Option I → Perm (Option I) := swap none
  have hp : Function.Injective p := by
    intro i j he
    simpa only [p, swap_apply_left] using DFunLike.congr_fun he none
  rw [← sum_subset (subset_univ (univ.image p)), sum_image hp.injOn, Fintype.sum_option,
    show p none = 1 from swap_self _]
  intro σ _ hs
  by_contra hf
  have e : σ = p (σ none) := sparse_perm σ (fun i j he =>
    of_not_not fun ne => hf (h σ i j he ne))
  exact hs (mem_image.mpr ⟨_, mem_univ _, e.symm⟩)

variable {R : Type*} [CommRing R]

lemma sparse_prod (M : Matrix (Option I) (Option I) R) (i : I) :
    ∏ l, M (swap none (some i) l) l =
      M (some i) none * M none (some i) * ∏ j ∈ univ.erase i, M (some j) (some j) := by
  rw [Fintype.prod_option, swap_apply_left, ← mul_prod_erase _ _ (mem_univ i),
    swap_apply_right, ← mul_assoc]
  refine congrArg (_ * ·) (prod_congr rfl fun j hj => ?_)
  rw [swap_apply_of_ne_of_ne (by simp) (by simpa using (mem_erase.mp hj).1)]

/-- Determinant vanishing read through an additive map, if terms using an
off-diagonal entry away from the distinguished row and column do not
contribute. -/
public lemma sparse_det (L : R →+ ℝ) (M : Matrix (Option I) (Option I) R)
    (hz : M.det = 0)
    (h : ∀ σ : Perm (Option I), ∀ i j : I, σ (some i) = some j → i ≠ j →
      L (∏ l, M (σ l) l) = 0) :
    L (M none none * ∏ i, M (some i) (some i)) =
      ∑ i, L (M (some i) none * M none (some i) * ∏ j ∈ univ.erase i, M (some j) (some j)) := by
  have hd : L M.det = 0 := by rw [hz, map_zero]
  rw [Matrix.det_apply', map_sum] at hd
  simp only [← zsmul_eq_mul, map_zsmul] at hd
  rw [sparse_sum] at hd
  · simp only [map_one, Units.val_one, one_smul, Perm.one_apply,
      fun i : I => Perm.sign_swap (show none ≠ some i by simp),
      Units.val_neg, neg_smul, sum_neg_distrib, sparse_prod] at hd
    rw [Fintype.prod_option] at hd
    exact sub_eq_zero.mp hd
  · intro σ i j he ne
    rw [h σ i j he ne, smul_zero]

end OAI.NumberTheory.BSD.EP
