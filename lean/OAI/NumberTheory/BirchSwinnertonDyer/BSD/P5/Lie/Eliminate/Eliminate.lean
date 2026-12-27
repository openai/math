module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Multilinear.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Eliminate

open Equiv

variable {R : Type*} [Ring R] {y : Type}

/-! ## Determinants with column commutation -/

def Cross (D : Matrix y y R) : Prop :=
  ∀ i j k l, k ≠ l → Commute (D i k) (D j l)

def term (D : Matrix y y R) (g : y → y) (l : List y) : R :=
  (l.map fun k => D (g k) k).prod

theorem term_congr {D D' : Matrix y y R} {g g' : y → y} {l : List y}
    (h : ∀ k ∈ l, D (g k) k = D' (g' k) k) :
    term D g l = term D' g' l :=
  congrArg _ (List.map_congr_left h)

theorem term_cons (D : Matrix y y R) (g : y → y) (a : y) (l : List y) :
    term D g (a :: l) = D (g a) a * term D g l := by simp [term]

theorem term_mem {D : Matrix y y R} {s : Subring R} (h : Entries (s : Set R) D)
    (g : y → y) (l : List y) : term D g l ∈ s := by
  induction l with
  | nil => simp [term]
  | cons a l ih =>
    rw [term_cons]
    exact mul_mem (h ..) ih

variable [DecidableEq y] {D : Matrix y y R}

theorem term_pull (h : Cross D) (g : y → y) (k : y) (l : List y) (hk : k ∈ l) :
    term D g l = D (g k) k * term D g (l.erase k) := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    rw [term_cons]
    by_cases he : a = k
    · rw [he, List.erase_cons_head]
    rw [List.erase_cons_tail (by simpa), term_cons, ih ((List.mem_cons.mp hk).resolve_left (Ne.symm he)),
      (h _ _ _ _ he).left_comm]

variable [Fintype y]

omit [DecidableEq y] in
def order : List y := List.ofFn (Fintype.equivFin y).symm

omit [DecidableEq y] in
theorem mem_order (k : y) : k ∈ order := by simp [order, Equiv.symm_apply_eq]

omit [DecidableEq y] in
theorem nodup_order : (order : List y).Nodup := by
  simp [order, List.nodup_ofFn, Equiv.injective]

theorem other {a k : y} (ha : a ∈ order.erase k) : a ≠ k :=
  (nodup_order.mem_erase_iff.mp ha).1

def det (D : Matrix y y R) : R :=
  ∑ σ : Perm y, (σ.sign : ℤ) • term D σ order

theorem det_mem {s : Subring R} (h : Entries (s : Set R) D) : det D ∈ s :=
  sum_mem fun _ _ => zsmul_mem (term_mem h ..) _

theorem det_repeat (i j : y) (h : i ≠ j) (he : ∀ k, D i k = D j k) :
    det D = 0 := by
  refine Finset.sum_involution (fun σ _ => swap i j * σ) ?_ ?_ (by simp) ?_
  · intro σ _
    have hc : term D (swap i j * σ : Perm y) order = term D σ order := by
      apply term_congr
      intro k _
      rw [Perm.mul_apply, swap_apply_def]
      split
      · simp_all
      split
      · simp_all
      rfl
    rw [hc, Perm.sign_mul, Perm.sign_swap h]
    simp
  · intro σ _ _ e
    have heq : swap i j = 1 := mul_right_cancel (e.trans (one_mul σ).symm)
    exact h.symm (by simpa using DFunLike.congr_fun heq i)
  · intro σ _
    ext k
    simp

def adj (D : Matrix y y R) : Matrix y y R :=
  Matrix.of fun k j => ∑ σ : Perm y,
    if k = σ.symm j then (σ.sign : ℤ) • term D σ (order.erase k) else 0

theorem adj_mem {s : Subring R} (h : Entries (s : Set R) D) :
    Entries (s : Set R) (adj D) :=
  fun _ _ => sum_mem fun _ _ => by
    split
    · exact zsmul_mem (term_mem h ..) _
    · exact zero_mem _

theorem adj_row (h : Cross D) (i j : y) :
    (D * adj D) i j = det (D.updateRow j (D i)) := by
  rw [Matrix.mul_apply, adj, det]
  simp only [Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let D' := D.updateRow j (D i)
  have hx : Cross D' := by
    intro i j k l ne
    simp only [D', Matrix.updateRow_apply]
    split <;> split <;> exact h _ _ _ _ ne
  rw [Finset.sum_ite_eq', _root_.ite_eq_left (Finset.mem_univ _), term_pull hx _ _ _ (mem_order (σ.symm j))]
  unfold D'
  rw [σ.apply_symm_apply, Matrix.updateRow_self, mul_smul_comm]
  congr 2
  apply term_congr
  intro k hk
  rw [Matrix.updateRow_ne (σ.eq_symm_apply.not.mp (other hk))]

theorem mul_adj (h : Cross D) (i j : y) :
    (D * adj D) i j = if i = j then det D else 0 := by
  rw [adj_row h]
  split
  · rename_i e
    rw [e, Matrix.updateRow_eq_self]
  · rename_i ne
    exact det_repeat i j ne (by intro k; rw [Matrix.updateRow_self, Matrix.updateRow_ne ne])

section
variable {S : Type*} [Ring S] (φ : R →+* S)

omit [DecidableEq y] [Fintype y] in
lemma map_term (g : y → y) (l : List y) :
    φ (term D g l) = term (D.map φ) g l := by
  simp [term, map_list_prod, Function.comp_def]

lemma map_det : φ (det D) = det (D.map φ) := by
  simp only [det, map_sum, map_zsmul, map_term]

lemma map_adj : (adj D).map φ = adj (D.map φ) := by
  ext i j
  simp only [adj, Matrix.map_apply, Matrix.of_apply, map_sum, apply_ite φ,
    map_zero, map_zsmul, map_term]
end

/-- Product in determinant order. -/
def chain (f : y → R) : R := (order.map f).prod

omit [DecidableEq y] in
theorem chain_mem {s : Subring R} {f : y → R} (h : ∀ i, f i ∈ s) :
    chain f ∈ s := by
  apply list_prod_mem
  intro r hr
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp hr
  exact h i

private theorem chain_sum {t : y → Type} [∀ i, Fintype (t i)] (f : ∀ i, t i → R) :
    chain (fun i => ∑ j, f i j) = ∑ c : ∀ i, t i, chain (fun i => f i (c i)) := by
  have e := ((MultilinearMap.mkPiAlgebraFin ℤ _ R).domDomCongr
    (Fintype.equivFin y).symm).map_sum f
  simpa [chain, order, Function.comp_def] using e

omit [DecidableEq y] in
private theorem factor (f g : y → R)
    (cm : ∀ i j, i ≠ j → Commute (g i) (f j)) :
    chain (fun i => f i * g i) = chain f * chain g := by
  unfold chain
  have hn : (order : List y).Nodup := nodup_order
  generalize (order : List y) = l at *
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    have h : Commute (g a) (l.map f).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact cm _ _ (ne_of_mem_of_not_mem hb ha).symm
    simp only [List.map_cons, List.prod_cons, ih hn', mul_assoc]
    rw [h.left_comm]

theorem det_diagonal (f : y → R) :
    det (Matrix.diagonal f) = chain f := by
  rw [det, Fintype.sum_eq_single (1 : Perm y)]
  · simp [term,chain]
  · intro σ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp
      (show (σ : y → y) ≠ id by exact fun e => h (DFunLike.coe_injective e))
    rw [term, List.prod_eq_zero, smul_zero]
    exact List.mem_map.mpr ⟨i, mem_order _, Matrix.diagonal_apply_ne _ hi⟩

omit [DecidableEq y] in
theorem chain_pow (p : R) (k : y → ℕ) :
    chain (fun i => p ^ k i) = p ^ (order.map k).sum := by
  unfold chain
  generalize (order : List y) = l
  induction l with
  | nil => simp
  | cons a l ih => simp [pow_add, ih]

theorem det_combine {t : y → Type} [∀ j, Fintype (t j)]
    (A : ∀ j, Matrix y (t j) R) (L : ∀ j, t j → R)
    (cm : ∀ j k, j ≠ k → ∀ i a b, Commute (A j i a) (L k b))
    (h : ∀ i j, ∑ a, L j a * A j i a = D i j) :
    det D = ∑ c : ∀ j, t j, chain (fun j => L j (c j)) *
      det (Matrix.of (fun i j => A j i (c j))) := by
  simp only [det, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  change chain (fun j => D (σ j) j) = _
  simp_rw [← h]
  rw [chain_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact factor (fun j => L j (c j)) (fun j => A j (σ j) (c j)) (fun j k ne => cm j k ne ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Eliminate
