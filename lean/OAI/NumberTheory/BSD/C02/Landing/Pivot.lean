module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Landing.Pivot
open Matrix

variable {K : Type} [Field K]

variable {m n : Type}

def Small (v : AbsoluteValue K ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, v (A i j) ≤ 1

variable {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
variable {A B : Matrix m n K}

include hv in
private theorem sum_small {s : Finset n} {f : n → K} (h : ∀ i ∈ s, v (f i) ≤ 1) :
    v (∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv ..).trans (max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj]))))

include hv in
theorem Small.mul {k : Type} [Fintype n] {D : Matrix n k K}
    (h : Small v A) (h' : Small v D) : Small v (A * D) := by
  intro i j
  rw [mul_apply]
  apply sum_small hv
  intro l _
  rw [v.map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (h i l)).trans (h' l j)

include hv in
theorem Small.add (h : Small v A) (h' : Small v B) : Small v (A+B) :=
  fun i j => (hv ..).trans (max_le (h i j) (h' i j))

theorem Small.neg (h : Small v A) : Small v (-A) :=
  fun i j => (v.map_neg _).trans_le (h i j)

theorem small_one (v : AbsoluteValue K ℝ) [DecidableEq n] :
    Small v (1 : Matrix n n K) := by
  intro i j
  rw [one_apply]
  split <;> simp

variable [Fintype n] [DecidableEq n]

/-- A matrix unit integral in both directions. -/
def Good (v : AbsoluteValue K ℝ) (P : (Matrix n n K)ˣ) : Prop :=
  Small v (P : Matrix n n K) ∧ Small v (↑(P⁻¹) : Matrix n n K)

theorem good_one (v : AbsoluteValue K ℝ) : Good v (1 : (Matrix n n K)ˣ) :=
  ⟨small_one v, small_one v⟩

include hv in
theorem Good.mul {P Q : (Matrix n n K)ˣ} (hp : Good v P) (hq : Good v Q) :
    Good v (P * Q) :=
  ⟨hp.1.mul hv hq.1, hq.2.mul hv hp.2⟩

private def Clean (s : Finset n) (M : Matrix n n K) : Prop :=
  ∀ i j, i ≠ j → M i j ≠ 0 → i ∈ s ∧ j ∈ s

omit [Fintype n] [DecidableEq n] in
private theorem Clean.transpose {s : Finset n} {M : Matrix n n K} (h : Clean s M) :
    Clean s Mᵀ :=
  fun i j hij hn => (h j i hij.symm hn).symm

private theorem swap (v : AbsoluteValue K ℝ)
    {s : Finset n} {M : Matrix n n K} (hc : Clean s M)
    {e : Equiv.Perm n} (he : ∀ k, k ∉ s → e k = k) :
    ∃ P : (Matrix n n K)ˣ, Good v P ∧ Clean s (P.val * M) ∧
      ∀ i j, (P.val * M) i j = M (e i) j := by
  let P (g : Equiv.Perm n) := (1 : Matrix n n K).submatrix g id
  have hp g (N : Matrix n n K) i j : (P g * N) i j = N (g i) j := by
    simp [P, mul_apply, one_apply]
  have hs g : Small v (P g) := fun i j => small_one v (g i) j
  have hi (g : Equiv.Perm n) : P g * P g.symm = 1 := by
    ext i j
    rw [hp]
    change (1 : Matrix n n K) (g.symm (g i)) j = _
    rw [Equiv.symm_apply_apply]
  refine ⟨⟨P e, P e.symm, hi e, hi e.symm⟩, ⟨hs e, hs e.symm⟩, ?_, hp e M⟩
  change Clean s (P e * M)
  intro i j hij h
  rw [hp] at h
  have hi' : i ∈ s := by
    by_contra hi'
    rw [he i hi'] at h
    exact hi' (hc i j hij h).1
  refine ⟨hi', ?_⟩
  by_contra hj
  rw [← he j hj] at h
  exact hj (he j hj ▸ (hc _ _ (e.injective.ne hij) h).2)

include hv in
private theorem clearCol {s : Finset n} {M : Matrix n n K} (hc : Clean s M)
    {k : n} (hk : k ∈ s) (hp : M k k ≠ 0)
    (h : ∀ i ∈ s, v (M i k) ≤ v (M k k)) :
    ∃ P : (Matrix n n K)ˣ, Good v P ∧ Clean s (P.val * M) ∧
      (∀ j, (P.val * M) k j = M k j) ∧
      (∀ i, i ≠ k → (P.val * M) i k = 0) := by
  let c (i : n) := if i = k then 0 else -(M i k / M k k)
  let N : Matrix n n K := of fun i j => if j = k then c i else 0
  have hN (X : Matrix n n K) i j : (N * X) i j = c i * X k j := by
    simp [N, mul_apply]
  have hNN : N * N = 0 := by
    ext i j
    rw [hN]
    simp [N,c]
  have supp (i) (hi : c i ≠ 0) : i ∈ s := by
    by_cases e : i = k
    · exact e.symm ▸ hk
    exact (hc i k e (by intro hz; exact hi (by simp [c,hz]))).1
  have hs : Small v N := by
    intro i j
    simp only [N, of_apply]
    split
    · by_cases hi : c i = 0
      · simp [hi]
      dsimp only [c]
      split
      · simp
      rw [v.map_neg, map_div₀, div_le_one (v.pos hp)]
      exact h i (supp _ hi)
    · simp
  let P : (Matrix n n K)ˣ :=
    ⟨1 + N, 1 + -N, by simp [add_mul, mul_add, hNN], by simp [add_mul, mul_add, hNN]⟩
  have hPM i j : (P.val * M) i j = M i j + c i * M k j := by
    simp [P, add_mul, hN]
  refine ⟨P, ⟨(small_one v).add hv hs, (small_one v).add hv hs.neg⟩, ?_, ?_, ?_⟩
  · intro i j hij hn
    by_cases e : M i j = 0
    · rw [hPM, e, zero_add] at hn
      obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn
      refine ⟨supp i h1, ?_⟩
      by_cases hj : k = j
      · exact hj ▸ hk
      · exact (hc _ _ hj h2).2
    · exact hc i j hij e
  · intro j
    rw [hPM]; simp [c]
  · intro i hi
    rw [hPM]; simp [c, hi, div_mul_cancel₀ _ hp]

private def tr (Q : (Matrix n n K)ˣ) : (Matrix n n K)ˣ :=
  ⟨Q.valᵀ, Q.invᵀ, by rw [← transpose_mul, Q.inv_val, transpose_one],
    by rw [← transpose_mul, Q.val_inv, transpose_one]⟩

include hv in
private theorem clearPair {s : Finset n} {M : Matrix n n K} (hc : Clean s M)
    {k : n} (hk : k ∈ s) (hp : M k k ≠ 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, v (M i j) ≤ v (M k k)) :
    ∃ P Q : (Matrix n n K)ˣ, Good v P ∧ Good v Q ∧
      Clean (s.erase k) (P.val * M * Q.val) := by
  obtain ⟨P,hP,hN,hr,hc'⟩ := clearCol hv hc hk hp (fun i hi => h i hi k hk)
  obtain ⟨Q,hQ,hL,hc'',hr'⟩ :=
    clearCol hv hN.transpose hk (by rw [transpose_apply, hr]; exact hp)
      (fun j hj => by rw [transpose_apply, transpose_apply, hr, hr]; exact h k hk j hj)
  refine ⟨P, tr Q, hP, ⟨fun i j => hQ.1 j i, fun i j => hQ.2 j i⟩, ?_⟩
  have ht : Clean (s.erase k) (Q.val * (P.val * M)ᵀ) := by
    intro i j hij hn
    obtain ⟨hi,hj⟩ := hL _ _ hij hn
    refine ⟨Finset.mem_erase.mpr ⟨?_,hi⟩, Finset.mem_erase.mpr ⟨?_,hj⟩⟩
    · rintro rfl; exact hn ((hc'' j).trans (hc' j hij.symm))
    · rintro rfl; exact hn (hr' i hij)
  change Clean _ (_ * Q.valᵀ)
  simpa only [transpose_mul (Q.val) _, transpose_transpose] using ht.transpose

include hv in
private theorem diag_aux (s : Finset n) (M : Matrix n n K) (hc : Clean s M) :
    ∃ P Q : (Matrix n n K)ˣ, Good v P ∧ Good v Q ∧
      ∃ d, P.val * M * Q.val = diagonal d := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    by_cases e : ∀ i j, i ≠ j → M i j = 0
    · refine ⟨1,1, good_one v, good_one v, M.diag, ?_⟩
      simp only [Units.val_one, one_mul, mul_one]
      ext i j
      rw [diagonal_apply]
      split
      · subst j; rfl
      · exact e i j ‹_›
    push Not at e
    obtain ⟨i,j,hij,hne⟩ := e
    have hmem : (i,j) ∈ s ×ˢ s := Finset.mem_product.mpr (hc i j hij hne)
    obtain ⟨⟨r,k⟩,hm,hmax⟩ := Finset.exists_max_image (s ×ˢ s)
      (fun p => v (M p.1 p.2)) ⟨(i,j),hmem⟩
    obtain ⟨hr,hk⟩ : r ∈ s ∧ k ∈ s := Finset.mem_product.mp hm
    have fixOut x (hx : x ∉ s) : Equiv.swap k r x = x :=
      Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx hk) (by rintro rfl; exact hx hr)
    obtain ⟨P,hP,hN,hrow⟩ := swap v hc fixOut
    have pivot : (P.val * M) k k = M r k := by rw [hrow, Equiv.swap_apply_left]
    obtain ⟨R,Q,hR,hQ,hL⟩ := clearPair hv hN hk
      (by rw [pivot]; exact v.pos_iff.mp ((v.pos hne).trans_le (hmax (i,j) hmem)))
      (by
        intro x hx y hy
        rw [pivot, hrow]
        have hx' : Equiv.swap k r x ∈ s := by
          by_contra hn
          exact hn ((Equiv.swap k r).injective (fixOut _ hn) |>.symm ▸ hx)
        exact hmax (Equiv.swap k r x, y) (Finset.mem_product.mpr ⟨hx',hy⟩))
    obtain ⟨T,S,hT,hS,d,hd⟩ := ih _ (Finset.erase_ssubset hk) _ hL
    refine ⟨T * R * P, Q * S, (hT.mul hv hR).mul hv hP, hQ.mul hv hS, d, ?_⟩
    simpa only [Units.val_mul, mul_assoc] using hd

/-- Diagonalization of an integral square. -/
structure Split (v : AbsoluteValue K ℝ) (M : Matrix n n K) where
  P : (Matrix n n K)ˣ
  Q : (Matrix n n K)ˣ
  left : Good v P
  right : Good v Q
  d : n → K
  eqn : P.val * M * Q.val = diagonal d
  small (i) : v (d i) ≤ 1

include hv in
theorem exists_split {M : Matrix n n K} (hM : Small v M) : Nonempty (Split v M) := by
  obtain ⟨P,Q,hP,hQ,d,hd⟩ := diag_aux hv Finset.univ M (by simp [Clean])
  have h := (hP.1.mul hv hM).mul hv hQ.1
  rw [hd] at h
  exact ⟨⟨P,Q,hP,hQ,d,hd, fun i => by simpa using h i i⟩⟩

include hv in
theorem Small.det {M : Matrix n n K} (hM : Small v M) : v M.det ≤ 1 := by
  rw [det_apply]
  apply sum_small hv
  intro σ _
  have h : v (∏ i, M (σ i) i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) (fun i _ => hM _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
  · simpa [hσ] using h
  · simpa [hσ,v.map_neg] using h

variable {M : Matrix n n K} [DecidableEq K]

theorem Split.rank (s : Split v M) :
    Fintype.card {i // s.d i ≠ 0} = M.rank := by
  rw [← rank_diagonal, ← s.eqn, rank_mul_eq_left_of_isUnit_det,
    rank_mul_eq_right_of_isUnit_det]
  · exact (isUnit_iff_isUnit_det _).mp s.P.isUnit
  · exact (isUnit_iff_isUnit_det _).mp s.Q.isUnit

omit [DecidableEq K] in
theorem Split.factor (s : Split v M) :
    M = s.P.inv * diagonal s.d * s.Q.inv := by
  rw [← s.eqn, ← mul_assoc s.P.inv, ← mul_assoc s.P.inv, s.P.inv_val,
    one_mul, mul_assoc, s.Q.val_inv, mul_one]

include hv in
/-- The product of nonzero diagonal entries bounds every maximal-size minor. -/
theorem Split.bound (s : Split v M) {J : Type} [Fintype J] [DecidableEq J]
    (h : Fintype.card J = M.rank) (r c : J → n) :
    v (M.submatrix r c).det ≤ ∏ i : {i // s.d i ≠ 0}, v (s.d i) := by
  let e : J ≃ {i // s.d i ≠ 0} := Fintype.equivOfCardEq (h.trans s.rank.symm)
  let f (j : J) := (e j).val
  let U := s.P.inv.submatrix r f
  let V := s.Q.inv.submatrix f c
  have hU : Small v U := fun i j => s.left.2 (r i) (f j)
  have hV : Small v V := fun i j => s.right.2 (f i) (c j)
  have fact : M.submatrix r c = U * diagonal (s.d ∘ f) * V := by
    ext i j
    have eij := congrArg (fun X : Matrix n n K => X (r i) (c j)) s.factor
    rw [submatrix_apply, eij, mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [mul_diagonal]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => s.d x ≠ 0)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {x // ¬ s.d x ≠ 0})), add_zero]
    · exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    · intro x _
      simp [not_not.mp x.2]
  rw [fact, det_mul, det_mul, v.map_mul, v.map_mul]
  refine (mul_le_of_le_one_right (mul_nonneg (v.nonneg _) (v.nonneg _)) (hV.det hv)).trans ?_
  refine (mul_le_of_le_one_left (v.nonneg _) (hU.det hv)).trans ?_
  rw [det_diagonal, map_prod]
  exact le_of_eq (Fintype.prod_equiv e _ _ (fun _ => rfl))

end OAI.NumberTheory.BSD.C02.Landing.Pivot
