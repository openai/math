module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Matrix slots in finite tensor powers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket

open Matrix

abbrev Mat (I : Type) (A : Type*) := Matrix I I A

variable {I J κ : Type}

section Gift

variable (s : I × κ ↪ J) {A : Type*} [Ring A]
variable [DecidableEq J]

def inc (h : κ) : Matrix J I A :=
  of fun j i => if j = s (i,h) then 1 else 0

def proj (h : κ) : Matrix I J A := (inc s h)ᵀ

lemma pick_col [Fintype J] {K : Type} (h : κ) (m : Matrix K J A) (k i) :
    (m * inc (A := A) s h) k i = m k (s (i,h)) := by simp [Matrix.mul_apply,inc]

lemma proj_inc [Fintype J] [DecidableEq κ] [DecidableEq I] (h k : κ) :
    (proj s h * inc s k : Mat I A) = if h = k then 1 else 0 := by
  ext i j
  rw [pick_col]
  by_cases hij : i=j <;> by_cases he : h=k <;>
    simp [proj,inc,hij,he,Ne.symm,one_apply]

variable [Fintype κ] [Fintype I]

def gift (m : Mat I A) : Mat J A :=
  ∑ h : κ, inc s h * m * proj s h

variable [Fintype J]

lemma gift_inc (m : Mat I A) (h : κ) : gift s m * inc s h = inc s h * m := by
  classical
  rw [gift,Matrix.sum_mul,Finset.sum_eq_single_of_mem h (Finset.mem_univ _)]
  · rw [Matrix.mul_assoc,proj_inc,_root_.ite_eq_left rfl,Matrix.mul_one]
  · intro k _ hk
    rw [Matrix.mul_assoc,proj_inc,_root_.ite_eq_right hk,Matrix.mul_zero]

lemma gift_apply [DecidableEq κ] (m : Mat I A) (h k : κ) (i j : I) :
    gift s m (s (i,h)) (s (j,k)) = if h = k then m i j else 0 := by
  classical
  rw [← pick_col s k (gift s m),gift_inc]
  by_cases he : h=k <;> simp [Matrix.mul_apply,inc,he]

lemma gift_one [DecidableEq I] (hs : Function.Surjective s) :
    gift s (1 : Mat I A) = 1 := by
  classical
  ext i j
  obtain ⟨⟨i,h⟩,rfl⟩ := hs i
  obtain ⟨⟨j,k⟩,rfl⟩ := hs j
  by_cases he : h=k <;> simp [gift_apply,one_apply,he]

end Gift

section Tensor

open Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type}

abbrev Box (S : ι → Type) := ∀ i, S i
abbrev Rest (S : ι → Type) (i : ι) := ∀ j : {j // j ≠ i}, S j

def slot (S : ι → Type) (i : ι) : S i × Rest S i ↪ Box S :=
  (Equiv.piSplitAt i S).symm.toEmbedding

variable [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {A : Type*} [Ring A]

omit [∀ i, DecidableEq (S i)] in
lemma card_box (i : ι) :
    Fintype.card (Box S) = Fintype.card (S i) * Fintype.card (Rest S i) :=
  (Fintype.card_congr (Equiv.piSplitAt i S)).trans (Fintype.card_prod ..)

abbrev amp (i : ι) (m : Mat (S i) A) : Mat (Box S) A := gift (slot S i) m

lemma amp_apply (i : ι) (m : Mat (S i) A) (x y : Box S) :
    amp i m x y = if (∀ k, k ≠ i → x k = y k) then m (x i) (y i) else 0 := by
  let r (x : Box S) : Rest S i := fun k => x k
  have h (x : Box S) : slot S i (x i, r x) = x := (Equiv.piSplitAt i S).symm_apply_apply x
  unfold amp
  conv_lhs => rw [← h x,← h y,gift_apply]
  simp [r,funext_iff]

variable {i j : ι}

lemma amp_pair (h : i ≠ j) (m : Mat (S i) A) (n : Mat (S j) A) (x y : Box S) :
    (amp i m * amp j n) x y =
      if (∀ k, k ≠ i → k ≠ j → x k = y k)
      then m (x i) (y i) * n (x j) (y j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (update x i (y i)) (Finset.mem_univ _)]
  · rw [amp_apply,amp_apply,_root_.ite_eq_left (fun k hk => (update_of_ne hk ..).symm),
      update_self,update_of_ne h.symm]
    simp only [mul_ite,mul_zero]
    congr 1
    apply propext
    constructor
    · intro e k hi hj
      rw [← e k hj,update_of_ne hi]
    · intro e k hj
      by_cases hi : k=i
      · subst k; rw [update_self]
      · rw [update_of_ne hi,e k hi hj]
  · intro z _ hz
    rw [amp_apply,amp_apply]
    split_ifs with hi hj
    · exfalso; apply hz; funext k
      by_cases he : k=i
      · subst k; rw [update_self,hj i h]
      · rw [update_of_ne he,hi k he]
    all_goals simp

lemma commute_amp (h : i ≠ j) {m : Mat (S i) A} {n : Mat (S j) A}
    (hc : ∀ k l u v, Commute (m k l) (n u v)) : Commute (amp i m) (amp j n) := by
  show _ * _ = _ * _
  ext x y
  rw [amp_pair h,amp_pair h.symm,(hc ..).eq]
  congr 1
  exact propext ⟨fun h k hi hj => h k hj hi,fun h k hi hj => h k hj hi⟩

end Tensor

open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι}

abbrev RestTwo (S : ι → Type) (i j : ι) := ∀ k : {k // k ≠ i ∧ k ≠ j}, S k

def couple (S : ι → Type) (h : i ≠ j) :
    Box S ≃ (S i × S j) × RestTwo S i j where
  toFun x := ((x i,x j),fun k => x k)
  invFun y k :=
    if a : k = i then a.symm ▸ y.1.1
    else if b : k = j then b.symm ▸ y.1.2
    else y.2 ⟨k,a,b⟩
  left_inv x := by
    funext k
    dsimp
    split_ifs <;> subst_vars <;> rfl
  right_inv y := by
    refine Prod.ext ?_ ?_
    · simp [h.symm]
    · funext k; simp [k.prop]

variable {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

lemma couple_amp {A : Type*} [Ring A] (h : i ≠ j) (m : Mat (S i) A) (n : Mat (S j) A) :
    gift (couple S h).symm.toEmbedding (m ⊗ₖ n) = amp i m * amp j n := by
  ext x y : 2
  rw [amp_pair h]
  let r (x : Box S) : RestTwo S i j := fun k => x k
  have e (x) : (couple S h).symm.toEmbedding ((x i,x j),r x) = x :=
    (couple S h).symm_apply_apply x
  conv_lhs => rw [← e x, ← e y, gift_apply]
  simp [r,funext_iff]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Basket
