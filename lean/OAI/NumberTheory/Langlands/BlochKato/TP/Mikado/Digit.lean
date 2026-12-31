module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.ExamTower

/-!
# Scalar columns in nominal amplification

Use one copy of the coefficient (`Unit`) and maps given by a vector.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open CMP Tower Matrix

variable {R : Type} [Ring R]
  {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ} [Fact p.Prime]
  (W : Nominal R) (n : ℕ)

def vec (t : ι → ℤ_[p]) : W.val (digits p n Unit) →ₗ[R] W.val (digits p n ι) :=
  W.map (digits.mat n (of fun i _ => t i))

def scalar (a : ℤ_[p]) : Module.End R (W.val (digits p n Unit)) :=
  vec W n (fun _ => a)

def firstPick (i : ι) : (digits p n ι) →+ (digits p n Unit) where
  toFun t _ := t i
  map_add' _ _ := rfl
  map_zero' := rfl

lemma lc_vec : IsLocallyConstant (vec (ι := ι) (p := p) W n) := by
  have c : Continuous (fun t : ι → ℤ_[p] => of fun i (_ : Unit) => t i) :=
    continuous_matrix fun i _ => continuous_apply i
  exact ((digits.locallyConstant_mat n).comp_continuous c).comp W.map

variable {W} (e : W.Exact)
include e

lemma vec_add (t s : ι → ℤ_[p]) : vec W n (t+s) = vec W n t + vec W n s := by
  refine LinearMap.ext fun x => ?_
  rw [vec, vec, vec, LinearMap.add_apply, ← e.add]
  congr 2
  exact AddMonoidHom.ext (digits.mat_add (of fun i _ => t i) (of fun i _ => s i))

lemma vec_zero : vec W n (0 : ι → ℤ_[p]) = 0 := by
  simpa using vec_add n e 0 (0 : ι → ℤ_[p])

lemma vec_sub (t s : ι → ℤ_[p]) : vec W n (t-s) = vec W n t - vec W n s := by
  rw [eq_sub_iff_add_eq, ← vec_add n e, sub_add_cancel]

lemma vec_mat (A : Matrix ι κ ℤ_[p]) (t : κ → ℤ_[p]) (x) :
    vec W n (A *ᵥ t) x = W.map (digits.mat n A) (vec W n t x) := by
  unfold vec
  rw [← e.comp]
  congr 2
  exact AddMonoidHom.ext (digits.mat_mul A (of fun i _ => t i))

lemma vec_pick (i : ι) (t : ι → ℤ_[p]) (x) :
    W.map (firstPick n i) (vec W n t x) = scalar W n (t i) x := by
  rw [vec, ← e.comp]
  rfl

lemma vec_smul (a : ℤ_[p]) (t : ι → ℤ_[p]) (x) :
    vec W n (a • t) x = vec W n t (scalar W n a x) := by
  have h : a • t = (of fun i (_ : Unit) => t i) *ᵥ (fun _ => a) := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [h, vec_mat n e]
  rfl

def action : ℤ_[p] →+* Module.End R (W.val (digits p n Unit)) where
  toFun := scalar W n
  map_zero' := vec_zero n e
  map_add' a b := vec_add n e (fun _ => a) (fun _ => b)
  map_one' := LinearMap.ext fun x => by
    have h : (of fun _ _ => 1) = (1 : Matrix Unit Unit ℤ_[p]) := by
      ext i j; cases i; cases j; simp
    have id : digits.mat n (1 : Matrix Unit Unit ℤ_[p]) = AddMonoidHom.id _ :=
      AddMonoidHom.ext (digits.mat_one)
    rw [scalar, vec, h, id, e.id]; rfl
  map_mul' a b := LinearMap.ext fun x => by
    rw [mul_comm]
    exact vec_smul n e b (fun _ => a) x

variable {n}

lemma down_vec {m} (h : m ≤ n) (t : ι → ℤ_[p]) (x) :
    W.map (digits.down p ι h) (vec W n t x) =
      vec W m t (W.map (digits.down p Unit h) x) := by
  rw [vec, vec, ← e.comp, ← e.comp]
  congr 2
  exact AddMonoidHom.ext (digits.down_mat _ h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
