module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawX
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-!
# Approximate triangle inequality from raw volume laws

Backing the triangle inequality is the degeneration

```
[[X,Y,0,0],[0,0,Y,Z]]  ->  [[X,Y,Y,Z],[0,0,Y,Z]]
  -> [[X,Z,0],[0,Z,Y]] ->  [[X,Z,0],[0,0,Y]]
```

(row shear; column compression; face).
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
open Tensor
open scoped Classical
set_option autoImplicit false

variable {F : Type} [Field F]
    {R B C D E : Type}

open Tri

private def middle (X : Tri F R B C) (Y : Tri F R B D) (Z : Tri F R B E) :
    Tri F (R ⊕ R) B ((C ⊕ E) ⊕ D) where
  mat := Matrix.of fun p => Sum.elim
    (fun i => Sum.elim ((X.cat Z).mat (i,p.2)) (fun _ => 0))
    (fun i => Sum.elim (Sum.elim (fun _ => 0) (Z.mat (i,p.2))) (Y.mat (i,p.2))) p.1
  score := ((X.cat Z).pair Y).score

private def shear : Matrix (R ⊕ R) (R ⊕ R) F :=
  Matrix.of (Sum.elim
    (fun i j => (if j = Sum.inl i then 1 else 0) + if j = Sum.inr i then 1 else 0)
    (fun i j => if j = Sum.inr i then 1 else 0))

private def compress : Matrix ((C ⊕ D) ⊕ (D ⊕ E)) ((C ⊕ E) ⊕ D) F :=
  Matrix.of fun i => Sum.elim (Sum.elim
    (fun j => if i = Sum.inl (Sum.inl j) then 1 else 0)
    (fun j => if i = Sum.inr (Sum.inr j) then 1 else 0))
    (fun j => (if i = Sum.inr (Sum.inl j) then 1 else 0) -
               if i = Sum.inl (Sum.inr j) then 1 else 0)

variable (X : Tri F R B C) (Y : Tri F R B D) (Z : Tri F R B E)
    [Fintype R]

private lemma shear_left {I} (T : Tri F (R ⊕ R) B I) (i b j) :
    (T.row shear).mat (.inl i, b) j = T.mat (.inl i,b) j + T.mat (.inr i,b) j := by
  simp [row, shear]

private lemma shear_right {I} (T : Tri F (R ⊕ R) B I) (i b j) :
    (T.row shear).mat (.inr i, b) j = T.mat (.inr i,b) j := by
  simp [row, shear]

private lemma score_compress (i j) (h : (compress i j : F) ≠ 0) :
    (middle X Y Z).score j = (((X.cat Y).pair (Y.cat Z)).row shear).score i := by
  rcases j with (a|a)|a <;> simp only [compress, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr] at h
  all_goals split_ifs at h <;> first | (subst i; rfl) | simp at h

variable [Fintype C] [Fintype D] [Fintype E]

private lemma mat_middle :
    (middle X Y Z).mat = (((X.cat Y).pair (Y.cat Z)).row shear).mat * compress := by
  apply Matrix.ext
  rintro ⟨i,b⟩ ((j|j)|j)
  all_goals simp [Matrix.mul_apply, compress, mul_sub, Finset.sum_sub_distrib]
  all_goals cases i <;> simp only [shear_left, shear_right] <;> simp [middle, cat, pair]

variable [Fintype B] {X Y Z}
    {S : Type} {u : RawX F S} (A : Format S B)

omit [Fintype R] in
private lemma sound_middle (hx : X.Sound) (hy : Y.Sound) : (middle X Y Z).Sound := by
  let f : C ⊕ D → (C ⊕ E) ⊕ D := Sum.map Sum.inl id
  let M := Matrix.of fun i j => if i = f j then (1:F) else 0
  apply (hx.pair hy).col (M := M)
  apply Matrix.ext
  rintro ⟨i,b⟩ j
  simp only [Matrix.mul_apply, M, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases i <;> cases j <;> rfl

private lemma triangle_pair (h : u.Law .trivial) (hx : X.Sound) (hy : Y.Sound) :
    u.val A ((X.cat Z).pair Y) ≤ u.val A ((X.cat Y).pair (Y.cat Z)) := by
  have hm : (middle X Y Z).Sound := sound_middle hx hy
  have hr := hm.col (mat_middle X Y Z)
  calc
    _ ≤ u.val A (middle X Y Z) := by
      refine h.face_le A hm ((hx.cat Z).pair hy)
        (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim (fun _ => 0) (fun _ => -1))
        ?_ ?_ rfl
      · rintro (i|i) b (j|j) <;> simp [middle]
      · rintro (i|i) b (j|j) <;> simp [middle, pair]
    _ ≤ u.val A (((X.cat Y).pair (Y.cat Z)).row shear) := by
      refine (h.col_le A hr hm compress (mat_middle X Y Z) 0 ?_).trans (add_zero _).le
      intro i j
      by_cases he : (compress i j : F) = 0
      · simp [he]
      · rw [Tariff.charge_trivial he, score_compress X Y Z i j he]
        simp
    _ ≤ _ := by
      refine (h.row_le A ((hx.cat Y).pair (hy.cat Z)) _ hr 0 ?_).trans (add_zero _).le
      intro i j
      by_cases he : (shear i j : F) = 0
      · simp [he]
      · simp [Tariff.charge_trivial he]

/-- Triangle estimate. Note `Z` needn't be sound. -/
theorem RawX.Law.triangle (h : u.Law .trivial)
    {pool k} (hr : u.Reserve pool k) (ha : ↑A.support ⊆ pool)
    (hx : X.Sound) (hy : Y.Sound) :
    u.val A (X.cat Z) + u.val A Y ≤ u.val A (X.cat Y) + u.val A (Y.cat Z) + 4*k := by
  have := hx.row_nonempty
  have hp : (Fintype.card R : ℝ) / (Fintype.card R + Fintype.card R : ℝ) = 2⁻¹ := by
    rw [div_eq_iff (by positivity)]
    ring
  have hl := (hr.pair A (hx.cat Z) hy ha).1
  have hu := (hr.pair A (hx.cat Y) (hy.cat Z) ha).2
  rw [hp] at hl
  rw [hp, Real.binEntropy_two_inv] at hu
  have hb : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith [triangle_pair (Z := Z) A h hx hy,mul_le_mul_of_nonneg_left hb hr.nonneg]

/-- Triangle estimate. Note `Z` needn't be sound. -/
theorem Raw.Law.triangle {u : Raw F} (h : u.Law .trivial) (hx : X.Sound) (hy : Y.Sound) :
    u.val (X.cat Z) + u.val Y ≤ u.val (X.cat Y) + u.val (Y.cat Z) + 4 := by
  have := h.unplaced.triangle (Z:=Z) (.single ()) h.unplaced_reserve (Set.subset_univ _) hx hy
  rw [mul_one] at this
  exact this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
