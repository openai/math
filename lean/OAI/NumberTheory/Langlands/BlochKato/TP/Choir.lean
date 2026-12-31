module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime

/-!
# A menu of markers for the normalized real coefficient action

Provides blocks of horizontal markers of the appropriate heights, with
multiplicities attested by orthogonality of one row per block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

structure Choir (K d J : Type) where
  B : Type
  [fin : Fintype B]
  wide : B → ℕ
  first (b : B) : Fin (wide b)
  copies : B → ℕ
  W (b : B) : K → Matrix (Fin (wide b)) (Fin (wide b)) ℝ
  ins (b : B) : Matrix J (Fin (wide b)) ℝ
  test (b : B) : Matrix (Fin (wide b)) J ℝ
  mark (b : B) : Fin (copies b) → Fin (wide b) → d

namespace Choir

attribute [instance] fin

variable {K d J : Type} (C : Choir K d J)

def rank : ℕ := ∑ b, C.copies b

open Matrix

variable [Group K] [Fintype J]

structure Sound (χ : Chime K d) (U : K → Matrix J J ℝ) : Prop where
  ortho (b : C.B) (g : K) : C.W b g * (C.W b g)ᵀ = 1
  W_one (b) : C.W b 1 = 1
  intertwine (b : C.B) (g : K) : U g * C.ins b = C.ins b * C.W b g
  hit (b : C.B) : C.test b * C.ins b = 1
  miss {b b' : C.B} : b ≠ b' → C.test b * C.ins b' = 0
  gram (g : K) (b k i j) : (χ.gram g (C.mark b k i) (C.mark b k j)).re = C.W b g i j
  first_gram (b k l) :
    (χ.gram 1 (C.mark b k (C.first b)) (C.mark b l (C.first b))).re =
      if k = l then 1 else 0

variable {C} {χ : Chime K d} {U : K → Matrix J J ℝ}

theorem Sound.W_eq (h : C.Sound χ U) (b : C.B) (g : K) :
    C.W b g = C.test b * U g * C.ins b := by
  rw [Matrix.mul_assoc, h.intertwine, ← Matrix.mul_assoc, h.hit, Matrix.one_mul]


variable [Fintype d] [DecidableEq d]

omit [Group K] in
private theorem cross_sum_aux {α : Type} [Fintype α] (m : α → d)
    (x y : α → ℂ) (g : K) :
    χ.cross (∑ k, Pi.single (m k) (x k)) (∑ k, Pi.single (m k) (y k)) g =
      ∑ k, ∑ l, starRingEnd ℂ (x k) * y l * χ.gram g (m k) (m l) := by
  simp only [Chime.cross, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  simp [Pi.single_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite (starRingEnd ℂ)]

omit [Group K] in
private theorem cross_sum {α : Type} [Fintype α] (m : α → d)
    (x y : α → ℝ) (g : K) :
    (χ.cross (∑ k, Pi.single (m k) (x k : ℂ)) (∑ k, Pi.single (m k) (y k : ℂ)) g).re =
      ∑ k, ∑ l, x k * y l * (χ.gram g (m k) (m l)).re := by
  rw [cross_sum_aux m (fun k => x k) (fun k => y k)]
  simp

private theorem wt_sum {α : Type} [Fintype α] [DecidableEq α] (m : α → d)
    (h : ∀ i j, (χ.gram 1 (m i) (m j)).re = if i = j then 1 else 0)
    (x : α → ℝ) :
    χ.wt (∑ k, Pi.single (m k) (x k : ℂ)) = ∑ k, x k ^ 2 := by
  rw [Chime.wt, cross_sum]
  simp [h, sq]

theorem Sound.wt_first (h : C.Sound χ U) (b : C.B) (x : Fin (C.copies b) → ℝ) :
    χ.wt (∑ k, Pi.single (C.mark b k (C.first b)) (x k : ℂ)) = ∑ k, x k ^ 2 :=
  wt_sum (fun k => C.mark b k (C.first b)) (h.first_gram b) x

theorem Sound.wt (h : C.Sound χ U) (b : C.B) (k : Fin (C.copies b))
    (x : Fin (C.wide b) → ℝ) :
    χ.wt (∑ i, Pi.single (C.mark b k i) (x i : ℂ)) = ∑ i, x i ^ 2 :=
  wt_sum _ (fun i j => by rw [h.gram, h.W_one, Matrix.one_apply]) x

open TimeGroup

theorem Sound.pair (h : C.Sound χ U) (b : C.B) (k : Fin (C.copies b))
    (i : Fin (C.wide b)) (a : ℝ) (y : Fin (C.wide b) → ℝ) (z : TimeGroup K) :
    χ.pair (Pi.single (C.mark b k i) (a : ℂ))
      (∑ j, Pi.single (C.mark b k j) (-y j : ℝ)) z =
      ∑ j, (a * Real.sqrt (scale z) * C.W b z.2 i j - y j) ^ 2 := by
  let x (j : Fin (C.wide b)) := if i = j then a else 0
  have e : (Pi.single (C.mark b k i) (a : ℂ) : d → ℂ) =
      ∑ j, Pi.single (C.mark b k j) (x j : ℂ) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun _ _ h => by simp [x, Ne.symm h])]
    simp [x]
  rw [e, Chime.pair, h.wt, h.wt b k (fun j => -y j), cross_sum _ x (fun j => -y j)]
  simp only [h.gram, neg_sq]
  rw [Finset.sum_comm]
  have h1 : ∑ j, (C.W b z.2 i j) ^ 2 = 1 := by
    have t := congrArg (fun M => M i i) (h.ortho b z.2)
    simpa [sq, Matrix.mul_apply] using t
  simp only [x, ite_pow, zero_pow (by decide : 2 ≠ 0), ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hh : scale z * a ^ 2 =
      (Real.sqrt (scale z) ^ 2 * a ^ 2) * ∑ j, (C.W b z.2 i j) ^ 2 := by
    rw [Real.sq_sqrt (scale_pos z).le, h1, mul_one]
  rw [hh, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Choir
end OAI.NumberTheory.Langlands.BlochKato.TP
