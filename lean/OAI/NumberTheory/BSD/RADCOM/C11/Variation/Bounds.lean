module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Match

namespace OAI.NumberTheory.BSD.RADCOM.Variation.PairData
open scoped Quaternion RealInnerProductSpace
open Finset
noncomputable section

variable {I : Type}

@[expose] public section

/-- Real component on a pair. -/
abbrev Side := Bool × Fin 4

def comp (x : QCol (I × Bool)) (a : Side) (i : I) : ℝ :=
  QMat.coord x ((i,a.1),a.2)

variable [Fintype I]

/-- Pairwise diagonal control. -/
def mass (x y : QCol (I × Bool)) : ℝ :=
  ∑ i : I, ‖QMat.slot Bool i * x‖^2 * ‖QMat.slot Bool i * y‖^2

def tensor (x y : QCol (I × Bool)) (a b : Side) : ℝ :=
  ∑ i, comp x a i * comp y b i

def charge (x y : QCol (I × Bool)) : ℝ :=
  ∑ a, ∑ b, tensor x y a b ^ 2

end

lemma comp_le (x : QCol (I × Bool)) (a : Side) (i : I) :
    |comp x a i| ≤ ‖QMat.slot Bool i * x‖ := by
  rw [comp, QMat.coord_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [qb.norm_eq_one, one_mul]
  simpa only [QMat.slot, QMat.select_mul_apply] using
    (QMat.slot Bool i * x).norm_entry_le a.1 ()

lemma two_point {i j k l : I} (h : i ≠ j) (h' : k ≠ l) :
    ∃ e : Equiv.Perm I, e i = k ∧ e j = l := by
  classical
  let f := Equiv.swap i k
  refine ⟨f.trans (Equiv.swap (f j) l), ?_, Equiv.swap_apply_left _ _⟩
  have hk : f i = k := Equiv.swap_apply_left _ _
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (f.injective.ne h) (hk ▸ h'), hk]

lemma off_constant {ε : ℝ} (hε : 0 ≤ ε)
    (b : I → I → ℝ) (hb : ∀ i j, |b i j| ≤ ε)
    (h : ∀ e : Equiv.Perm I, ∀ i j, b (e i) (e j) = b i j) :
    ∃ c, |c| ≤ ε ∧ ∀ i j, i ≠ j → b i j = c := by
  by_cases hk : ∃ k l : I, k ≠ l
  · obtain ⟨k,l,hkl⟩ := hk
    refine ⟨_, hb k l, fun i j hij => ?_⟩
    obtain ⟨e, rfl, rfl⟩ := two_point hkl hij
    exact h e _ _
  · exact ⟨0, by simpa using hε, fun i j hij => False.elim (hk ⟨i,j,hij⟩)⟩

variable [Fintype I]

lemma expand
    (t : I → I → I → I → ℝ)
    (ht : ∀ i j k l, t i j k l ≠ 0 → (l = j ∧ k = i) ∨ (l = i ∧ k = j))
    {p q : ℝ}
    (hp : ∀ i j, i ≠ j → t i j i j = p)
    (hq : ∀ i j, i ≠ j → t i j j i = q)
    (X Y Z W : I → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, X i * Y j * Z k * W l * t i j k l =
    (∑ i, X i * Y i * Z i * W i * ((t i i i i - p) - q)) +
      (∑ i, X i * Z i) * (∑ j, Y j * W j) * p +
      (∑ i, X i * W i) * (∑ j, Y j * Z j) * q := by
  classical
  have term (i j k l : I) :
      t i j k l =
      (if l = j ∧ k = i then (if j = i then t i i i i - p - q else 0) else 0) +
      (if l = j ∧ k = i then p else 0) +
      (if l = i ∧ k = j then q else 0) := by
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      by_cases h : l = k
      · subst l; simp; ring
      · simp [h, hp k l (Ne.symm h)]
    · next h =>
      split
      · next h' =>
        obtain ⟨rfl, rfl⟩ := h'
        have hl : l ≠ k := by rintro rfl; exact h ⟨rfl,rfl⟩
        simp [hq _ _ hl]
      · next h' =>
        simp only [zero_add]
        by_contra hn
        exact (ht i j k l hn).elim h h'
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; arg 2; ext k; arg 2; ext l
    rw [term]
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, ite_and,
    sum_ite_eq', mem_univ, ite_true]
  simp only [sum_mul]
  simp only [mul_sum, sum_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]

lemma charge_nonneg (x y : QCol (I × Bool)) : 0 ≤ charge x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma tensor_sq_le (x y : QCol (I × Bool)) (a b : Side) :
    tensor x y a b ^ 2 ≤ charge x y := by
  unfold charge
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ b)

lemma product_bound (x y : QCol (I × Bool)) (a b c d : Side)
    {p ε : ℝ} (h : |p| ≤ ε) :
    |tensor x y a c * tensor x y b d * p| ≤ charge x y * ε := by
  rw [abs_mul]
  refine mul_le_mul ?_ h (abs_nonneg _) (charge_nonneg x y)
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (tensor x y a c + tensor x y b d),
      tensor_sq_le x y a c, tensor_sq_le x y b d]
  · linarith only [sq_nonneg (tensor x y a c - tensor x y b d),
      tensor_sq_le x y a c, tensor_sq_le x y b d]

lemma diagonal_bound (x y : QCol (I × Bool)) (a b c d : Side)
    {t : I → ℝ} {ε : ℝ} (h : ∀ i, |t i| ≤ ε) :
    |∑ i, comp x a i * comp x b i * comp y c i * comp y d i * t i| ≤ mass x y * ε := by
  unfold mass
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  simp only [abs_mul, pow_two, ← mul_assoc]
  gcongr <;> first | exact h _ | exact comp_le ..

lemma four_bound (x y : QCol (I × Bool)) (a b c d : Side) {ε : ℝ}
    (hε : 0 ≤ ε) (t : I → I → I → I → ℝ)
    (hb : ∀ i j k l, |t i j k l| ≤ ε)
    (ht : ∀ i j k l, t i j k l ≠ 0 → (l = j ∧ k = i) ∨ (l = i ∧ k = j))
    (he : ∀ (e : Equiv.Perm I) i j k l, t (e i) (e j) (e k) (e l) = t i j k l) :
    |∑ i, ∑ j, ∑ k, ∑ l,
      comp x a i * comp x b j * comp y c k * comp y d l * t i j k l|
      ≤ 4 * ε * (mass x y + charge x y) := by
  obtain ⟨p, hp, hp'⟩ := off_constant hε (fun i j => t i j i j)
    (fun _ _ => hb ..) (fun _ _ _ => he ..)
  obtain ⟨q, hq, hq'⟩ := off_constant hε (fun i j => t i j j i)
    (fun _ _ => hb ..) (fun _ _ _ => he ..)
  have h (i : I) : |t i i i i - p - q| ≤ 4 * ε := by
    rw [abs_le]
    constructor <;> linarith only [hε, abs_le.mp hp, abs_le.mp hq, abs_le.mp (hb i i i i)]
  rw [expand _ ht hp' hq']
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add (diagonal_bound x y a b c d h) (product_bound x y a b c d hp)))
    (product_bound x y a b d c hq)).trans ?_
  linarith only [mul_nonneg (charge_nonneg x y) hε]

lemma abs_sum_side {f : Side → ℝ} {C : ℝ} (h : ∀ a, |f a| ≤ C) :
    |∑ a, f a| ≤ 8 * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun a _ => h a).trans ?_
  norm_num [Side]

public theorem tensor_bound (x y : QCol (I × Bool)) {ε : ℝ}
    (hε : 0 ≤ ε) (t : Side → Side → Side → Side → I → I → I → I → ℝ)
    (hb : ∀ a b c d i j k l, |t a b c d i j k l| ≤ 16 * ε)
    (ht : ∀ a b c d i j k l, t a b c d i j k l ≠ 0 → (l = j ∧ k = i) ∨ (l = i ∧ k = j))
    (he : ∀ a b c d (e : Equiv.Perm I) i j k l,
      t a b c d (e i) (e j) (e k) (e l) = t a b c d i j k l) :
    |∑ a, ∑ i, ∑ b, ∑ j, ∑ c, ∑ k, ∑ d, ∑ l,
      comp x a i * comp x b j * comp y c k * comp y d l * t a b c d i j k l|
      ≤ 2^18 * ε * (mass x y + charge x y) := by
  simp only [sum_comm (γ := I) (α := Side)]
  rw [show ∀ z : ℝ, 2^18 * ε * z = 8 * (8 * (8 * (8 * (4 * (16 * ε) * z)))) by intro; ring]
  iterate 4 refine abs_sum_side fun _ => ?_
  exact four_bound x y _ _ _ _ (by positivity) _ (hb _ _ _ _) (ht _ _ _ _) (he _ _ _ _)

end
end OAI.NumberTheory.BSD.RADCOM.Variation.PairData
