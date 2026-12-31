module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Bid
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Histogram

/-!
# Type argument for intrinsic row entropy

For each positive n we tensor the stack with itself n times, getting
a stack of words. Only polynomially many histograms; we can separate
the color monomials by projecting to words of a fixed histogram. Thus
every reading to the n-th power is between the largest term and the sum
of a positive polynomial in weights, whose coefficients depend
continuously and monotonically on the ranks.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {I J : Type} {X U : C} {Y : I → C} {V : J → C}

section

open scoped Classical

variable {K : Type} [Fintype K] [Finite J]

def page (B : Rows U V) (tag : J → K) (k : K) : Rows U V :=
  fun j => if tag j = k then B j else 0

omit [Tensor C] [Finite J] in
lemma page_sum (B : Rows U V) (tag : J → K) : ∑ k, page B tag k = B := by
  funext j
  simp [page]

omit [Fintype K] in
lemma page_le (r : Rank C) (B : Rows U V) (tag : J → K) (k) :
    height r (page B tag k) ≤ height r B := by
  apply height_le_cost
  intro j
  rw [page]
  split
  · exact supplied_row ..
  · exact supplied_zero _

lemma sum_page (r : Rank C) (B : Rows U V) (tag : J → K) :
    height r B ≤ ∑ k, height r (page B tag k) :=
  (congrArg _ (page_sum B tag)).symm.le.trans (height_sum ..)


omit [Fintype K] in
lemma page_color {r : Rank C} {q : Rank D} {F : TFun C D} (h : r.Keeps q F)
    (B : Rows U V) (tag : J → K) (s : K → Scalars D) (k) :
    height q (page (color (travel F B) (fun j => s (tag j))) tag k) =
      cost q (s k) * height r (page B tag k) := by
  rw [←height_travel r h, ←height_scalar]
  congr 1
  funext j
  by_cases e : tag j = k
  · simp [page, e, color, travel]
  · simp [page, e, color, travel]


end

section

variable [Fintype I] (A : Rows X Y)

lemma words (n : ℕ) (hn : 0 < n) :
    ∃ (J : Type) (_ : Finite J) (U : C) (V : J → C)
      (B : Rows U V) (tag : J → Histogram I n),
      ∀ {D : Ac.{0}} [Tensor D] (q : Rank D) (F : TFun C D) (s : I → Scalars D),
        height q (color (travel F B) (fun j => (tag j).eval s)) =
          height q (color (travel F A) s) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨_, inferInstance, _, _, A, Histogram.nil.push, ?_⟩
    intros; simp [Histogram.eval_push, Histogram.eval_nil]
  | succ n _ ih =>
    obtain ⟨_, _, _, _, B, tag, h⟩ := ih
    refine ⟨_, inferInstance, _, _, joint B A, fun p => (tag p.1).push p.2, ?_⟩
    intro D _ q F s
    rw [pow_succ, ← h, ←colored_joint]
    simp only [Histogram.eval_push]


lemma page_estimate [Finite J] (n : ℕ)
    (B : Rows U V) (tag : J → Histogram I n)
    {r : Rank C} {q : Rank D} {F : TFun C D} (h : r.Keeps q F)
    (s : I → Scalars D) {c : ℝ} (hc : 0 ≤ c) (x : I → ℝ)
    (hx : ∀ i, c * cost q (s i) = x i) :
    let W := color (travel F B) (fun j => (tag j).eval s)
    let y := c ^ n * height q W
    let p := ∑ k : Histogram I n, k.eval x * height r (page B tag k)
    y ≤ p ∧ p ≤ ((n : ℝ) + 1) ^ Fintype.card I * y := by
  intro W y p
  have E (k : Histogram I n) :
      k.eval x * height r (page B tag k) = c ^ n * height q (page W tag k) := by
    rw [show x = c • (fun i => exchange q (s i)) from funext fun i => (hx i).symm,
      Histogram.eval_scale, ←Histogram.eval_map, mul_assoc]
    exact congrArg (c ^ n * ·) (page_color h B tag (fun k => k.eval s) k).symm
  have ey : 0 ≤ y := mul_nonneg (pow_nonneg hc _) (height_nn ..)
  constructor
  · unfold p
    simp only [E, ←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_page ..) (pow_nonneg hc _)
  · have t : p ≤ ∑ _ : Histogram I n, y :=
      Finset.sum_le_sum fun k _ => (E k).le.trans
        (mul_le_mul_of_nonneg_left (page_le ..) (pow_nonneg hc _))
    simp at t
    exact t.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Histogram.count) ey)



def report {n : ℕ} {Z : C} (f : Histogram I n → Mor U Z)
    (r : Rank C) (z : I → ℝ) :=
  ∑ k : Histogram I n, k.eval (z ⊔ 0) * cost r (f k)

lemma estimate (n : ℕ) (hn : 0 < n) :
    ∃ (U Z : C) (f : Histogram I n → Mor U Z),
    ∀ r z v, Reading r A z v →
      v ^ n ≤ report f r z ∧ report f r z ≤ ((n : ℝ) + 1) ^ Fintype.card I * v ^ n := by
  obtain ⟨_, _, _, _, B, tag, h⟩ := words A n hn
  refine ⟨_, _, fun k => bipro.lift (page B tag k), ?_⟩
  intro r z v R
  cases R with
  | eval keep s hc hx =>
    rw [mul_pow, ←h]
    exact page_estimate n B tag keep s hc (z ⊔ 0) hx


end

variable [Finite I] {r p : Rank C} {A : Rows X Y} {z w : I → ℝ} {u v : ℝ}

lemma Reading.le (R : Reading r A z u) (S : Reading p A w v)
    (hw : z ⊔ 0 ≤ w ⊔ 0)
    (hp : ∀ {E F : C} (f : Mor E F), r.val f ≤ p.val f) :
    u ≤ v := by
  let := Fintype.ofFinite I
  apply amplify (Fintype.card I) S.nn
  intro n hn
  obtain ⟨_, _, f, h⟩ := estimate A n hn
  have le : report f r z ≤ report f p w :=
    Finset.sum_le_sum fun k _ => mul_le_mul (k.eval_mono le_sup_right hw) (hp _)
      (cost_nonneg ..) (k.eval_nn le_sup_right)
  exact (h _ _ _ R).1.trans (le.trans (h _ _ _ S).2)

public lemma entropy_order (A : Rows X Y)
    (hw : z ⊔ 0 ≤ w ⊔ 0)
    (hp : ∀ {E F : C} (f : Mor E F), r.val f ≤ p.val f) :
    entropy r A z ≤ entropy p A w :=
  (entropy_reading ..).le (entropy_reading ..) hw hp

public lemma Reading.eq (R : Reading r A z u) : u = entropy r A z :=
  (R.le (entropy_reading ..) le_rfl (fun _ => le_rfl)).antisymm
    ((entropy_reading ..).le R le_rfl (fun _ => le_rfl))

public lemma entropy_joint_cts {T : Type*} [TopologicalSpace T]
    (A : Rows X Y) (q : T → Rank C)
    (hq : ∀ {E F : C} (f : Mor E F), Continuous (fun t => (q t).val f))
    (z : T → I → ℝ) (hz : Continuous z) :
    Continuous (fun t => entropy (q t) A (z t)) := by
  let := Fintype.ofFinite I
  refine continuous_of_amplify (Fintype.card I) (fun _ => entropy_nn ..) ?_
  intro n hn
  obtain ⟨_, _, f, h⟩ := estimate A n hn
  refine ⟨fun t => report f (q t) (z t), ?_,
    fun _ => (h _ _ _ (entropy_reading ..)).1,
    fun _ => (h _ _ _ (entropy_reading ..)).2⟩
  have c : Continuous (fun t => z t ⊔ 0) :=
    continuous_pi (fun i => ((continuous_apply i).comp hz).sup continuous_const)
  exact continuous_finsetSum _ fun k _ =>
    (k.continuous_eval.comp c).mul
      (NNReal.continuous_coe.comp (hq _))

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
