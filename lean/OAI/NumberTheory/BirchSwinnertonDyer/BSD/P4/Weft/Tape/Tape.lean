module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Max

/-!
# Module-valued Laurent polynomials for the winding comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open Finsupp

namespace Tape

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def slide (j : ℤ) : (ℤ →₀ A) →+ ℤ →₀ A :=
  (Finsupp.domCongr (Equiv.addRight j)).toAddMonoidHom

lemma slide_at (j : ℤ) (x : ℤ →₀ A) (n : ℤ) :
    slide j x n = x (n-j) := rfl

lemma slide_single (j i : ℤ) (x : A) :
    slide j (single i x) = single (i+j) x := by
  ext n
  simp [slide_at, single_apply, eq_sub_iff_add_eq]

def send (f : A →+ B) : (ℤ →₀ A) →+ ℤ →₀ B :=
  mapRange.addMonoidHom f

lemma send_at (f : A →+ B) (x : ℤ →₀ A) (n : ℤ) :
    send f x n = f (x n) := rfl

lemma send_single (f : A →+ B) (i : ℤ) (x : A) :
    send f (single i x) = single i (f x) := by
  ext n
  rw [send_at, single_apply, single_apply]
  split <;> simp

def eval (w : A →+ A) : (ℤ →₀ A) →+ A :=
  Finsupp.liftAddHom fun i => (show AddMonoid.End A from w) ^ i.toNat

lemma eval_single (w : A →+ A) (i : ℤ) (x : A) :
    eval w (single i x) = w^[i.toNat] x := by
  rw [eval, liftAddHom_apply_single]
  rfl

variable {a b : A →+ B} {x : ℤ →₀ A} {n : ℤ}

/-- No negative terms. -/
def Poly (x : ℤ →₀ A) : Prop := ∀ i : ℤ, i < 0 → x i = 0

lemma eval_slide (w : A →+ A) (hx : Poly x) :
    eval w (slide 1 x) = w (eval w x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i u x hi hu ih =>
    rw [Finsupp.notMem_support_iff] at hi
    have hi' : 0 ≤ i := by
      by_contra! k
      exact hu (by simpa [hi] using hx i k)
    have h : Poly x := by
      intro j hj
      simpa [single_apply, (hj.trans_le hi').ne'] using hx j hj
    rw [map_add, map_add, map_add, map_add, ih h, slide_single,
      eval_single, eval_single, show (i+1).toNat = i.toNat + 1 by omega,
      Function.iterate_succ_apply']

lemma eval_send {w : A →+ A} {z : B →+ B} (h : ∀ u, a (w u) = z (a u)) (x : ℤ →₀ A) :
    eval z (send a x) = a (eval w x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]
  | single i u =>
    rw [send_single, eval_single, eval_single]
    exact (Function.Semiconj.iterate_right h i.toNat u).symm

/-- The map `a + t b`. -/
def line (a b : A →+ B) : (ℤ →₀ A) →+ (ℤ →₀ B) :=
  send a + (send b).comp (slide 1)

lemma line_at (a b : A →+ B) (x : ℤ →₀ A) (n : ℤ) :
    line a b x n = a (x n) + b (x (n-1)) := rfl

lemma line_single (a b : A →+ B) (n : ℤ) (u : A) :
    line a b (single n u) = single n (a u) + single (n+1) (b u) := by
  change send a _ + send b (slide 1 _) = _
  rw [slide_single, send_single, send_single]

/-- Compare coefficients. -/
lemma line_step {n : ℤ} {u : A} {v w : B}
    (h : line a b (single n u) = single n v + single (n+1) w) :
    a u = v ∧ b u = w := by
  rw [line_single] at h
  constructor
  · simpa [single_apply] using DFunLike.congr_fun h n
  · simpa [single_apply] using DFunLike.congr_fun h (n+1)

lemma low {x : ℤ →₀ A} {i : ℤ} (hi : x i ≠ 0) :
    ∃ n ≤ i, x n ≠ 0 ∧ ∀ j : ℤ, j < n → x j = 0 := by
  have h : x.support.Nonempty := ⟨i, by simpa⟩
  exact ⟨x.support.min' h, Finset.min'_le _ _ (by simpa),
    by simpa using x.support.min'_mem h,
    fun _ hj => not_not.mp fun k => hj.not_ge (Finset.min'_le _ _ (by simpa))⟩

lemma high {x : ℤ →₀ A} {i : ℤ} (hi : x i ≠ 0) :
    ∃ n ≥ i, x n ≠ 0 ∧ ∀ j : ℤ, n < j → x j = 0 := by
  have h : x.support.Nonempty := ⟨i, by simpa⟩
  exact ⟨x.support.max' h, Finset.le_max' _ _ (by simpa),
    by simpa using x.support.max'_mem h,
    fun _ hj => not_not.mp fun k => hj.not_ge (Finset.le_max' _ _ (by simpa))⟩

/-- When both coefficients are injective, `a+t b` can only
have output in degrees `n`, `n+1` if its input is concentrated in degree `n`. -/
lemma line_thin (ha : Function.Injective a) (hb : Function.Injective b)
    {v w : B} (h : line a b x = single n v + single (n+1) w) :
    ∃ u : A, a u = v ∧ b u = w ∧ x = single n u := by
  have h' : x = single n (x n) := by
    ext i
    obtain hi|rfl|hi := lt_trichotomy i n
    · rw [single_eq_of_ne hi.ne]
      by_contra k
      obtain ⟨j,g,r,s⟩ := low k
      apply r
      apply ha
      simpa [line_at, s (j-1) (by omega), single_apply,
        show n ≠ j by omega, show n+1 ≠ j by omega] using DFunLike.congr_fun h j
    · simp
    · rw [single_eq_of_ne hi.ne']
      by_contra k
      obtain ⟨j,g,r,s⟩ := high k
      apply r
      apply hb
      simpa [line_at, s (j+1) (by omega), single_apply,
        show n ≠ j+1 by omega, show n ≠ j by omega] using DFunLike.congr_fun h (j+1)
  rw [h'] at h
  exact ⟨_,(line_step h).1,(line_step h).2,h'⟩

lemma line_line {c d : B →+ C}
    (h : ∀ p, line c d (line a b p) = 0) (u : A) :
    c (a u) = 0 ∧ d (a u) + c (b u) = 0 ∧ d (b u) = 0 := by
  have g := h (single 0 u)
  rw [line_single, map_add, line_single, line_single] at g
  exact ⟨by simpa [single_apply] using DFunLike.congr_fun g 0,
    by simpa [single_apply] using DFunLike.congr_fun g 1,
    by simpa [single_apply] using DFunLike.congr_fun g 2⟩

lemma line_slide (a b : A →+ B) (x : ℤ →₀ A) :
    line a b (slide 1 x) = slide 1 (line a b x) := by ext; rfl

variable {w : A →+ A} {z : B →+ B}

lemma line_send (ha : ∀ u, a (w u) = z (a u)) (hb : ∀ u, b (w u) = z (b u)) (x : ℤ →₀ A) :
    line a b (send w x) = send z (line a b x) := by
  ext n
  simp only [line_at, send_at, ha, hb, map_add]

lemma line_eval (ha : ∀ u, a (w u) = z (a u)) (hb : ∀ u, b (w u) = z (b u)) (hx : Poly x) :
    eval z (line a b x) = a (eval w x) + b (w (eval w x)) := by
  change eval z (send a x + send b (slide 1 x)) = _
  rw [map_add, eval_send ha, eval_send hb, eval_slide w hx]

/-- Given a Laurent lift of a polynomial, raise any negative bottom degree by
using exactness at zero. -/
lemma peel {c d : B →+ C} (h : ∀ p, line c d (line a b p) = 0)
    (h₀ : ∀ v, c v = 0 → ∃ u, a u = v)
    (y : ℤ →₀ C) (hy : Poly y) (x : ℤ →₀ B) (hx : line c d x = y) :
    ∃ p, Poly p ∧ line c d p = y := by
  obtain ⟨m,g⟩ : ∃ m : ℕ, ∀ i : ℤ, i < -(m : ℤ) → x i = 0 := by
    by_cases hp : Poly x
    · exact ⟨0, by simpa [Poly] using hp⟩
    simp only [Poly, not_forall] at hp
    obtain ⟨_,_,hn⟩ := hp
    obtain ⟨i,_,_,hi⟩ := low hn
    exact ⟨(-i).toNat, fun _ k => hi _ (by omega)⟩
  induction m generalizing x with
  | zero => exact ⟨x, fun _ k => g _ (by omega), hx⟩
  | succ m ih =>
    let i : ℤ := -(m.succ : ℤ)
    obtain ⟨u,hu⟩ := h₀ (x i) (by
      have : line c d x i = 0 := by rw [hx, hy i (by dsimp [i]; omega)]
      simpa [line_at, g (i-1) (by dsimp [i]; omega)] using this)
    refine ih (x - line a b (single i u)) (by rw [map_sub, hx, h, sub_zero]) ?_
    intro j hj
    have : j ≤ i := by dsimp [i]; omega
    rw [line_single, sub_apply, add_apply, single_eq_of_ne (show j ≠ i+1 by omega), add_zero]
    obtain hj|rfl := this.lt_or_eq
    · rw [single_eq_of_ne hj.ne, g _ hj, sub_zero]
    · simp [hu]

/-- `t-w` is injective. -/
lemma divide_zero (w : A →+ A) (h : slide 1 x - send w x = 0) : x = 0 := by
  ext i
  by_contra k
  obtain ⟨n,_,hn,g⟩ := high k
  apply hn
  simpa [slide_at, send_at, g (n+1) (by omega)] using DFunLike.congr_fun h (n+1)

/-- To lift a specialized cycle to a polynomial cycle, try it as a constant:
its differential is a multiple of `t-z`, by a polynomial cycle
(explicitly, `b v`) since `t-z` is injective. Lift that cycle and correct. -/
lemma cycle_polynomial {c d : B →+ C} {r : C →+ C}
    (h : ∀ p, line c d (line a b p) = 0)
    (fill : ∀ p, Poly p → line c d p = 0 → ∃ q, Poly q ∧ line a b q = p)
    (ha : ∀ u, a (w u) = z (a u)) (hb : ∀ u, b (w u) = z (b u))
    (hc : ∀ u, c (z u) = r (c u)) (hd : ∀ u, d (z u) = r (d u))
    (v : A) (hv : a v + b (w v) = 0) :
    ∃ p, Poly p ∧ line a b p = 0 ∧ eval w p = v := by
  let p := single (0 : ℤ) (b v)
  have e : line a b (single 0 v) = slide 1 p - send z p := by
    rw [line_single]
    unfold p
    rw [slide_single, send_single, eq_neg_of_add_eq_zero_left hv, hb, single_neg,
      sub_eq_add_neg, add_comm]
  obtain ⟨q,hq,hq'⟩ := fill p (fun _ k => single_eq_of_ne k.ne) (by
    apply divide_zero r
    rw [← line_slide, ← line_send hc hd, ← map_sub, ← e, h])
  refine ⟨single 0 v - (slide 1 q - send w q), ?_, ?_, ?_⟩
  · intro i hi
    rw [sub_apply, single_eq_of_ne hi.ne, sub_apply, send_at, slide_at, hq i hi, hq _ (by omega)]
    simp
  · rw [map_sub, map_sub, line_slide, line_send ha hb, hq', e, sub_self]
  · rw [map_sub, map_sub, eval_slide w hq, eval_send (w := w) (fun _ => rfl), sub_self, sub_zero,
      eval_single]
    rfl

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
