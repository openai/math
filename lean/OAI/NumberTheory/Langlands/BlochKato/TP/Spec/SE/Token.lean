module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cut

/-!
# Tokens

Power-shelling argument, after Synthetic I §48; use tokens instead of asymptotic
power growth functions. A token of budget (a,b) is allowed order −a, frequency b;
it can trade better order for higher frequency, at a fixed rate. Also order high
enough grants discard (no frequency control). Tokens add; budgets multiply.

The truncated tail and powering arguments keep all calculations finite.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

/-- Rate α; truncation after frequency displacement M. -/
structure Rate where
  α : ℝ
  M : ℝ
  pos : 0 < α
  trunc : 0 < M

variable {ι : Type}

namespace Sky

inductive Token (X : Sky ι) (c : ℝ≥0) (u : Ray ι) (r : Rate) (a b : ℝ) : X.R → Prop where
  | high {x} : X.Tick c (a - r.α*r.M) x → Token X c u r a b x
  | part {x d} : 0 ≤ d → X.Tick c (a - r.α*d) x → X.Bound home u (b+d) x →
      Token X c u r a b x
  | add {x y} : Token X c u r a b x → Token X c u r a b y → Token X c u r a b (x+y)

variable {X : Sky ι} {c : ℝ≥0} {u : Ray ι} {r : Rate} {a b a' b' : ℝ} {x y : X.R}

namespace Token

theorem zero : X.Token c u r a b 0 := .high .zero

theorem both (hx : X.Tick c a x) (hb : X.Bound home u b x) :
    X.Token c u r a b x :=
  .part (le_refl 0) (by simpa) (by simpa)

theorem tick (h : X.Token c u r a b x) : X.Tick c a x := by
  induction h with
  | high h => exact h.mono (sub_le_self _ (mul_nonneg r.pos.le r.trunc.le))
  | part hd h _ => exact h.mono (sub_le_self _ (mul_nonneg r.pos.le hd))
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem neg (h : X.Token c u r a b x) : X.Token c u r a b (-x) := by
  induction h with
  | high h => exact .high h.neg
  | part hd h k => exact .part hd h.neg k.neg
  | add _ _ h₁ h₂ => rw [neg_add]; exact h₁.add h₂

theorem mono (h : X.Token c u r a b x) (ha : a ≤ a') (hb : b ≤ b') :
    X.Token c u r a' b' x := by
  induction h with
  | high h => exact .high (h.mono (by gcongr))
  | part hd h k => exact .part hd (h.mono (by gcongr)) (k.mono (by gcongr))
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem one : X.Token c u r 0 0 1 := both .one .one

theorem mul (hx : X.Token c u r a b x) (hy : X.Token c u r a' b' y) :
    X.Token c u r (a+a') (b+b') (x*y) := by
  induction hx with
  | high h => exact .high ((h.mul hy.tick).mono (by linarith))
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | part hd h k =>
    induction hy with
    | high h' => exact .high ((h.mul h').mono (by linarith [mul_nonneg r.pos.le hd]))
    | part hd' h' k' =>
      exact .part (add_nonneg hd hd') ((h.mul h').mono (by linarith))
        ((k.mul k').mono (by linarith))
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂

theorem pow (hx : X.Token c u r a b x) (n : ℕ) :
    X.Token c u r (n*a) (n*b) (x^n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_mul, pow_zero]; exact one
  | succ n ih => rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, pow_succ]; exact ih.mul hx

end Token

def tokens (X : Sky ι) (c : ℝ≥0) (u : Ray ι) (r : Rate) : Gauge X.R (ℝ × ℝ) where
  cell a := {
    carrier := {x | X.Token c u r a.1 a.2 x}
    zero_mem' := Token.zero
    add_mem' := Token.add
    neg_mem' := Token.neg }
  growing := fun _ _ h _ hx => Token.mono hx h.1 h.2
  unit := Token.one
  prod := Token.mul

namespace Token

theorem cap (hx : X.Token c u r a b x) : (X.tokens c u r).Cap (a,b) x := hx

/-- Frequency higher than baseline detects better order. -/
theorem detect (hx : X.Token c u r a b x) {t v : ℝ} (ht : t ≤ r.M) (hv : b+t ≤ v) :
    X.Tick c (a - r.α*t) (X.slice home (-u) (-v) x) := by
  induction hx with
  | high h => exact (h.mono (by linarith [mul_le_mul_of_nonneg_left ht r.pos.le])).slice ..
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | @part x d _ h k =>
    rcases lt_or_ge d t with lt|ge
    · rw [slice_flip, (k.edge (show _ < v by linarith)).fixed, sub_self]
      exact .zero
    · exact (h.mono (by linarith [mul_le_mul_of_nonneg_left ge r.pos.le])).slice ..

private theorem tail_aux (n : ℕ) (v : ℕ → ℝ)
    (hm : Monotone v) (hp : 0 ≤ v 0) (hb : 0 ≤ b) (hM : r.M ≤ v (n+1))
    (h : ∀ i, i ≤ n → X.Tick c (a - r.α*v (i+1)) (X.slice home (-u) (-v i) x))
    (i : ℕ) (hi : i ≤ n) :
    X.Token c u r a b (X.slice home (-u) (-v i) x) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact .high ((h _ le_rfl).mono (by linarith [mul_le_mul_of_nonneg_left hM r.pos.le]))
  | @of_succ i hi ih =>
    rw [← X.slice_pair home u (v (i+1)) (X.slice home (-u) _ x),
      X.slice_nested home (-u) (neg_le_neg (hm (Nat.le_succ i)))]
    refine Token.add ?_ ih
    exact .part (hp.trans (hm (Nat.zero_le (i+1))))
      ((h i (Nat.le_of_succ_le hi)).slice ..)
      ((X.slice_lo ..).bound.mono (by linarith))

/-- Geometric staircase of order gains supplies a token. -/
theorem staircase (n : ℕ) {L : ℝ} (hL : 1 ≤ L) (hb : 0 ≤ b) (hM : r.M ≤ b*L^(n+1))
    (hx : X.Tick c a x)
    (h : ∀ i : ℕ, i ≤ n →
      X.Tick c (a - (r.α*L)*(b*L^i)) (X.slice home (-u) (-(b*L^i)) x)) :
    X.Token c u r a b x := by
  let v := fun i : ℕ => b*L^i
  have vm : Monotone v := by intro i j hij; dsimp [v]; gcongr
  have v₀ : v 0 = b := by simp [v]
  rw [← X.slice_pair home u (v 0) x]
  refine Token.add (both (hx.slice ..) ((X.slice_lo ..).bound.mono v₀.le))
    (tail_aux n v vm (v₀.symm ▸ hb) hb hM ?_ 0 (Nat.zero_le n))
  intro i hi
  rw [show r.α*v (i+1) = (r.α*L)*(b*L^i) by dsimp [v]; rw [pow_succ]; ring]
  exact h i hi

/-- Large powers. Remainders have no budget loss in order, and bounded total
frequency penalty. -/
theorem remainder {k : ℕ} (hk : 0 < k)
    (hp : X.Token c u r (k*a) (k*b) (x^k))
    {P : ℝ} (hP : 0 ≤ P) (hx : X.Token c u r a (b+P) x) (i : ℕ) :
    X.Token c u r (i*a) (i*b + k*P) (x^i) := by
  obtain ⟨j,d,hd,rfl⟩ : ∃ j d, d < k ∧ i = d + k*j :=
    ⟨_,_, Nat.mod_lt i hk, (Nat.mod_add_div i k).symm⟩
  rw [pow_add, pow_mul, Nat.cast_add, Nat.cast_mul]
  exact ((hx.pow d).mul (hp.pow j)).mono (by linarith)
    (by linarith [mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ k by exact_mod_cast hd.le) hP])

private theorem shift_aux (hy : X.Token c u r a b y)
    {D : ℝ} (hx : ∀ i : ℕ, X.Token c u r (i*a) (i*b + D) (x^i))
    (m i : ℕ) :
    X.Token c u r (((i:ℝ)+m)*a) (((i:ℝ)+m)*b + D) (x^i * (x+y)^m) := by
  induction m generalizing i with
  | zero => simpa using hx i
  | succ m ih =>
    rw [show x^i * (x+y)^(m+1) =
      x^(i+1) * (x+y)^m + x^i * (x+y)^m * y by ring, Nat.cast_succ]
    exact .add ((ih (i+1)).mono (by push_cast; linarith) (by push_cast; linarith))
      (((ih i).mul hy).mono (by linarith) (by linarith))

/-- Root detection across a strip of width 2γ.

The k-th power has baseline frequency b−2γ. x has a possibly much worse
token control W, and across a narrow strip just below b we have a paid order gain.
Then this implies an order gain everywhere above b. -/
theorem root {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {γ : ℝ} (hg : 0 ≤ γ)
    (hp : X.Token c u r (k*a) (k*(b - 2*γ)) (x^k))
    {W : ℝ} (hx : X.Token c u r a W x) (hW : 0 ≤ W) (hb : -(b - 2*γ) ≤ W)
    (hmany : k*(2*W) ≤ m*γ) (htr : m*γ ≤ r.M)
    (hs : X.Tick c (a - r.α*(2*γ))
      (X.slice home (-u) (-(b - 2*γ)) (X.slice home u b x))) :
    X.Tick c (a - r.α*γ) (X.slice home (-u) (-b) x) := by
  let y := X.slice home u b x
  let z := X.slice home (-u) (-b) x
  have hy : X.Token c u r a (b - 2*γ) y := by
    have ty := hx.tick.slice home u b
    rw [← X.slice_pair home u (b-2*γ) y]
    refine Token.add (both (ty.slice ..) (X.slice_lo ..).bound)
      (part (by positivity : 0 ≤ 2*γ) hs ?_)
    rw [sub_add_cancel]
    exact ((X.slice_lo ..).slice ..).bound
  have rem := remainder hk hp (by positivity : 0 ≤ 2*W)
    (hx.mono le_rfl (by linarith))
  have zz : X.Token c u r (m*a) (m*b - m*γ) (z^m) := by
    rw [show z = x + -y by rw [← sub_eq_add_neg]; exact X.slice_flip ..]
    have h' := shift_aux hy.neg rem m 0
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h'
    exact h'.mono le_rfl (by linarith)
  have edge (n : ℕ) : X.Edge home (-u) (-(((n:ℝ)+1)*b)) (z^(n+1)) := by
    induction n with
    | zero => simpa using X.slice_lo home (-u) (-b) x
    | succ n ih =>
      rw [pow_succ]
      exact (ih.mul (X.slice_lo ..)).mono (by push_cast; linarith)
  have ez : X.Edge home (-u) (-(m*b)) (z^m) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using edge n
  have gain := zz.detect htr (sub_add_cancel _ _).le
  rw [ez.fixed] at gain
  exact tick_root' hm (gain.mono (by linarith))

end Token
end Sky
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
