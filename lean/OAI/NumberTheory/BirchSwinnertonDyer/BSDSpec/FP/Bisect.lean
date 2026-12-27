module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Basic

/-!
# FP bisection with inexact comparisons

Some closure properties including clipped inversion and square roots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

variable {α : Type} [Code α]

namespace Bisection

open scoped Classical

/-- Turn scan state into a real estimate (here, a rational). -/
def value (b i : ℕ) (z : ℤ) : ℚ := (z:ℚ) * (2^b / 2^i)

/-- Successive approximation by binary subdivision of [-2^b, 2^b]. -/
def walk (b : ℕ) (p : ℚ → Prop) : ℕ → ℤ
  | 0 => 0
  | i+1 =>
    let z := walk b p i
    2*z + if p (value b i z) then 1 else -1

lemma bound (b : ℕ) (p : ℚ → Prop) (i : ℕ) : |walk b p i| < 2^i := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    rw [walk, pow_succ]
    rw [abs_lt] at ih ⊢
    split <;> omega

lemma value_step (b i : ℕ) (z s : ℤ) :
    (value b (i+1) (2*z+s):ℝ) = value b i z + s * (2^b * ulp (i+1)) := by
  simp only [value, ulp]
  push_cast
  ring

lemma accuracy {f err : ℝ} {b : ℕ} {p : ℚ → Prop}
    (hf : |f| ≤ 2^b) (he : 0 ≤ err)
    (lo : ∀ q, p q → (q:ℝ) ≤ f + err)
    (hi : ∀ q, ¬p q → f ≤ (q:ℝ) + err)
    (i : ℕ) : |(value b i (walk b p i):ℝ) - f| ≤ 2^b * ulp i + err := by
  induction i with
  | zero =>
    simpa [walk, value] using hf.trans (le_add_of_nonneg_right he)
  | succ i ih =>
    rw [walk, value_step, ulp_succ]
    split
    · next h =>
      push_cast
      rw [abs_le] at ih ⊢
      constructor <;> linarith [lo _ h]
    · next h =>
      push_cast
      rw [abs_le] at ih ⊢
      constructor <;> linarith [hi _ h]

@[fun_prop] lemma valueF {b i : α → ℕ} {z : α → ℤ}
    (hb : F b) (hi : F i) (hz : F z) : F (fun x => value (b x) (i x) (z x)) := by
  unfold value
  with_reducible_and_instances fun_prop

@[fun_prop] lemma walkF {b i : α → ℕ} {p : α → ℚ → Prop}
    (hb : F b) (hp : F (fun x : α × ℚ => p x.1 x.2)) (hi : F i) :
    F (fun x => walk (b x) (p x) (i x)) := by
  refine F.rec_of_step (fun x => walk (b x) (p x)) (fun x => 2^(i x))
    (fun x j z => 2*z + if p x (value (b x) j z) then 1 else -1)
    ?_ ?_ ?_ hi (fun x j _ => by rw [walk]) ?_
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  · simp only [walk]
    exact .const 0
  · exact fun x j hj => (bound _ _ _).le.trans (pow_le_pow_right₀ (by decide) hj)

end Bisection

open Bisection in
/-- To approximate `f` it's enough to have an upper bound on its
magnitude as in `AF.size` and an FP comparison `q ≤ f`
with indifference zone of radius `2⁻ⁿ`. -/
lemma AF.bisect {f : α → ℝ} {b : α → ℕ} {p : α × ℕ × ℚ → Prop}
    (hb : F b) (hf : ∀ x, |f x| ≤ 2 ^ b x) (hp : F p)
    (lo : ∀ x n q, p (x, n, q) → (q:ℝ) ≤ f x + ulp n)
    (hi : ∀ x n q, ¬p (x, n, q) → f x ≤ (q:ℝ) + ulp n) : AR f := by
  refine ⟨fun x =>
    let d := b x.1
    let i := x.2 + 1 + d
    value d i (walk d (fun q => p (x.1, x.2+1, q)) i), ?_, fun x n => ?_⟩
  · dsimp only
    with_reducible_and_instances fun_prop
  · exact (accuracy (hf x) (ulp_pos (n+1)).le (lo x (n+1)) (hi x (n+1)) _).trans_eq
      (by rw [pay_bits, ulp_split])

/-- Suppose the answer `f` is bracketed by rational functions `a`, `b`.
Exhibit a real-valued test `g` on the query `q`; on the bracket it should be
positive if `q` is too high, negative if too low, with magnitude larger than
`2⁻ᵐ` (`m` may depend on `x` and precision). -/
lemma AF.bracket {f a b : α → ℝ} {g : α × ℚ → ℝ} {m : α × ℕ → ℕ}
    (ha : FR a) (hb : FR b) (hf : ∀ x, a x ≤ f x ∧ f x ≤ b x)
    (hg : AR g) (hm : F m)
    (neg : ∀ x n q, a x ≤ (q:ℚ) → (q:ℝ) + ulp n < f x → g (x, q) < -ulp (m (x, n)))
    (pos : ∀ x n q, (q:ℚ) ≤ b x → f x + ulp n < (q:ℝ) → ulp (m (x, n)) < g (x, q)) :
    AR f := by
  obtain ⟨B, hB, eB⟩ := (ha.absR.maxR hb.absR).size
  obtain ⟨u, hu, eu⟩ := hg.approx
  apply AF.bisect (p := fun x =>
    (x.2.2:ℝ) < a x.1 ∨
      ((x.2.2:ℝ) ≤ b x.1 ∧ u ((x.1, x.2.2), m (x.1, x.2.1)) ≤ 0)) hB
  · intro x
    obtain ⟨hla, hlb⟩ := max_le_iff.mp (le_trans (le_abs_self _) (eB x))
    exact abs_le.mpr ⟨(abs_le.mp hla).1.trans (hf x).1, (hf x).2.trans (abs_le.mp hlb).2⟩
  · with_reducible_and_instances fun_prop
  · dsimp only
    rintro x n q (h|⟨hq, h⟩)
    · linarith [(hf x).1, ulp_pos n]
    · by_contra! hh
      linarith [pos x n q hq hh, (abs_le.mp (eu (x, q) (m (x, n)))).1]
  · dsimp only
    intro x n q h
    by_contra! hh
    have hqa := not_lt.mp (fun h' => h (.inl h'))
    apply h
    exact .inr ⟨by linarith [(hf x).2, ulp_pos n],
      by linarith [neg x n q hqa hh, (abs_le.mp (eu (x, q) (m (x, n)))).2]⟩

/-- Variant: on the bracket `g` dominates the linear test
`(q - f) * ulp k` (i.e. correct sign and no smaller magnitude); at equality require vanishing.
-/
lemma AF.bracketLinear {f a b : α → ℝ} {g : α × ℚ → ℝ} {k : α → ℕ}
    (ha : FR a) (hb : FR b) (hf : ∀ x, a x ≤ f x ∧ f x ≤ b x)
    (hg : AR g) (hk : F k)
    (bound : ∀ x q, a x ≤ (q:ℚ) → (q:ℝ) ≤ b x →
      ∃ r, ulp (k x) ≤ r ∧ g (x, q) = ((q:ℝ) - f x) * r) : AR f := by
  refine AF.bracket (m := fun x => x.2 + k x.1) ha hb hf hg ?_ ?_ ?_
  · with_reducible_and_instances fun_prop
  · intro x n q hq h
    have := ulp_pos n
    obtain ⟨r, hr, e⟩ := bound x q hq (by linarith [(hf x).2])
    rw [e, ulp_add, ← neg_lt_neg_iff, neg_neg, ← neg_mul]
    exact mul_lt_mul (by linarith) hr (ulp_pos _) (by linarith)
  · intro x n q hq h
    have := ulp_pos n
    obtain ⟨r, hr, e⟩ := bound x q (by linarith [(hf x).1]) hq
    rw [e, ulp_add]
    exact mul_lt_mul (by linarith) hr (ulp_pos _) (by linarith)

@[fun_prop] lemma AF.sqrt {f : α → ℝ} (hf : AR f) :
    AR (fun x => Real.sqrt (f x)) := by
  obtain ⟨b, hb, h⟩ := hf.size
  refine AF.bracket (a := fun _ => 0) (b := fun x => 2^(b x))
    (g := fun x => (x.2:ℝ)^2 - max (f x.1) 0) (m := fun x => x.2+x.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact .zero
  · with_reducible_and_instances fun_prop
  · intro x
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    exact (le_abs_self _).trans ((h x).trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)))
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  · dsimp only
    intro x n q hq h'
    rw [← Real.sq_sqrt', ulp_add]
    nlinarith [ulp_pos n]
  · dsimp only
    intro x n q hq h'
    rw [← Real.sq_sqrt', ulp_add]
    nlinarith [ulp_pos n, Real.sqrt_nonneg (f x)]

@[fun_prop] lemma AF.normC {f : α → ℂ} (hf : AC f) : AR (fun x => ‖f x‖) :=
  hf.normSq.sqrt.congr (by simp [Complex.norm_def])

lemma AF.invPos {f : α → ℝ} {b : α → ℕ}
    (hf : AR f) (hb : F b) (h : ∀ x, ulp (b x) ≤ f x) : AR (fun x => (f x)⁻¹) := by
  refine AF.bracketLinear (a := fun _ => 0) (b := fun x => 2^(b x))
    (g := fun x => x.2 * f x.1 - 1)
    .zero ?_ ?_ ?_ hb ?_
  · with_reducible_and_instances fun_prop
  · intro x
    exact ⟨inv_nonneg.mpr ((ulp_pos _).le.trans (h x)),
      by simpa [ulp] using one_div_le_one_div_of_le (ulp_pos _) (h x)⟩
  · with_reducible_and_instances fun_prop
  · dsimp only
    intro x q _ _
    exact ⟨_, h x, by rw [sub_mul, inv_mul_cancel₀ ((ulp_pos _).trans_le (h x)).ne']⟩

open scoped ComplexConjugate

/-- Regularized reciprocal, exact from radius `ulp b` outwards. -/
def invClip (b : ℕ) (z : ℂ) : ℂ := conj z * ↑((max (ulp b ^ 2) (Complex.normSq z))⁻¹)

lemma invClip_eq {b : ℕ} {z : ℂ} (h : ulp b ≤ ‖z‖) : invClip b z = z⁻¹ := by
  have : ulp b ^ 2 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (ulp_pos _).le h 2
  rw [invClip, max_eq_right this, Complex.inv_def]

@[simp] lemma invClip_zero (b : ℕ) : invClip b 0 = 0 := by simp [invClip]

def invClipR (b : ℕ) (x : ℝ) : ℝ := (invClip b x).re

lemma invClipR_eq {b : ℕ} {x : ℝ} (h : ulp b ≤ |x|) : invClipR b x = x⁻¹ := by
  rw [invClipR, invClip_eq (by simpa using h), ← Complex.ofReal_inv, Complex.ofReal_re]

@[simp] lemma invClipR_zero (b : ℕ) : invClipR b 0 = 0 := by simp [invClipR]

namespace AF

variable {b : α → ℕ} {f : α → ℂ} {g : α → ℝ}

@[fun_prop] lemma clipInv (hf : AC f) (hb : F b) : AC (fun x => invClip (b x) (f x)) := by
  apply hf.conjC.mul
  apply ofReal
  apply invPos _ (hb.add hb)
  · intro x
    rw [ulp_add, pow_two]
    exact le_max_left _ _
  · with_reducible_and_instances fun_prop

@[fun_prop] lemma clipInvR (hg : AR g) (hb : F b) : AR (fun x => invClipR (b x) (g x)) :=
  (hg.ofReal.clipInv hb).re

lemma invC (hf : AC f) (hb : F b) (h : ∀ x, ulp (b x) ≤ ‖f x‖) : AC (fun x => (f x)⁻¹) :=
  (hf.clipInv hb).congr fun x => invClip_eq (h x)

lemma invR (hg : AR g) (hb : F b) (h : ∀ x, ulp (b x) ≤ |g x|) : AR (fun x => (g x)⁻¹) :=
  (hg.clipInvR hb).congr fun x => invClipR_eq (h x)

@[fun_prop] lemma invConst (c : ℂ) (hc : AC (fun _ : α => c)) :
    AC (fun _ : α => c⁻¹) := by
  by_cases h : c = 0
  · rw [h, inv_zero]; exact .zero
  · obtain ⟨b, hb⟩ := exists_ulp_lt (norm_pos_iff.mpr h)
    exact hc.invC (.const b) (fun _ => hb.le)

@[fun_prop] lemma invConstR (c : ℝ) (hc : AR (fun _ : α => c)) :
    AR (fun _ : α => c⁻¹) :=
  (invConst _ hc.ofReal).re.congr (fun _ => by rw [← Complex.ofReal_inv, Complex.ofReal_re])

end AF

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
