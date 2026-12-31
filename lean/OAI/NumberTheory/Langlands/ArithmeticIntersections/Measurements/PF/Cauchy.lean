module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Archimedean coefficient bounds

Polydisk coefficient estimate, by finite averaging.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Cauchy

open MvPolynomial

variable {I Z : Type} [Fintype I]

private def χ (m : I → ℕ) (x : I → ℂ) : ℂ := ∏ i, x i ^ m i

private lemma χ_mul (m : I → ℕ) (x y) : χ m (x*y) = χ m x * χ m y := by
  simp [χ,mul_pow,Finset.prod_mul_distrib]

private lemma χ_norm (m : I → ℕ) (x) (h : ∀ i, ‖x i‖ = 1) :
    ‖χ m x‖ = 1 := by simp [χ,norm_prod,h]

private lemma opposite_pow (a b : ℕ) (hne : a ≠ b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^a = -(z^b) := by
  wlog h : b < a generalizing a b
  · obtain ⟨z,hz,e⟩ := this b a hne.symm (by omega)
    exact ⟨z,hz,by rw [e,neg_neg]⟩
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (show a-b > 0 by omega)
  refine ⟨z, (pow_left_inj₀ (norm_nonneg _) zero_le_one (show a-b ≠ 0 by omega)).mp ?_, ?_⟩
  · rw [← norm_pow,e]; simp
  nth_rw 1 [← Nat.sub_add_cancel h.le]
  rw [pow_add,e,neg_one_mul]

private lemma opposite {m n : I → ℕ} (hne : m ≠ n) :
    ∃ x, (∀ i, ‖x i‖ = 1) ∧ χ n x = -χ m x := by
  classical
  obtain ⟨i,h⟩ : ∃ i, n i ≠ m i := by by_contra! h; exact hne (funext h).symm
  obtain ⟨z,hz,e⟩ := opposite_pow _ _ h
  let x j := if j = i then z else 1
  have k p : χ p x = z ^ p i := by
    unfold χ; rw [Finset.prod_eq_single i]
    · simp [x]
    · intro j _ hj; simp [x,hj]
    simp
  exact ⟨x, fun j => by dsimp [x]; split; exact hz; simp, by rw [k,k,e]⟩

private lemma one (s : Finset Z) (m : I → ℕ) (n : Z → I → ℕ) (hne : ∀ z ∈ s, m ≠ n z)
    (a : ℂ) (b : Z → ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (M : ℝ)
    (h : ∀ x, (∀ i, ‖x i‖ = r i) →
      ‖a * χ m x + ∑ z ∈ s, b z * χ (n z) x‖ ≤ M) :
    ‖a‖ * (∏ i, r i ^ m i) ≤ M := by
  classical
  induction s using Finset.induction_on generalizing b a M with
  | empty =>
    have hr' i : |r i| = r i := abs_of_nonneg (hr i)
    simpa [χ,norm_prod,hr'] using h (fun i => r i) (by simp [hr'])
  | @insert z s hz ih =>
    obtain ⟨u,hu,e⟩ := opposite (hne z (by simp))
    let c i := χ m u * b i + b i * χ (n i) u
    have A := ih (fun _ h => hne _ (Finset.mem_insert_of_mem h)) (2 * χ m u * a) c (M+M)
    rw [norm_mul,norm_mul,χ_norm m u hu,Complex.norm_ofNat] at A
    apply (show (2 * 1 * ‖a‖ * (∏ i, r i ^ m i) ≤ M+M) → _ from fun _ => by linarith)
    apply A
    intro x hx
    let p (x) := a * χ m x + ∑ i ∈ insert z s, b i * χ (n i) x
    have e1 : (∑ i ∈ s, c i * χ (n i) x) =
        χ m u * (∑ i ∈ s, b i * χ (n i) x) + ∑ i ∈ s, b i * χ (n i) (u*x) := by
      simp [χ_mul,c,add_mul,mul_assoc, Finset.mul_sum,Finset.sum_add_distrib]
    rw [e1]
    suffices ‖χ m u * p x + p (u*x)‖ ≤ M+M by
      apply le_trans _ this
      apply le_of_eq; congr 1
      unfold p
      rw [Finset.sum_insert hz,Finset.sum_insert hz,χ_mul,χ_mul,e]
      ring
    apply (norm_add_le ..).trans
    rw [norm_mul,χ_norm m u hu,one_mul]
    exact add_le_add (h x hx) (h _ fun i => by simp [hu,hx])

private lemma piece (s : Finset Z) (m : Z → I → ℕ) (a : Z → ℂ) (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (M : ℝ)
    (h : ∀ x, (∀ i, ‖x i‖ = r i) → ‖∑ z ∈ s, a z * χ (m z) x‖ ≤ M)
    {z} (hz : z ∈ s) (hne : ∀ i ∈ s, m z = m i → i = z) :
    ‖a z‖ * (∏ i, r i ^ m z i) ≤ M := by
  classical
  refine one (s.erase z) _ m (fun i hi he => ?_) _ a r hr M fun x hx => ?_
  · exact (Finset.mem_erase.mp hi).1 (hne i (Finset.mem_erase.mp hi).2 he)
  · rw [add_comm,Finset.sum_erase_add _ _ hz]
    exact h x hx

lemma coeff_le (p : MvPolynomial I ℂ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (M : ℝ)
    (h : ∀ x, (∀ i, ‖x i‖ = r i) → ‖eval x p‖ ≤ M)
    (z : I →₀ ℕ) :
    ‖p.coeff z‖ * (∏ i, r i ^ z i) ≤ M := by
  by_cases he : p.coeff z = 0
  · have hx := h (fun i => r i) (by simp [abs_of_nonneg,hr])
    simpa [he] using (norm_nonneg _).trans hx
  exact piece p.support (fun k => k) (fun k => p.coeff k) r hr M
    (fun x hx => by simpa [eval_eq',χ] using h x hx) (mem_support_iff.mpr he)
    (fun _ _ he => DFunLike.coe_injective he.symm)

/-- Leading degree bound from a single circle. Hypothesis:
strictly lower i-degree on every other coefficient. -/
lemma leading (p : MvPolynomial I ℂ) (i : I) (k : ℕ)
    (htop : p.coeff (Finsupp.single i k) = 1)
    (hlow : ∀ z, p.coeff z ≠ 0 → k ≤ z i → z = Finsupp.single i k)
    (y : I → ℂ) (r : I → ℝ) (hr : ∀ j, 0 ≤ r j) (M : ℝ)
    (h : ∀ x, (∀ j, ‖x j - y j‖ ≤ r j) → ‖eval x p‖ ≤ M) :
    r i ^ k ≤ M := by
  classical
  let m := Finsupp.single i k
  let f (z : I →₀ ℕ) (l : ℕ) : ℂ :=
    (p.coeff z * ∏ j ∈ Finset.univ.erase i, y j ^ z j) *
      (y i ^ (z i - l) * (z i).choose l)
  have hmi : m i = k := Finsupp.single_eq_same
  have hf : f m k = 1 := by
    dsimp [f]
    have hp : (∏ j ∈ Finset.univ.erase i, y j ^ m j) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [m,(Finset.mem_erase.mp hj).1]
    rw [hp, hmi, htop]; simp
  suffices ‖f m k‖ * (∏ _ : Unit, r i ^ k) ≤ M by simpa [hf]
  refine piece (p.support.sigma fun z => Finset.range (z i+1))
    (fun z _ => z.2) (fun z => f z.1 z.2) (fun _ : Unit => r i) (fun _ => hr _) M
    ?_ (z := ⟨m,k⟩) ?_ ?_
  · intro x hx
    let u j := if j = i then x () + y i else y j
    have hu := h u (fun j => by
      by_cases hj : j = i
      · subst j; simp [u,hx]
      simp [u,hj,hr])
    rw [Finset.sum_sigma]
    refine le_trans (le_of_eq (congrArg norm ?_)) hu
    rw [eval_eq']
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hp : (∏ j ∈ Finset.univ.erase i, u j ^ z j) =
        (∏ j ∈ Finset.univ.erase i, y j ^ z j) :=
      Finset.prod_congr rfl fun j hj => by simp [u,(Finset.mem_erase.mp hj).1]
    rw [hp, show u i = x () + y i by simp [u], add_pow,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp [χ,f]; ring
  · simp [mem_support_iff,m,htop]
  · rintro ⟨z,l⟩ hz he
    have hl : k = l := congrFun he ()
    subst l
    simp only [Finset.mem_sigma,mem_support_iff,Finset.mem_range] at hz
    rw [hlow _ hz.1 (by omega)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Cauchy
