module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff.Tensor
public import Mathlib.Order.Filter.Basic

/-!
# A Leibniz shortening argument

For a sum of `n` simple tensors, words of length at most `n` dominate
all weighted word coefficients. This holds whenever the motions contract.
If the contraction inequalities hold eventually along a filter for each
Taylor coefficient, domination holds eventually for each word.

Apply the Taylor operator of a letter at order `j > 0` to the coefficient
of a word `w`. In the Leibniz expansion, the term of left order zero
prepends the letter to `w`. The term of left order `j` differentiates the
left factor and keeps `w` unchanged. Once the intermediate terms satisfy
a bound, bounding either extreme is equivalent to bounding the other
(`Gauge.exchange`).

Scale the tensor so one left factor is one. A positive-order coefficient
on the left kills this summand. Induction on the number of summands then
bounds the longer word. The argument needs no bound on Taylor orders.
-/

open OAI.RingTheory

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff

open FormalMotion

noncomputable section

open TensorProduct Finset Filter

universe u v

variable {k K ι X : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Left

variable (σ : ι → FormalMotion A)

/-- Taylor coefficient operator on the left tensor factor. -/
def taylorLeft (i : ι) (j : ℕ) : RelativeTensor A →ₗ[k] RelativeTensor A :=
  ((σ i).taylor j).rTensor A

lemma taylorLeft_tmul (i : ι) (j : ℕ) (a : K) (b : A) :
    taylorLeft σ i j (a ⊗ₜ[k] b) = (σ i).taylor j a ⊗ₜ[k] b :=
  LinearMap.rTensor_tmul ..

lemma taylorLeft_zero (i : ι) (t : RelativeTensor A) : taylorLeft σ i 0 t = t := by
  induction t using TensorProduct.inductionOn <;> simp [taylorLeft_tmul, *]

lemma taylor_coeff (i : ι) (j : ℕ) (w : Word ι) (t : RelativeTensor A) :
    (σ i).taylor j (coeff σ w t) =
      ∑ p ∈ antidiagonal j, coeff σ (w.pre i p.2) (taylorLeft σ i p.1 t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [taylorLeft_tmul, coeff_tmul, FormalMotion.taylor_mul]
  | add _ _ ha hb => simp [ha, hb, sum_add_distrib]

end Left

lemma mem_iff_mem_of_sum_mem {R I : Type*} [AddCommGroup R] {B : AddSubgroup R} {s : Finset I}
    {f : I → R} (h : ∑ a ∈ s, f a ∈ B) (x y : I) (hx : x ∈ s) (hy : y ∈ s)
    (hrest : ∀ a ∈ s, a ≠ x → a ≠ y → f a ∈ B) :
    f x ∈ B ↔ f y ∈ B := by
  classical
  by_cases e : y = x
  · rw [e]
  have hm : f x + f y ∈ B := by
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ (mem_erase.mpr ⟨e, hy⟩),
      ← add_assoc] at h
    refine (B.add_mem_cancel_right (B.sum_mem ?_)).mp h
    intro a ha
    simp only [mem_erase] at ha
    exact hrest _ ha.2.2 ha.2.1 ha.1
  exact ⟨fun h => (B.add_mem_cancel_left h).mp hm, fun h => (B.add_mem_cancel_right h).mp hm⟩

/-- Abstracting the estimates: additive balls containing coefficients
that meet a bound when charged a given cost. -/
structure Gauge (σ : ι → FormalMotion A) (Δ : Type*) [AddCommMonoid Δ] where
  ball : Δ → AddSubgroup K
  cost : ι → Δ
  contracts : ∀ i j q f, f ∈ ball q → (σ i).taylor j f ∈ ball (q + j • cost i)
  scaled : ∀ a, ∃ r : Δ, ∀ q f, (a * f ∈ ball q ↔ f ∈ ball (r + q))

namespace Gauge

variable {σ : ι → FormalMotion A} {Δ : Type*} [AddCommMonoid Δ] (g : Gauge σ Δ)

/-- Estimate for a word coefficient, charging some offset plus word cost. -/
def CoeffBound (q : Δ) (t : RelativeTensor A) (w : Word ι) : Prop :=
  coeff σ w t ∈ g.ball (q + w.cost g.cost)

/-- Length ≤ `n` detects whether every word satisfies the coefficient bound. -/
def Detects (n : ℕ) (t : RelativeTensor A) : Prop :=
  ∀ q : Δ, (∀ w : Word ι, w.length ≤ n → g.CoeffBound q t w) → ∀ w, g.CoeffBound q t w

variable {n : ℕ} {t : RelativeTensor A}

lemma detects_smul (h : g.Detects n t) (a : K) : g.Detects n (a • t) := by
  obtain ⟨r, hr⟩ := g.scaled a
  intro q
  simp only [CoeffBound, map_smul, smul_eq_mul, hr, ← add_assoc]
  exact h _

lemma exchange (i : ι) (j : ℕ) {q : Δ} {w : Word ι} (h : g.CoeffBound q t w)
    (lower : ∀ e : ℕ, 0 < e → e < j → ∀ v, g.CoeffBound (q + e • g.cost i) (taylorLeft σ i e t) v) :
    g.CoeffBound q t (w.pre i j) ↔ g.CoeffBound (q + j • g.cost i) (taylorLeft σ i j t) w := by
  have ht := g.contracts i j _ _ h
  rw [taylor_coeff, add_right_comm] at ht
  suffices hrest : ∀ p ∈ antidiagonal j, p ≠ (0, j) → p ≠ (j, 0) →
      coeff σ (w.pre i p.2) (taylorLeft σ i p.1 t) ∈ g.ball (q + j • g.cost i + w.cost g.cost) by
    simpa only [CoeffBound, taylorLeft_zero, Word.pre_zero, Word.cost_pre, add_assoc] using
      mem_iff_mem_of_sum_mem ht (0, j) (j, 0) (by simp) (by simp) hrest
  rintro ⟨e, d⟩ hed h₁ h₂
  simp only [mem_antidiagonal, ne_eq, Prod.mk.injEq] at hed h₁ h₂
  have he : 0 < e := by omega
  have he' : e < j := by omega
  simpa only [CoeffBound, Word.cost_pre, ← hed, add_smul, add_assoc] using lower e he he' (w.pre i d)

lemma detects_succ
    (hd : ∀ i j, 0 < j → g.Detects n (taylorLeft σ i j t)) : g.Detects (n + 1) t := by
  intro q short
  have aux (i : ι) (j : ℕ) (hj : 0 < j) :
      ∀ v, g.CoeffBound (q + j • g.cost i) (taylorLeft σ i j t) v := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      apply hd i j hj
      -- Need only words of length ≤ n, where exchange goes to length ≤ n + 1.
      intro w hw
      have h := short w (hw.trans (Nat.le_succ _))
      refine (g.exchange i j h (fun e he he' => ih e he' he)).mp ?_
      exact short _ (by rw [Word.length_pre i w hj]; omega)
  -- Exchange in the other direction now propagates goodness to long words.
  intro w
  induction w using Word.recPre with
  | nil => exact short _ (by simp)
  | pre i j w hj ih =>
    exact (g.exchange i j ih (fun e he _ => aux i e he)).mpr (aux i j hj w)

lemma detects_sum (n : ℕ) (a : Fin n → K) (b : Fin n → A) :
    g.Detects n (∑ i, a i ⊗ₜ[k] b i) := by
  induction n with
  | zero =>
    intro _ _ _
    simp [CoeffBound]
  | succ n ih =>
    -- Scale by r so all positive derivatives will drop the first summand.
    obtain ⟨r, hr, ha⟩ : ∃ r : K, r ≠ 0 ∧ (r * a 0 = 0 ∨ r * a 0 = 1) := by
      by_cases h : a 0 = 0
      · exact ⟨1, by simp [h]⟩
      · exact ⟨(a 0)⁻¹, by simp [h]⟩
    suffices hs : g.Detects (n + 1) (r • (∑ i, a i ⊗ₜ[k] b i)) by
      simpa only [inv_smul_smul₀ hr] using g.detects_smul hs r⁻¹
    apply g.detects_succ
    intro i j hj
    have hd : (σ i).taylor j (r * a 0) = 0 := by
      rcases ha with ha | ha
      · rw [ha, map_zero]
      · rw [ha, FormalMotion.taylor_one, ite_eq_right hj.ne']
    rw [smul_sum, map_sum, Fin.sum_univ_succ]
    simp only [smul_tmul', smul_eq_mul, taylorLeft_tmul, hd, zero_tmul, zero_add]
    exact ih _ _

end Gauge

section Estimate

variable (l : Filter X) (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)
  (t : RelativeTensor A) (N : ℕ)

/-- UnitBall for comparison to terms up to length `N`. -/
def shortBall (q : X → WithBot Γ) : AddSubgroup K where
  carrier := {f | ∀ᶠ x in l, ∃ w : Word ι,
    w.length ≤ N ∧ m x f + q x ≤ weightedValue σ (m x) (c x) w t}
  zero_mem' := Eventually.of_forall fun _ => ⟨.nil, by simp⟩
  neg_mem' := by simp
  add_mem' := by
    intro f g hf hg
    refine (hf.and hg).mono ?_
    rintro x ⟨⟨w, hw, h₁⟩, ⟨v, hv, h₂⟩⟩
    rcases le_max_iff.mp ((m x).map_add f g) with h | h
    · exact ⟨w, hw, (add_le_add h le_rfl).trans h₁⟩
    · exact ⟨v, hv, (add_le_add h le_rfl).trans h₂⟩

lemma mem_shortBall (q : X → WithBot Γ) (f : K) :
    f ∈ shortBall l σ m c t N q ↔
      ∀ᶠ x in l, ∃ w : Word ι, w.length ≤ N ∧ m x f + q x ≤ weightedValue σ (m x) (c x) w t :=
  Iff.rfl

def shortGauge (hc : ∀ i j f, ∀ᶠ x in l, m x ((σ i).taylor j f) + ↑(j • c x i) ≤ m x f) :
    Gauge σ (X → WithBot Γ) where
  ball := shortBall l σ m c t N
  cost i x := c x i
  contracts := by
    intro i j q f
    simp only [mem_shortBall]
    intro hf
    refine (hf.and (hc i j f)).mono ?_
    rintro x ⟨⟨w, hw, h⟩, h'⟩
    refine ⟨w, hw, ?_⟩
    rw [Pi.add_apply, Pi.smul_apply, ← WithBot.coe_nsmul, add_comm (q x), ← add_assoc]
    exact (add_le_add h' le_rfl).trans h
  scaled := by
    intro a
    use fun x => m x a
    intro q f
    simp [mem_shortBall, add_assoc, add_left_comm]

end Estimate

/-- If every Taylor coefficient eventually contracts, then for any fixed tensor
each word is eventually dominated by a word of uniformly bounded length. -/
public theorem exists_length_bound [Finite ι] (l : Filter X)
    (σ : ι → FormalMotion A) (m : X → LogValuation K Γ) (c : X → ι → Γ)
    (hc : ∀ i j f, ∀ᶠ x in l, m x ((σ i).taylor j f) + ↑(j • c x i) ≤ m x f)
    (t : RelativeTensor A) :
    ∃ N : ℕ, ∀ w : Word ι, ∀ᶠ x in l, ∃ w' : Word ι,
      w'.length ≤ N ∧ weightedValue σ (m x) (c x) w t ≤ weightedValue σ (m x) (c x) w' t := by
  obtain ⟨n, a, b, ht⟩ := exists_sum_tmul_eq t
  let g := shortGauge l σ m c t n hc
  have hcost (x : X) (w : Word ι) : w.cost g.cost x = ↑(w.cost (c x)) := by
    induction w using Word.recPre with
    | nil => simp
    | pre i j w _ ih =>
      rw [Word.cost_pre, Word.cost_pre, Pi.add_apply, Pi.smul_apply, ih,
        WithBot.coe_add, WithBot.coe_nsmul]
      rfl
  have coeffBound (w : Word ι) : g.CoeffBound 0 t w ↔ ∀ᶠ x in l, ∃ v : Word ι, v.length ≤ n ∧
      weightedValue σ (m x) (c x) w t ≤ weightedValue σ (m x) (c x) v t := by
    rw [Gauge.CoeffBound, zero_add]
    change _ ∈ shortBall l σ m c t n (w.cost g.cost) ↔ _
    simp only [mem_shortBall, hcost, weightedValue]
  have short (w : Word ι) (hw : w.length ≤ n) : g.CoeffBound 0 t w :=
    (coeffBound w).mpr (Eventually.of_forall fun _ => ⟨w, hw, le_rfl⟩)
  have detects : g.Detects n t := by rw [ht]; exact g.detects_sum n a b
  exact ⟨n, fun w => (coeffBound w).mp (detects _ short w)⟩

end

end OAI.AlgebraicGeometry.Resolution.Simultaneous.OrbitCutoff
