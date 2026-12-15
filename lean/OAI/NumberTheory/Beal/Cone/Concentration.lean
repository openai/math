module
public import OAI.NumberTheory.Beal.Cone.Deficit

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

open Filter
variable {n : ℕ} {X : Type} [Fintype X]

/-- If a collection `Z` of words has cost at most `B` per word,
its log size is bounded in terms of `B` and the single-letter Kraft sum. -/
theorem kraft {Z : Type} [Finite Z] [Nonempty Z]
    {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B : ℝ} (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d)
    (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  let W (w : Fin n → X) := ∏ i, Real.exp (-c (w i))
  have hw : ∑ w, W w ≤ Real.exp d ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc n)
    exact le_of_eq (by simpa [W] using
      (Fintype.prod_sum (fun (_ : Fin n) x => Real.exp (-c x))).symm)
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos),Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' (Real.exp_pos B), div_eq_mul_inv,← Real.exp_neg]
  calc
    _ = ∑ _z : Z, Real.exp (-B) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ z, W (e z) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      unfold W
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (h z))
    _ = ∑ w ∈ Finset.univ.image e, W w := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ w, W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ ≤ _ := hw

/-! ### A large color class must have good payoff control -/

private def ind (x y : X) : ℝ := if y = x then 1 else 0

private def Bad (ε : ℝ) (w : Fin n → X) (x : X) : Prop :=
  n * ((1+ε) / Nat.card X) < ∑ i, ind x (w i)

/-- Color words by one violation, if any. -/
private def color (ε : ℝ) (n : ℕ) (w : Fin n → X) : Option X :=
  if h : ∃ x, Bad ε w x then some h.choose else none

variable {ε : ℝ} {w : Fin n → X}

private theorem color_bad {x : X} (h : color ε n w = some x) : Bad ε w x := by
  unfold color at h
  split at h
  · rename_i k
    rw [← Option.some.inj h]; exact k.choose_spec
  · contradiction

private theorem color_good (h : color ε n w = none)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  have hb (x : X) : ¬ Bad ε w x := by
    intro k
    rw [color, dite_eq_left (show ∃ x, Bad ε w x from ⟨_,k⟩)] at h
    contradiction
  calc
    _ = ∑ i, ∑ x, ind x (w i) * f x := by simp [ind]
    _ ≤ ∑ x, n * ((1+ε)/Nat.card X) * f x := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt (hb x)) (hf x)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem small_bad (X : Type) [Fintype X] [Nonempty X] (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} (s : Finset (Fin n → X)), s.Nonempty → ∀ x : X,
      (∀ w ∈ s, color ε n w = some x) →
      n * δ ≤ n * Real.log (Nat.card X) - Real.log (Nat.card s) := by
  let N : ℝ := Nat.card X
  have hN : 0 < N := Nat.cast_pos.mpr Nat.card_pos
  let t := Real.log (1+ε)
  have ht : 0 < t := Real.log_pos (by linarith)
  have et : Real.exp t = 1+ε := Real.exp_log (by positivity)
  refine ⟨(t*(1+ε) - ε)/N,div_pos ?_ hN, ?_⟩
  · have h := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne'))
      (Real.exp_pos t)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,et] at h
    linear_combination h
  intro n s hs x hx
  have := hs.to_subtype
  let c (y : X) := -t * ind x y
  have hc : ∑ y, Real.exp (-c y) ≤ Real.exp (Real.log N + ε/N) := by
    have e (y : X) : Real.exp (-c y) = 1 + (if y = x then ε else 0) := by
      by_cases he : y = x <;> simp [c,ind,he,et]
    have e' : ∑ y, Real.exp (-c y) = N + ε := by
      simp [e,N,Nat.card_eq_fintype_card,Finset.sum_add_distrib]
    rw [e',Real.exp_add,Real.exp_log hN]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε/N)) hN.le
    rwa [mul_add,mul_div_cancel₀ _ hN.ne',mul_one, add_comm] at h
  have hc' (w : s) : ∑ i, c (w.val i) ≤ -t * (n * ((1+ε)/N)) := by
    simp only [c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonpos_left (le_of_lt (color_bad (hx w w.2))) (neg_nonpos.mpr ht.le)
  change (n:ℝ) * _ ≤ n * Real.log N - _
  linear_combination kraft Subtype.val_injective c hc hc'

/-! ### Concentration -/

variable [Nonempty X] {L : PriceModel}

theorem concentration {b : Body L X} (R : Rows X) (hb : b.Sep) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∃ (n : ℕ) (s : Finset (Fin n → X)),
      0 < n ∧ s.Nonempty ∧
      n * ((b.backed R r).ord - ε) ≤ ((b.backed R r).batch s).ord ∧
      ∀ w ∈ s, ∀ f : X → ℝ, (∀ x, 0 ≤ f x) →
        ∑ i, f (w i) ≤ n * (1+ε) * ((∑ x, f x) / Nat.card X) := by
  obtain ⟨K,hK⟩ := deficit R hb
  obtain ⟨δ,hδ,hbad⟩ := small_bad X hε
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop ((K+ε)/δ)] with r hr hlarge
  obtain ⟨n,s,clr,hn,hs,hc,hnear⟩ := monochromatic (b.sep_backed R r) (color ε) hε
  refine ⟨n,s,hn,hs,hnear,?_⟩
  cases clr with
  | none => exact fun w hw => color_good (hc w hw)
  | some x =>
    exfalso
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hδ).mp hlarge)
      (show (0:ℝ) < n from Nat.cast_pos.mpr hn)
    apply lt_irrefl (0:ℝ)
    linear_combination h + mul_le_mul_of_nonneg_left (hbad s hs x hc) hr + hK hr hs + hnear

end OAI.NumberTheory.Beal.Cone.Proof
