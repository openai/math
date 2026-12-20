module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Geom
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Draw
public import OAI.NumberTheory.EllipticRank.Apex.Register

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Finset

variable {σ I : Type} [Fintype I]

namespace Parts

theorem add_count {d k : ℕ} (i : I) (h : k ≤ d) :
    Fintype.card (Parts I (d-k)) ≤ #{p : Parts I d | k ≤ p i} := by
  let f (p : Parts I (d-k)) : Parts I d :=
    ⟨fun j => p j + if i=j then k else 0, by simp [sum_add_distrib,p.total,h]⟩
  have hi : Function.Injective f := by
    intro p q e
    ext j
    exact add_right_cancel (congrArg (fun a : Parts I d => a j) e)
  rw [←card_univ, ← card_image_of_injective _ hi]
  apply card_le_card
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  simp [f]

variable [Nonempty I]

theorem ratio_le {a : ℝ} {d : ℕ} (ha : 0 ≤ a) (hd : Fintype.card I * a ≤ d+1) :
    Burke.ratio a * Fintype.card (Parts I (d+1)) ≤ (Fintype.card (Parts I d) : ℝ) := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  have e : (d+1)*Fintype.card (Parts I (d+1)) = (N+d)*Fintype.card (Parts I d) := by
    rw [card,card]
    change (d+1)*(N+(d+1)-1).choose _ = _
    have h := Nat.add_one_mul_choose_eq (N+d-1) d
    rw [show N+d-1+1 = N+d by omega] at h
    simpa [←add_assoc,mul_comm,N] using h.symm
  have r : ratio a ≤ (d+1)/(N+d:ℝ) := by cash unfold [ratio,N]
  refine (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  exact_mod_cast e.le

theorem pow_card {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {d : ℕ}
    (hd : Fintype.card I * a + k ≤ d) :
    ratio a ^ k * Fintype.card (Parts I d) ≤ (Fintype.card (Parts I (d-k)) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lt : k < d := by cash
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by cash)) (ratio_nonneg a)).trans ?_
    rw [show d-k = d-(k+1)+1 by omega]
    exact ratio_le ha (by cash)

/-- Weak composition coordinate covers geometric upper tail (finite subsum)
if total exceeds length times mean by at least the cutoff. -/
theorem geom_le (i : I) {a : ℝ} {k d : ℕ} (s : Finset ℕ) (ha : 0 ≤ a)
    (hd : Fintype.card I * a + k ≤ d) :
    (∑ n ∈ s with k ≤ n, (geom a).w n) ≤
      ∑ p : Parts I d with k ≤ p i, (Fintype.card (Parts I d) : ℝ)⁻¹ := by
  have h : (∑ n ∈ s with k ≤ n, (geom a).w n) ≤ ratio a ^ k := by
    simpa [sum_filter] using sum_le_hasSum s
      (fun n _ => mul_nonneg ((geom a).nn n)
        (by split <;> norm_num : 0 ≤ if k ≤ n then (1:ℝ) else 0))
      (geom_tail a k)
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
  apply h.trans
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (pow_card ha k hd).trans (Nat.cast_le.mpr (add_count i (by cash)))

end Parts

variable [Fintype σ]

open Filter
open scoped Topology

/-- Uniform-register average covers given strict lower bound on
geometric expectation, once all
register totals exceed the requested means times length by enough. -/
theorem survey {A : σ → ℝ} (nn : ∀ s, 0 ≤ A s) (f : (σ → ℕ) → ℝ)
    (mono : Monotone f) (fn : ∀ z, 0 ≤ f z)
    {a b : ℝ} (h : (iid A).Mean f a) (lt : b < a) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : σ → ℕ),
      (∀ s, Fintype.card J * A s + N ≤ D s) →
      b ≤ (∑ m : Reg J D, f (m.copy i)) / Fintype.card (Reg J D) := by
  have hh : Tendsto (fun t : Finset _ => ∑ z ∈ t, (iid A).w z * f z)
      atTop (𝓝 a) := h
  obtain ⟨t, ht⟩ := (hh.eventually (eventually_gt_nhds lt)).exists
  let N := t.sup fun z => univ.sup z
  refine ⟨N, fun J _ i D hd => ?_⟩
  have : Nonempty J := ⟨i⟩
  have hdraw := Draw.dominate
    (Y := fun s => Parts J (D s))
    (fun _ p => p i) (fun s => (geom (A s)).w) (fun s => (geom (A s)).nn)
    (fun s _ => (Fintype.card (Parts J (D s)):ℝ)⁻¹) (fun _ _ => by positivity)
    f mono fn (fun _ => range (N+1))
    (fun s k hk => Parts.geom_le i _ (nn s) <| by cash [mem_range.mp hk,hd s])
    (t := t) (fun z hz s => mem_range.mpr <| Nat.lt_succ_of_le <|
      (le_sup (f := z) (mem_univ s)).trans (le_sup (f := fun z => univ.sup z) hz))
  refine (ht.le.trans hdraw).trans ?_
  rw [←mul_sum,div_eq_inv_mul]
  simp [Reg,Fintype.card_pi]
  exact le_rfl

end OAI.NumberTheory.EllipticRank.Apex
