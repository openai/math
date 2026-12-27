module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Bucket


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
open Finset Classical Filter Topology

variable {α β T : Type} [Fintype α] [Fintype β] [Fintype T]

namespace Dist

variable (p : Dist α)

private lemma avg_zero (f : α → ℝ) (hf : p.avg f = 0) (n) (i j : Fin n) (h : i ≠ j) :
    (p.block n).avg (fun x => f (x i) * f (x j)) = 0 := by
  let g (k : Fin n) (a) := (if k = i then f a else 1) * (if k = j then f a else 1)
  have : ∏ k, p.avg (g k) = 0 :=
    prod_eq_zero (mem_univ i) (by simpa [g,h] using hf)
  rw [← this]
  unfold avg
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib,g]
  simp [block, pi]

private lemma variance (f : α → ℝ) (hf : p.avg f = 0) (n) :
    (p.block n).avg (fun x => (∑ i, f (x i))^2) = n * p.avg (fun x => (f x)^2) := by
  simp_rw [sq, sum_mul, mul_sum, avg_sum]
  refine (sum_congr (g := fun _ => p.avg (fun x => f x * f x)) rfl (fun i _ => ?_)).trans ?_
  · rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ h => p.avg_zero f hf _ i _ h.symm)]
    exact (p.block n).avg_map (fun x => x i) p
      (fun a => (pr_apply (fun _ => p) i (· = a)).trans (p.pr_single a)) (fun x => f x * f x)
  · simp

lemma weakLaw (f : α → ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (p.block n).pr (fun x => n * (p.avg f + η) < ∑ i, f (x i))) atTop (𝓝 0) := by
  let g x := f x - p.avg f
  let v := p.avg (fun x => (g x)^2)
  have hv : p.avg g = 0 := by simp [g, avg_sub, avg_const]
  refine squeeze_zero' (Eventually.of_forall (fun _ => pr_nonneg ..)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (v / η^2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : v / η^2 / n = n * v / (n*η)^2 := by field_simp
  rw [h, le_div_iff₀ (by positivity), ← p.variance _ hv _]
  rw [pr, event, sum_mul]
  refine sum_le_sum (fun x _ => ?_)
  split
  · rename_i a
    apply mul_le_mul_of_nonneg_left _ (pos _ _).le
    apply pow_le_pow_left₀ (by positivity)
    simp [g, sum_sub_distrib]
    linarith
  · rw [zero_mul]
    exact mul_nonneg (pos _ _).le (sq_nonneg _)

end Dist

/-- Public header: reveal failure flag, also original strings on failure. -/
def header {α : Type} (fail : α → Prop) (x : α) : Option α :=
  if fail x then some x else none

structure Typical (H Y : T → Setoid α) (n : ℕ) where
  m : T → ℕ
  fail : (Fin n → α) → Prop
  encode : (x : Fin n → α) → ∀ t, Bits (m t)
  agree : ∀ t x z, header fail x = header fail z → many n (H t) x z →
    (encode x t = encode z t ↔ many n (Y t) x z)

namespace Typical

variable (p : Dist α) (H Y : T → Setoid α)

private lemma typical {η : ℝ} (hp : 0 < η) :
    ∃ b : ∀ n, Typical H Y n,
      Tendsto (fun n => (p.block n).pr (b n).fail) atTop (𝓝 0) ∧
      ∀ t, Tendsto (fun n => (b n).m t * Real.log 2 / n) atTop
        (𝓝 (p.fee (H t) (Y t) + η)) := by
  let r t := p.fee (H t) (Y t) + η
  let bad n t (x : Fin n → α) := n * r t < (p.block n).info (many n (H t)) (many n (Y t)) x
  let fail n x := ∃ t, bad n t x
  let m (n : ℕ) t := ⌈(r t / Real.log 2) * n⌉₊
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have size n t : n * r t ≤ (m n t) * Real.log 2 := by
    rw [← div_le_iff₀ two, mul_comm, mul_div_right_comm]
    exact Nat.le_ceil _
  choose enc he using (fun n t => (p.block n).bucket (many n (H t)) (many n (Y t)) (m n t))
  let b n : Typical H Y n :=
    { m := m n
      fail := fail n
      encode := fun x t => if fail n x then (fun _ => false) else enc n t x
      agree := by
        intro t x z e c
        simp only [header] at e
        split_ifs at * <;> cases e
        · exact iff_of_true rfl ((many ..).refl' _)
        · rename_i hx hz
          exact he n t x z ((le_of_not_gt fun h => hx ⟨t,h⟩).trans (size n t))
             ((le_of_not_gt fun h => hz ⟨t,h⟩).trans (size n t)) c }
  refine ⟨b, ?_, ?_⟩
  · refine squeeze_zero (fun _ => Dist.pr_nonneg ..) (fun n => (p.block n).pr_exists (bad n)) ?_
    rw [← show ∑ _ : T, (0:ℝ) = 0 from sum_const_zero]
    exact tendsto_finsetSum _ fun t _ =>
      by simpa [bad, Dist.info_block, Dist.avg_info, r] using p.weakLaw (p.info (H t) (Y t)) hp
  · intro t
    have h₀ : 0 ≤ r t := add_nonneg (p.fee_nonneg ..) hp.le
    have h := ((tendsto_nat_ceil_mul_div_atTop (div_nonneg h₀ two.le)).comp
      tendsto_natCast_atTop_atTop).mul_const (Real.log 2)
    rw [div_mul_cancel₀ _ two.ne'] at h
    simp_rw [mul_div_right_comm _ (Real.log 2)]
    exact h

def allowance {n} (b : Typical H Y n) :=
  Real.log 2 + (p.block n).pr b.fail * (n * Real.log (Fintype.card α))

theorem rates (K A : ℝ) (w : T → ℝ)
    (econ : ∀ n (b : Typical H Y n), n * A ≤
      ∑ t, w t * (b.m t * Real.log 2) + K * b.allowance p H Y) :
    A ≤ ∑ t, w t * p.fee (H t) (Y t) := by
  suffices ∀ η : ℝ, 0 < η → A ≤ ∑ t, w t * (p.fee (H t) (Y t) + η) by
    have c : Continuous (fun η : ℝ => ∑ t, w t * (p.fee (H t) (Y t) + η)) := by fun_prop
    simpa using ge_of_tendsto (c.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall this)
  intro η hp
  obtain ⟨b,hfail,hm⟩ := typical p H Y hp
  have lim := (tendsto_finsetSum univ fun t _ => (hm t).const_mul (w t)).add
    (((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
      (hfail.mul_const (Real.log (Fintype.card α)))).const_mul K)
  simp only [zero_mul, add_zero, mul_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (n : ℝ))]
  refine (econ n (b n)).trans_eq ?_
  rw [mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun _ _ => ?_
    field_simp
  · unfold allowance
    field_simp

end Typical

namespace Dist

variable (p : Dist α)

/-- Symmetry: within every history the possible masked strings are interchangeable
by pad toggles. Thus uniform, conditional fee exactly the full bit length. -/
lemma fee_uniform (G : Setoid α) (f : α → β)
    (sym : ∀ a b, ∃ e : α ≃ α, ∀ x, p.mass (e x) = p.mass x ∧
      G (e x) x ∧ (f (e x) = b ↔ f x = a)) :
    p.fee G (Setoid.ker f) = Real.log (Fintype.card β) := by
  have : Nonempty β := p.live.map f
  rw [← avg_info, ← p.avg_const (Real.log _)]
  congr 1
  funext x
  have h (b) : p.pr (fun z => G z x ∧ f z = b) = p.pr (fun z => G z x ∧ f z = f x) := by
    obtain ⟨e, he⟩ := sym (f x) b
    symm
    refine Fintype.sum_equiv e _ _ (fun z => ?_)
    have g : G (e z) x ↔ G z x :=
      ⟨G.trans' (G.symm' (he z).2.1), G.trans' (he z).2.1⟩
    simp only [g,(he z).1,(he z).2.2]
    congr
  have t := p.sum_pr_fiber univ f (fun z => G z x)
  simp only [mem_univ, and_true] at t
  rw [sum_congr rfl (fun b _ => h b), sum_const, card_univ, nsmul_eq_mul] at t
  unfold info loss
  have hp := p.pr_pos (P := fun z => G z x ∧ f z = f x) x ⟨G.refl' _,rfl⟩
  have cp : (0:ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  rw [← t, Real.log_mul cp.ne' hp.ne']
  exact neg_sub_neg .. |>.trans (add_sub_cancel_right ..)

lemma fee_proj {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] (P : ∀ i, Dist (X i)) (i : I) (H : Setoid (∀ i, X i)) :
    (pi P).fee H (Setoid.ker fun x => x i) ≤ (P i).cost ⊥ := by
  rw [cost_bot]
  exact (fee_le_avg _ (P i) _ _).trans_eq ((pi P).avg_map (fun x => x i) (P i)
    (fun a => (pr_apply P i (· = a)).trans (pr_single ..)) (fun x => -Real.log ((P i).mass x)))

lemma fee_header (G : Setoid α) (fail : β → Prop) (f : α → β) :
    p.fee G (Setoid.ker fun x => header fail (f x)) ≤
      Real.log 2 + p.pr (fun x => fail (f x)) * Real.log (Fintype.card β) := by
  have : Nonempty β := p.live.map f
  have cp : (0:ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  let q : Dist (Option β) :=
    { mass := fun x => Option.elim x 2⁻¹ (fun _ => (Fintype.card β : ℝ)⁻¹ * 2⁻¹)
      pos := by rintro (_|x) <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
      total := by simp [Fintype.sum_option, cp.ne']; norm_num }
  refine (p.fee_le_avg q _ _).trans_eq ?_
  nth_rw 1 [← p.avg_const (Real.log 2)]
  rw [avg, avg, pr, event, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : fail (f x)
  · simp only [header,h,_root_.ite_true,q,Option.elim_some]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv]
    ring
  · simp [header,h,q,Real.log_inv]

end Dist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
