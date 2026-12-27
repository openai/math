module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Bundle


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol

open Classical Finset

variable {α : Type}

def many (n : ℕ) (H : Setoid α) : Setoid (Fin n → α) where
  r x z := ∀ i, H (x i) (z i)
  iseqv :=
    ⟨fun _ _ => H.refl' _, fun h i => H.symm' (h i), fun h k i => H.trans' (h i) (k i)⟩

lemma many_inf (n : ℕ) (H Y : Setoid α) : many n (H ⊓ Y) = many n H ⊓ many n Y := by
  ext x z
  exact forall_and

namespace Dist

variable [Fintype α] (p : Dist α) (H Y : Setoid α)

def loss (x : α) := -Real.log (p.pr fun z => H z x)
def info (x : α) := p.loss (H ⊓ Y) x - p.loss H x

lemma avg_info : p.avg (p.info H Y) = p.fee H Y := p.avg_sub _ _

lemma loss_block (n : ℕ) (x : Fin n → α) :
    (p.block n).loss (many n H) x = ∑ i, p.loss H (x i) := by
  unfold loss
  change -Real.log ((pi _).pr fun z => ∀ i, H (z i) (x i)) = _
  rw [pr_pi _ (fun i w => H w (x i)), Real.log_prod, ← sum_neg_distrib]
  exact fun _ _ => (p.pr_class_pos ..).ne'

lemma info_block (n : ℕ) (x : Fin n → α) :
    (p.block n).info (many n H) (many n Y) x = ∑ i, p.info H Y (x i) := by
  unfold info
  rw [← many_inf, loss_block, loss_block, ← sum_sub_distrib]

lemma bucket (n : ℕ) : ∃ enc : α → Bits n, ∀ x z,
    p.info H Y x ≤ n * Real.log 2 → p.info H Y z ≤ n * Real.log 2 →
    H x z → (enc x = enc z ↔ Y x z) := by
  let h := Quotient.mk H
  let y := Quotient.mk Y
  let mass (a : Quotient H) := p.pr fun x => h x = a
  let joint (a : Quotient H) (b : Quotient Y) := p.pr fun x => h x = a ∧ y x = b
  let heavy (a : Quotient H) := univ.filter fun b => mass a ≤ 2^n * joint a b
  have mem (x : α) (hx : p.info H Y x ≤ n * Real.log 2) : y x ∈ heavy (h x) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have mh : mass (h x) = p.pr fun z => H z x := p.pr_congr fun _ => Quotient.eq
    have jh : joint (h x) (y x) = p.pr fun z => (H ⊓ Y) z x :=
      p.pr_congr fun _ => and_congr Quotient.eq Quotient.eq
    rw [mh, jh]
    rw [← Real.log_le_log_iff (p.pr_class_pos ..)
      (mul_pos (by positivity) (p.pr_class_pos ..)), Real.log_mul (by positivity)
      (p.pr_class_pos ..).ne', Real.log_pow]
    rwa [← sub_le_iff_le_add, ← neg_sub_neg]
  have size (a : Quotient H) : (heavy a).card ≤ 2^n := by
    have mp : 0 < mass a := p.pr_pos a.out a.out_eq
    have calc' : ((heavy a).card : ℝ) * mass a ≤ 2^n * mass a := calc
      _ = ∑ _b ∈ heavy a, mass a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ heavy a, 2^n * joint a b := sum_le_sum fun _ hb => (mem_filter.mp hb).2
      _ ≤ _ := by
        unfold joint
        rw [← mul_sum, sum_pr_fiber]
        exact mul_le_mul_of_nonneg_left (p.pr_mono fun _ => And.left) (by positivity)
    exact_mod_cast le_of_mul_le_mul_right calc' mp
  obtain ⟨enc, he⟩ := encodeBits (Quotient Y) n
  refine ⟨fun x => enc (heavy (h x)) (y x), ?_⟩
  intro x z hx hz hxz
  have hh : h x = h z := Quotient.sound hxz
  have mx := mem x hx
  dsimp only
  rw [hh] at mx ⊢
  exact (Iff.intro (he _ (size _) _ mx _ (mem z hz)) (congrArg _)).trans Quotient.eq

end Dist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
