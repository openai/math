module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Facet

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT.Grid
variable {G : Grouping A} {s : Spec ι} {B : Block G}
variable (L : Grid s B)

lemma fuel (a : L.Key) :
    (L.facet a).fuel = L.l * (Nat.card B.J * L.α) := by
  change (∑ _ : Fin L.l, ∑ _ : Fin (Nat.card B.J), L.α) = _
  simp

/-- Density-volume budget per column (all X lanes). -/
def ore (B : Block G) := Nat.card B.J * dens ι B.Rx * ∏ k, B.w k

variable {L} (g : L.Good)
include g

namespace Good

/-- Multiplicity from colors cancels the microscopic volume subdivision,
leaving only trim and rate slack on assigned columns. -/
lemma total :
    (∑ᶠ a, (L.facet a).fuel) =
      ((L.H * (L.V:ℝ))^s.axes.card * L.l) *
        ((1-s.q) * L.r ^ dim ι) * ore B := by
  simp_rw [fuel]
  rw [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  have v : (0:ℝ) < L.U := by cash [g.facts none]
  have vol :
      (L.U : ℝ)^s.axes.card * (∏ k, L.wx k) =
        L.r ^ dim ι * ∏ k, B.w k := by
    have U : (L.U : ℝ)^s.axes.card =
        ∏ k, if k ∈ s.axes then (L.U:ℝ) else 1 := by
      rw [← Finset.prod_filter]; simp
    rw [U,dim,← Finset.card_univ,← Finset.prod_const,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold wx
    split <;> field_simp
  rw [Key,card_square,α,ore]
  push_cast
  linear_combination
    ((L.H : ℝ) * L.V)^s.axes.card * L.l * Nat.card B.J * (1-s.q) * dens ι B.Rx * vol

lemma flood :
    (1 - 10^4*s.q) * B.claim * s.h ≤
      (1 - 1000*s.q) * ∑ᶠ a, (L.facet a).fuel := by
  have he : B.claim * s.h = Nat.card B.I * ore B := by
    rw [Block.claim,ore,Fintype.prod_option,g.block.w_none]
    ring
  rw [g.total,mul_assoc _ B.claim,he,
    ← mul_assoc _ _ (ore B), ← mul_assoc _ _ (ore B)]
  rcases (Nat.card B.J).eq_zero_or_pos with h | h
  · simp [ore,h]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (dens_pos _ g.block.Rx_pos).le)
    (Finset.prod_nonneg fun _ _ => (g.block.w_pos _).le))
  have tiny := g.spec.cashbox
  have scalar :
      1 - 10^4*s.q ≤ (1 - 1000*s.q) * ((1-200*s.q) * ((1-s.q)*(1-s.q))) := by cash
  refine (mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc _ ((1-200*s.q) * _), mul_right_comm (1-200*s.q)]
  have p : 0 ≤ 1 - 1000*s.q := by cash
  have q : 0 ≤ 1 - s.q := by cash
  gcongr _ * (?_ * (_ * ?_))
  · exact g.yield h
  · exact g.trim

end Good
end ACT.Grid
end OAI.NumberTheory.EllipticRank.Apex
