module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Box

/-!
# Costs in the separated region

Generic pole fee and event distance fee. For the latter, after
braiding, specialization of a branch box is the box with (specialized)
event cell flag on the left and dawn flag on the right. Thus its
distance estimate has a dawn-size term plus the cell error times
branch mass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits
open P2 P2.H SharedCat P2.SimpleScore
open Classical

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable {K₀ K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'} {p : Nat.Primes}
variable {V M : A.C} [Neutral V] [Neutral M]
variable {Q : Pins K p → SimpleScore (Cut V)} {d : Drum s p K'}
variable {U : d.Point → Gate V M} {Y : SimpleScore (Cut M)}
variable (L : Loaded s Q h h' d U Y)
variable (c : Cubby s h) (T : Tape A) [T.Base] (i : d.Point) (σ : Branch h)

lemma Cubby.sum_m_mul (x : ℝ) : (∑ _ : Branch h, c.m * x) = c.μ * x := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_assoc, mul_comm _ c.m, c.m_mul_card]

namespace Loaded

lemma cost_diff :
    (L.F c T σ).cost - (L.G c T σ).cost ≤ c.m * (3*s.L * s.P^(0.6-10*k.a)) := by
  rw [F, G, cost_tensor (c.rational_dawnB T σ) (L.rational_cellMove σ),
    cost_tensor (c.rational_dawnB T σ) (L.rational_cellBase σ),
    add_sub_add_left_eq_sub, ← mul_sub, c.mass_branch]
  apply mul_le_mul_of_nonneg_left _ c.m_pos.le
  have hh := (s.cellTrans Q σ (L.move σ)).cost_act_self (L.rational_cellBase σ)
    (show 0 ≤ 3*s.L by positivity) (L.cellBase_bounds σ).1 (L.cellBase_bounds σ).2
  rw [sub_zero, ← cellMove] at hh
  exact (sub_le_iff_le_add'.mpr hh).trans (mul_le_mul_of_nonneg_left (L.pole σ) (by positivity))

include L in
lemma mass_cell_tensor :
    mass ((s.cell Q σ : A.C) ⊗ M) = 1 := by
  rw [mass_tensor, L.massM, mul_one, ← size_liftCut, s.liftCut_cell, size_top]
  exact L.massV

def miss := L.ink.miss σ (L.move σ) (U i) Y (L.fixes i) L.rational (d.depth A i)

lemma miss_bound : L.miss i σ ≤ (d.depth A i).cost * (3*s.L) := by
  apply (d₁_spec_le _ (L.rational_cellMove σ) (L.rational_cellTarget i σ)).trans
  apply mul_le_mul_of_nonneg_left _ (d.cost_pos A i).le
  refine (d₁_le (a := 0) (L.cellMove_bounds σ).1 (L.cellTarget_bounds i σ).1
    (L.cellMove_bounds σ).2 (L.cellTarget_bounds i σ).2).trans_eq ?_
  rw [sub_zero, size_top, ← mass, L.mass_cell_tensor, mul_one]

omit [Shifts A] in
private lemma cross (e : Depth A) {X Z : A.C} [Bundle X] [Bundle Z]
    {f f' : SimpleScore (Cut X)} {g g' : SimpleScore (Cut Z)}
    (hf : f.Rational) (hf' : f'.Rational) (hg : g.Rational) (hg' : g'.Rational) :
    ((f ⊠ₐ g).spec e (hf.tensor hg)).d₁ ((f' ⊠ₐ g').spec e (hf'.tensor hg')) ≤
      mass X * (g.spec e hg).d₁ (g'.spec e hg') + (mass Z * e.cost) * f.d₁ f' := by
  rw [← d₁_move_torsion _ _ (e.redRight X Z),
    spec_tensor_right e hf hg, spec_tensor_right e hf' hg',
    ← d₁_move_torsion _ _ (β_ X (e.red Z)), boxInt_comm, boxInt_comm,
    ← e.deg_red]
  exact d₁_box_le _ _ hf hf'

lemma discrepancy_le :
    L.discrepancy c T i σ ≤ c.m * (L.miss i σ + (d.depth A i).cost * (1/s.P)) := by
  refine (cross (d.depth A i) (c.rational_dawnB T σ) rational_zero
    (L.rational_cellMove σ) (L.rational_cellTarget i σ)).trans ?_
  rw [c.mass_branch, L.mass_cell_tensor, one_mul, mul_add]
  apply add_le_add le_rfl
  rw [mul_comm c.m, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (d.cost_pos A i).le
  refine (d₁_le (a := 0) (c.dawnB_nonneg T σ) le_rfl (c.dawnB_le T σ)
    (const_mono (by positivity))).trans_eq ?_
  rw [sub_zero, size_top, ← mass, c.mass_branch]

lemma sum_miss_le : (∑ σ, c.m * L.miss i σ) ≤
    c.μ * ((d.depth A i).cost * (s.L^(-20:ℝ) + s.P^(-300:ℝ)*(3*s.L))) := by
  obtain ⟨B, hB, hgood⟩ := L.accurate i
  let x := (d.depth A i).cost * s.L^(-20:ℝ)
  let y := (d.depth A i).cost * (3*s.L)
  have := d.cost_pos A i
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  calc
    _ ≤ ∑ σ : Branch h, (c.m*x + (if σ ∈ B then c.m*y else 0)) := by
      apply Finset.sum_le_sum
      intro σ _
      split
      · exact (mul_le_mul_of_nonneg_left (L.miss_bound i σ) c.m_pos.le).trans
          (le_add_of_nonneg_left (mul_nonneg c.m_pos.le hx))
      · next hn =>
          rw [add_zero]
          exact mul_le_mul_of_nonneg_left (hgood σ hn) c.m_pos.le
    _ = c.μ*x + B.card * (c.m*y) := by
      rw [Finset.sum_add_distrib, c.sum_m_mul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ c.μ*x + (Nat.card (Branch h) * s.P^(-300:ℝ)) * (c.m*y) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (mul_nonneg c.m_pos.le hy))
    _ = _ := by
      rw [← c.m_mul_card]
      unfold x y
      ring

lemma sum_discrepancy_le :
    (∑ σ, L.discrepancy c T i σ) ≤
    c.μ * ((d.depth A i).cost * (s.L^(-20:ℝ) + s.P^(-300:ℝ)*(3*s.L) + 1/s.P)) := by
  refine (Finset.sum_le_sum (fun σ _ => L.discrepancy_le c T i σ)).trans ?_
  simp_rw [mul_add c.m, Finset.sum_add_distrib, c.sum_m_mul]
  exact (add_le_add (L.sum_miss_le c i) le_rfl).trans_eq (by ring)

lemma costs_le :
    (∑ σ, ((L.F c T σ).cost - (L.G c T σ).cost + (∑ i, L.discrepancy c T i σ)/2)) ≤
    c.μ * (3*s.L * s.P^(0.6-10*k.a) +
      s.θ * (s.L^(-20:ℝ) + s.P^(-300:ℝ)*(3*s.L) + 1/s.P)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm (f :=
    fun σ i => L.discrepancy c T i σ)]
  refine (add_le_add (Finset.sum_le_sum (fun σ _ => L.cost_diff c T σ))
    (div_le_div_of_nonneg_right (Finset.sum_le_sum
      (fun i _ => L.sum_discrepancy_le c T i)) (by norm_num))).trans_eq ?_
  rw [c.sum_m_mul, ← Finset.mul_sum, ← Finset.sum_mul, d.sum_cost]
  ring

end Loaded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
