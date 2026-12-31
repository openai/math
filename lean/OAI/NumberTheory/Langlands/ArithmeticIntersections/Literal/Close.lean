module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Approx

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Central

/-!
# Closures for sheet API
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

public instance sheetTheory : SheetTheory where
  exists_sheet := sheet_existence
  approx := sheet_approx

namespace Projection

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)

lemma repair (H : ℝ) : Nonempty (Sheet.Repair π.core H) := by
  obtain ⟨B,hB,w⟩ := π.cloud zero_lt_one
  have b := zero_le_one.trans hB
  have c := zero_le_one.trans π.one_le_cost
  let D := B * π.cost * π.cost * Real.exp H
  have ht : Tendsto (fun m : ℕ => D * π.s ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one π.s_pos.le π.s_lt).const_mul D
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (Real.exp_pos (-H))))).exists
  obtain ⟨W⟩ := w m
  refine ⟨{
    d := π.overhead + m
    op := fun k => (W.grid k).op
    mem := ?_
    bound := ?_
    over := ?_
  }⟩
  · intro k f
    rcases k.eq_zero_or_pos with hk|hk
    · rw [(W.grid k).op_zero (by simp [hk])]
      exact zero_mem _
    refine π.core.mono ?_ ((W.grid k).op_mem f)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _
  · intro k hk f hf hb y hy
    have hn : 0 < Fintype.card (Fin m × Fin k) := by
      simpa using Nat.mul_pos hm hk
    refine ((W.bound k).error hn hf (Real.exp_pos _) hb hy).trans ?_
    have ck := le_self_pow₀ π.one_le_cost hk.ne'
    have s := π.s_pos
    rw [mul_comm (-H), Real.exp_nat_mul, mul_comm H, Real.exp_nat_mul,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_mul]
    calc
      _ ≤ B^k * π.cost^k * (π.cost^k * Real.exp H ^ k * (π.s ^ m)^k) := by gcongr
      _ = (D * π.s ^ m)^k := by unfold D; simp only [mul_pow]; ring
      _ ≤ _ := pow_le_pow_left₀ (by unfold D; positivity) h.le _
  · filter_upwards [W.over] with E hE k f hf
    exact (hE.2 k).op hf

lemma conclusion : π.core.Good π.center π.collar := by
  refine ⟨π.inner,π.repair,?_⟩
  intro ρ hρ
  obtain ⟨B,hB,⟨Z⟩⟩ := π.central hρ
  obtain ⟨C,hC,w⟩ := π.cloud hρ
  let H := max B (C*π.cost)
  have h : H ≤ Real.exp H :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine ⟨H,(π.speed+1)*Fintype.card π.Index,
    lt_of_lt_of_le (zero_lt_one.trans_le hB) (le_max_left ..), fun n hn => ?_⟩
  let m := n * (π.speed+1)
  have hm : n * π.speed < m :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hn
  obtain ⟨W⟩ := w m
  refine ⟨_,?_,?_,π.packet_fixed hm (Fintype.equivFin _).symm hB hC
    ((le_max_left ..).trans h) ((le_max_right ..).trans h) Z W⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by unfold m; ring)
  · simp only [Index,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos ((Nat.zero_le _).trans_lt hm) (Nat.mul_pos π.degree_pos L.degree_pos)

end Projection

public instance packetTheory : PacketTheory where
  exists_core L x V hV hb := by
    obtain ⟨π,rfl,h⟩ := projection L x V hV hb
    exact ⟨_,h ▸ π.conclusion⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
