module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.Estimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.OwesBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj.NeutralLattice
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Cost formula at a full observation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter TimeGroup
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} [R.Ambient]
  {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ} {z : TimeGroup G}
  {X : R.C} {S : Sb X} {U K : Sb ((k.T w).obj ⊗ₒ X)}

theorem Obs.tendsto (h : k.Obs F w S K) (hF : F ≤ k.focusing w z) :
    Tendsto (fun f => R.debt f.moment K (k.cage w f S) / f.mass) F (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact (aims_of_le hF).mass_pos.mono fun _ hp =>
      hb.trans_le (div_nonneg (debt_nonneg (Profile.moment_nonneg _) h.neutral) hp.le)
  · obtain ⟨c,hc,hcb⟩ := exists_between hb
    filter_upwards [h.owes c hc, (aims_of_le hF).mass_pos] with f d hp
    exact lt_of_le_of_lt ((div_le_iff₀' hp).mpr d.bounds_debt) hcb


omit [R.Ambient] in
private theorem chi_limit (hF : F ≤ k.focusing w z) (n : NeutralObj U.obj) :
    Tendsto (fun f => R.chi f.moment U.obj / f.mass) F (𝓝 (scale z * R.rk U.obj)) := by
  simp_rw [n.chi, ← div_mul_eq_mul_div]
  exact (aims_of_le hF).moment_div_mass.mul_const _

variable [T2Space G] [SecondCountableTopology G] [FocusSlopeAPI] [DeviationAPI]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}

theorem Good.tendsto_debt (hk : k.Good s m) (hw : 0 < w) (hF : F ≤ k.focusing w z)
    (h : k.Obs F w S K)
    (full : scale z * R.rk K.obj = k.mult * R.capacity (w * scale z) S.obj)
    (n : NeutralObj U.obj) :
    Tendsto (fun f => R.debt f.moment U (k.cage w f S) / f.mass) F
      (𝓝 (scale z * (R.rk (U ⊔ K).obj - R.rk K.obj))) := by
  have na := h.tape.obj.tensor h.ambient
  have ns := n.sup h.neutral na
  have cb := chi_limit hF ns
  have cost := h.tendsto hF
  have high := (cb.sub (chi_limit hF h.neutral)).add cost
  rw [add_zero] at high
  have low := (cb.sub (hk.tendsto_capacity_moment_slot hw hF S.obj)).sub cost
  rw [sub_zero, ← full] at low
  rw [mul_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [hk.eventually_ker_eval hw hF h.ambient, (aims_of_le hF).mass_pos]
      with f hk hp
    rw [← sub_div, ← sub_div]
    refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      (le_trans ?_ (debt_sup (Profile.moment_nonneg _) (n.inf h.neutral na)))) hp.le
    apply le_debt
    intro c g
    rw [k.cage_slotProj] at g
    have hb := g.bound hk
    rw [R.capacity_tLeft] at hb
    exact sub_le_iff_le_add'.mpr hb
  · filter_upwards [(aims_of_le hF).mass_pos] with f hp
    rw [← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (debt_le (Profile.moment_nonneg _) ns) hp.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
