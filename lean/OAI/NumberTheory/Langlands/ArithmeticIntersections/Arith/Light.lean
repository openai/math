module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.WireSys.ULFee
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Fee-zero in a wire UL is the same as representability with degree loss tending to zero. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open WireSys Filter
open scoped Topology

variable {R : Arith} [R.Coherent] [R.NeutralTensor] {X : R.N}

private theorem brighten (x : R.wires.pred X) :
    ∃ y, dist x y ≤ 2 * R.levy 0 x ∧ ↑(-(2 * R.levy 0 x)) ≤ R.wireDeg y := by
  let D := (R.ofN X).degree
  have hx : 0 ≤ R.levy 0 x := D.levy_nonneg (R.wireDeg_nonpos' X) 0 x
  rcases hx.eq_or_lt with h|h
  · exact ⟨x, by simp [← h], by simp [(R.levy_zero_iff 0 x).mp h.symm, ← h]⟩
  · have hh : R.levy 0 x < 2 * R.levy 0 x := by linarith
    obtain ⟨y,h₁,h₂⟩ := D.witness_of_levy_lt (R.wireDeg_nonpos' X) hh
    rw [Real.exp_zero, one_mul] at h₂
    exact ⟨y,h₁.le,h₂.le⟩

variable {I : Type} {U : UFrame I} {S : WireSys R.N}

theorem Pricing.light (pr : R.Pricing) (Q : UL U (fun _ => R.wires) S) :
    ∃ net : S.Sub, net.AttainClosed ∧
      ∀ {X} (x : S.pred X), net.mem x ↔
        ∃ y, Q.cls y = x ∧ Tendsto (fun i => R.wireDeg (y i)) U.f (𝓝 0) := by
  obtain ⟨f,hf⟩ := Q.exists_fees (fun _ => pr.fees 0)
  change ∀ {X} (y : I → R.wires.pred X), Tendsto (fun i => R.levy 0 (y i)) U.f
    (𝓝 (f.fee (Q.cls y))) at hf
  refine ⟨f.clear,f.attainClosed_clear, ?_⟩
  intro X x
  rw [f.mem_clear]
  constructor
  · obtain ⟨u,rfl⟩ := Q.surj x
    intro h
    have ht := (hf u).const_mul 2
    rw [h, mul_zero] at ht
    choose y hy hd using fun i => brighten (u i)
    refine ⟨y, (Q.eq_iff.mpr (squeeze_zero (fun _ => dist_nonneg) hy ht)).symm, ?_⟩
    have tl := EReal.tendsto_coe.mpr ht.neg
    rw [neg_zero, EReal.coe_zero] at tl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tl tendsto_const_nhds hd
      (fun _ => R.wireDeg_nonpos' _ _)
  · rintro ⟨y,rfl,h⟩
    have tl := EReal.tendsto_coe.mpr (hf y).neg
    have bound := le_of_tendsto_of_tendsto' h tl (fun i => by
      have t := (R.ofN X).degree.le_neg_levy 0 (y i)
      rw [Real.exp_zero, one_mul] at t
      exact t)
    rw [EReal.coe_nonneg, neg_nonneg] at bound
    exact bound.antisymm (f.fee.nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
