module

public import OAI.NumberTheory.BSD.C07.Separator.Invoice
public import OAI.NumberTheory.BSD.C14.Dual.BundleTensor
import OAI.NumberTheory.BSD.C14.Dual.Strict

/-!
# Tensor transfer of billing

Scale by rank, including zero.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.Billed
open ShaFiniteness Stage

variable {A : AC} {B : Box} {K : ℝ} {S T : A.Bundle} {d : Dial}
variable {hit : ℝ → Sig → S.DCut}

public theorem dmap (h : Billed K B S d hit) (i : T ≅ᵦ S) :
    Billed K B T d (fun e k => i.fiber.hom.dmap (hit e k)) :=
  h.transfer zero_le_one (by simpa using i.rank_eq) (by simp)

public theorem dcomap (h : Billed K B S d hit) (i : S ≅ᵦ T) :
    Billed K B T d (fun e k => i.fiber.hom.dcomap (hit e k)) :=
  h.transfer zero_le_one (by simpa using i.rank_eq.symm) (by simp)

/-- Checking scaled costs on hits of finite fee suffices. -/
public theorem transfer_good (h : Billed K B S d hit)
    {hit' : ℝ → Sig → T.DCut} {r : ℝ} (hr : 0 ≤ r) (he : T.rank = r * S.rank)
    (hl : ∀ e k, S.DGood (hit e k) → T.cost (hit' e k) ≤ (r : WithTop ℝ) * S.cost (hit e k)) :
    Billed K B T d hit' := by
  refine h.transfer hr he fun e k => ?_
  rcases hr.eq_or_lt with heq|hpos
  · subst r
    rw [zero_mul] at he
    have ht : (⊤ : T.Cut) = ⊥ := HeckeWeil.AR.len_eq_zero.mp he
    have hb : hit' e k = ⊥ := bot_unique <| le_top.trans (show (⊤ : T.DCut) = ⊥ from ht.symm).le
    rw [hb, T.cost_bot, WithTop.coe_zero, zero_mul]
  by_cases hg : S.DGood (hit e k)
  · exact hl e k hg
  · rw [(S.cost_eq_top _).mpr hg, WithTop.mul_top (WithTop.coe_pos.mpr hpos).ne']
    exact le_top

variable [A.Tensor]

public theorem tens_top (h : Billed K B S d hit) (N : A.Bundle) (hn : N.Neutral) :
    Billed K B (S ⊗ᵦ N) d (fun e k => hit e k ⊗ᵈ ⊤) := by
  refine h.transfer_good N.rank_nonneg (by rw [S.rank_tens, mul_comm]) fun e k hg => ?_
  rw [hg.cost_eq, (hg.tens N.dgood_top).cost_eq, S.fee_tens_top N hg, hn.1, zero_mul,
    mul_zero, add_zero, mul_comm, WithTop.coe_mul]

public theorem top_tens (h : Billed K B S d hit) (N : A.Bundle) (hn : N.Neutral) :
    Billed K B (N ⊗ᵦ S) d (fun e k => ⊤ ⊗ᵈ hit e k) := by
  refine h.transfer_good N.rank_nonneg (N.rank_tens _) fun e k hg => ?_
  rw [hg.cost_eq, (N.dgood_top.tens hg).cost_eq, N.fee_top_tens S hg, hn.1, zero_mul,
    zero_mul, zero_add, WithTop.coe_mul]

end OAI.NumberTheory.BSD.C07.Trial.Billed
