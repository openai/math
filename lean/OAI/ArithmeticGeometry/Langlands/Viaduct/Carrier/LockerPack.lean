module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Spot
import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Discharge

/-!
# Sailing pays the seal prices
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


private lemma margin (v : ℝ) (hv : 0 ≤ v)
    {ι : Type} [Finite ι] (a : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ L > D, ∀ i,
      a i + δ * v * L ≤ ε * L := by
  let δ := ε / 2 / (v+1)
  have h : 0 < δ := by unfold δ; positivity
  have g : δ * v ≤ ε / 2 := by
    have e : δ * (v+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨d, hd⟩ := (Set.finite_range (fun i => a i / (ε/2))).bddAbove
  refine ⟨δ, max d 0, h, le_max_right .., fun L hL i => ?_⟩
  have r := (div_le_iff₀ (half_pos hε)).mp
    ((hd (Set.mem_range_self i)).trans ((le_max_left ..).trans hL.le))
  linarith [mul_le_mul_of_nonneg_right g ((le_max_right ..).trans hL.le)]

variable [R.Coherent] [R.NeutralTensor] [Refund R]
  {P : PrimePlaces R} [Freight P] {tr : Trip} {S : Scalar R}

lemma Sailing.seal (h : Sailing S P tr) (hp : P.Valid) (c : Cargo tr V) :
    Seal S c.c (fun x => tr.spot P (fun _ => x) c.y) where
  bot := tr.spot_bot hp _
  close x y := tr.spot_close hp x y _
  pack {ι} _ x hx ε he := by
    obtain ⟨δ, D, hδ, hD, bd⟩ := margin V.rank (rank_nn _) (fun i => fee (x i)) he
    obtain ⟨v, vl, vf⟩ := h δ hδ D
    have hl := hD.trans_lt vl
    obtain ⟨f, hf⟩ := fleet tr.u v.n
    obtain ⟨z, cz, hz, bz⟩ := Refund.back f.base (c.neutral.tensor v.neutral)
      (v.cheap_berth f c.neutral c.cheap) _ (v.clearance hf c)
      (fun i => crate (x i) v.s) _ (fun i => (hx i).crate v.paid)
      (fun i => v.envelope hp hf c (hx i) (tr.tendsto_read hp ..))
    let a : Locker S c.c := {
      v.toSlot with
      main := c.neutral
      transverse := c.clear
      L := v.span
      Lpos := hl
      roof := fun _ => v.roof hp c.neutral
      box := z
      clear := cz
      space := (sup_comm ..).trans hz
    }
    refine ⟨a, fun i => ?_⟩
    change fee (z ⊓ crate (x i) v.s) ≤ v.span * slack v.s * _
    rw [inf_comm]
    apply (bz i).trans
    have b : fee (x i) + δ * slack (x i) * v.span ≤ ε * v.span := by
      apply le_trans _ (bd _ vl i)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shallow _) hδ.le) hl.le)
    linarith only [(hx i).fee_crate v.paid c.neutral v.neutral,
      mul_le_mul_of_nonneg_right vf (slack_nn (x i)),
      mul_le_mul_of_nonneg_right b v.pos.le]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
