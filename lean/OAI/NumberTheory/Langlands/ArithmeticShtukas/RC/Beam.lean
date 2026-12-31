module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.ScannerTilt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ShortfallLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Line

/-! # Positive twist scan -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} [Compatible R]

private theorem beam_limit (L : ℕ → R.Bundle)
    (i : ∀ n, IsoA (R.η (L n).obj) (tUnit R.G))
    (h : ∀ n : ℕ, R.deg (L n).obj = n)
    (X : R.C) :
    Tendsto (fun n => R.call 0 ((L n).obj ⊗ₒ X) - n * R.rk X) atTop (𝓝 (R.deg X)) := by
  have hr (n) : R.rk (L n).obj = 1 := (R.rank_iso (i n)).trans R.rank_unit
  have hs (n : ℕ) : R.shortfall n (L n).obj = 0 := by
    rw [R.shortfall_zero_iff, ← h]
    exact slopeGE_line (i n)
  have hf : Tendsto (fun n => R.shortfall 0 ((L n).obj ⊗ₒ X)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_shortfall X).comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      (fun _ => R.shortfall_nonneg ..) (fun n => ?_)
    rw [R.shortfall_iso _ (tBraid ..)]
    simpa [hr,hs] using R.shortfall_tensor_upper (-(n : ℝ)) n X (L n).obj

  have ht := hf.add_const (R.deg X)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [shortfall, net, R.deg_tensor, h, hr]
  ring

theorem beam_of_place (v : R.Place) : HasBeam R := by
  let L (n : ℕ) := R.unit.twist (v.twist (n / v.weight))
  refine ⟨L, beam_limit L (fun n => (L n).iso) ?_⟩
  intro n
  have hd : R.unit.deg = 0 := R.deg_unit
  have hr : R.unit.rank = 1 := R.rank_unit
  change (R.unit.twist _).deg = _
  rw [Bundle.deg_twist,Place.deg_twist,hd,hr,zero_add,mul_one,
    mul_div_cancel₀ _ v.weight_pos.ne']

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
