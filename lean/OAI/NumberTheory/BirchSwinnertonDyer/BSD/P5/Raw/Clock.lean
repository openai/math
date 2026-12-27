module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockHand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Raw.StatementsRaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Value


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
open Common P6.Higher Module Filter TensorProduct
open Weight (Fr)
open scoped _root_.Topology _root_.Matrix

open scoped _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Dyadic

variable (A : AV ℚ) [A.BlochSetup]

private theorem rational_multiple_abs : ∃ q : ℚ, A.B = q * |A.perG.det| := by
  have hd : (((2 : ℝ) * A.blochMult) ^ A.rank) ≠ 0 := by
    have := A.blochMult_pos
    positivity
  have h : A.period * A.regulator =
      (A.realComponents * |A.perG.det|) / (2 * (A.blochMult : ℝ)) ^ A.rank := by
    rw [eq_div_iff hd, A.component_mul_det]
    ring
  refine ⟨((((A.realComponents : ℚ) / (2 * (A.blochMult : ℚ)) ^ A.rank) *
    Nat.card A.Sha) / ((A.torsCount : ℚ) * A.dual.torsCount))
      * ((∏ᶠ v, A.tamagawa v : ℕ) : ℚ), ?_⟩
  rw [AV.B, h]
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_pow, Rat.cast_div]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem rational_multiple : ∃ q : ℚ, A.B = q * A.perG.det := by
  obtain ⟨q, h⟩ := rational_multiple_abs A
  rw [h]
  rcases abs_choice A.perG.det with e | e
  · exact ⟨q, by rw [e]⟩
  · exact ⟨-q, by rw [e, mul_neg, Rat.cast_neg, neg_mul]⟩

theorem see_perG (i j : A.MarkIdx) :
    See (A.perG i j) (fun g => row A i (ρU A g⁻¹ (column A j))) := by
  exact (clock_entries A i j).1

theorem perG_mem (i j : A.MarkIdx) : (A.perG i j : ℂ) ∈ BSDSpec.Raw.low := by
  exact (clock_entries A i j).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw
