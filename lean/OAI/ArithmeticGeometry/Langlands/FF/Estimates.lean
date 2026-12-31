module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic

/-!
# Approximation estimates API
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B

local macro "∀R " p:ident R:ident ", " P:term : term =>
  `(∀ {$p : ℕ} [Fact (Nat.Prime $p)]
    {$R : Type} [NormedCommRing $R] [NormOneClass $R] [NormPowClass $R]
      [IsUltrametricDist $R] [CharP $R $p] [PerfectRing $R $p], $P)

class Estimates [Theory] : Prop where
  gauss_sub_teich_add_le : ∀R p R, ∀ {I : Region} {s : ℝ}, s ∈ I → ∀ x y : R,
    (I.plus → ‖x‖ ≤ 1) → (I.plus → ‖y‖ ≤ 1) →
    gauss s (teich p I (x + y) - (teich p I x + teich p I y)) ≤
      (p : ℝ)⁻¹ * max (‖x‖ ^ s) (‖y‖ ^ s)
  exists_approx_bounded : ∀R p R, ∀ {I : Region} [I.IsBounded] (x : B p R I)
    {ε : ℝ}, 0 < ε →
    ∃ (S : Finset ℤ) (a : ℤ → R),
      (∀ i ∈ S, (I.plus → ‖a i‖ ≤ 1) ∧
        ‖(p : ℚ_[p]) ^ i • teich p I (a i)‖ ≤ ‖x‖) ∧
      ‖x - ∑ i ∈ S, (p : ℚ_[p]) ^ i • teich p I (a i)‖ < ε
  gauss_eq_weight : ∀R p R, ∀ {I : Region} {s : ℝ}, s ∈ I → ∀ x : B p R I,
    ∃ (i : ℤ) (a : R), gauss s x = (p : ℝ) ^ i * ‖a‖ ^ s

export Estimates (gauss_sub_teich_add_le exists_approx_bounded gauss_eq_weight)

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable [Estimates] {I : Region}

lemma norm_sub_teich_add_le [I.IsBounded] (x y : R)
    (hx : I.plus → ‖x‖ ≤ 1) (hy : I.plus → ‖y‖ ≤ 1) :
    ‖teich p I (x + y) - (teich p I x + teich p I y)‖ ≤
      (p : ℝ)⁻¹ * max ‖teich p I x‖ ‖teich p I y‖ := by
  refine (B.norm_le_iff ..).mpr fun s hs => (gauss_sub_teich_add_le hs x y hx hy).trans ?_
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (p_pos p).le)
  apply max_le_max
  · exact (gauss_teich hs x hx).symm.trans_le (gauss_le_norm _ hs)
  · exact (gauss_teich hs y hy).symm.trans_le (gauss_le_norm _ hs)

end OAI.ArithmeticGeometry.Langlands.FF
