module
public import OAI.NumberTheory.BSD.C12.Amp.BLex
public import OAI.NumberTheory.BSD.C12.Amp.ThetaDegree

public section

namespace OAI.NumberTheory.BSD.BLex.Exact

open AG AG.Curve Amp AC
open RankCircuits.EC (Geo)

variable {E : Geo} {S : LexChart} {A : AC} [A.Tensor]
variable {F : BLex S A} {B C : A.Bundle}
  (h : F.Exact) (hX : S.X.HasLines) (h0 : F.base.residual = 0)
include h0

omit h hX in
theorem residual_witness {L : Line S.X} {b : ℝ}
    (e : F.sec L ≅ᵦ B ⊗ᵦ C) (hb : Budget (fun M => (F.sec M).residual) L b) :
    C.rank * B.residual ≤ b := by
  apply (B.rank_mul_residual_le_tens C).trans
  rw [← e.residual_eq]
  have := le_of_abs_le (hb 0)
  change (F.sec (0+L)).residual - F.base.residual ≤ b at this
  rwa [zero_add, h0, sub_zero] at this

include h hX

/-- Scaled witness. B is one factor at kθ(x), C the other
at the witness −km²θ(y). -/
theorem scaled_witness [CubeAPI] (x y : AG.Hom S.X (Curve E))
    {m : ℤ} (hm : 0 < m) (k : ℤ)
    (e : F.sec (k • ((θ E).pull x - m^2 • (θ E).pull y)) ≅ᵦ B ⊗ᵦ C) :
    C.rank * B.residual ≤ |(k : ℝ)| *
      (18 * m * (F.delta ((θ E).pull (x - m • y)) + F.delta ((θ E).pull y))) :=
  residual_witness h0 e
    (((h.isDegree hX).secant_budget (h.residual_budget hX) x y hm).zsmul k)

end OAI.NumberTheory.BSD.BLex.Exact
