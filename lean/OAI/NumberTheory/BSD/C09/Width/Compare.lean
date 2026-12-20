module

public import OAI.NumberTheory.BSD.C09.Vol.Numerics

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C09.Numerics

/-- The available upper bound for the energy, uniform in positive width. -/
def E (N : Numerics) (P : WaveSum) : ℝ :=
  N.a * ‖P.q‖ ^ 2 + N.C * P.err ^ 2

theorem E_nonneg (N : Numerics) (P : WaveSum) : 0 ≤ N.E P :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (mul_nonneg N.C_nonneg (sq_nonneg _))

class Compare (N : Numerics) : Prop where
  compare (N) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : WGraph ι) (P : WaveSum) {k : ι → ℝ} {x y : ι}
    (hne : x ≠ y) (hk : 0 < k y) {t : ℝ} (ht : 0 < t) :
    N.vol B (k - Pi.single x (N.E P / t)) / k y ≤
      N.vol (B + Edges.single x y P) (k + Pi.single y t) / (k y + t)

export Compare (compare)

end OAI.NumberTheory.BSD.C09.Numerics
