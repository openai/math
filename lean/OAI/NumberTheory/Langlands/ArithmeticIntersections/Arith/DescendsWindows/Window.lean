module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.TensorPP.Triple

/-! A simultaneous window descent estimate for a neutral spectator.
The factor 2 is enough: see `WireSys.ReplicaDense` for deducing attainment.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

def DescendsWindows (R : Arith) : Prop :=
  ∀ (v : Place R) (a b : ℝ), a < b →
    ∀ X Y : R.B, Bundle.Neutral Y → 0 < R.rank (R.gen Y) →
      ∀ p : (v.redPP a b).pred (X ⊗ₒ Y), ∃ x : (v.redPP a b).pred X, ∀ e : v.Eval,
        (e.redLen a b).dist ((v.redTensor a b).cyl Y x) p * R.rank (R.gen Y)
          ≤ 2 * (e.redLen a b).dist
            ((v.redTensor a b).cyl12 Y p) ((v.redTensor a b).cyl13 Y p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
