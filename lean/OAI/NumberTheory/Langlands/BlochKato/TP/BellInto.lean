module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.J.Coeff

/-!
# Coefficient reduction is multiplication on phases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {m n : ℕ}

theorem bellPair_pair (d : m ∣ n) (z) :
    bellPair d (J.pair n z) = J.pair m z := by
  ext
  · exact map_intCast (ZMod.castHom d (ZMod m)) z.re
  · exact map_intCast (ZMod.castHom d (ZMod m)) z.im

theorem into_bellPair [NeZero m] [NeZero n] (d : m ∣ n) (x) :
    J.into m (bellPair d x) = (n/m) • J.into n x := by
  obtain ⟨z,rfl⟩ := J.pair_surjective n x
  rw [bellPair_pair, J.into_pair, J.into_pair, ← map_nsmul, nsmul_eq_mul,
    Nat.cast_div d (by exact_mod_cast NeZero.ne m), div_mul_eq_mul_div,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)]

end OAI.NumberTheory.Langlands.BlochKato.TP
