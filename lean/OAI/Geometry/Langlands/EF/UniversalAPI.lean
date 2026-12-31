module

public import OAI.Geometry.Langlands.EF.XorCore
public import Mathlib.Data.Nat.Log

/-!
# Universal XOR tensor

Contraction with control pins realizes arbitrary trivalent tensors, with
logarithmic volume overhead.
-/

@[expose] public section

namespace OAI.Geometry.Langlands.EF

def universalVolume (m n : ℕ) : ℕ := 1000000 * n * (m + Nat.clog 2 n + 1)

def UniversalTheorem : Prop :=
  ∀ (L : Type) [Finite L] [AddCommGroup L] (α D : Type) [Bits α] [Bits D]
    (m n : ℕ), (∀ x : L, x+x=0) → Nat.card L = 2^m → 0 < n → width α ≤ n →
    universalVolume m n ≤ width D →
    ∃ U : (L → α × D) → ℤ, XV (universalVolume m n) U ∧
      ∀ T : (L → α) → ℤ, TV (n * 2^m) T →
        ∃ d : L → D, ∀ x : L → α, U (fun l => (x l, d l)) = T x

end OAI.Geometry.Langlands.EF
