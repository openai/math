module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift.ExtractImpl

/-!
# Scalar extraction

Test one integral endomorphism against all integer scalars on sensors.
There exists a **single integer** satisfying every resulting congruence.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
open P2 Log _root_.CategoryTheory CategoryTheory

theorem extract {α I : Type}
    {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I} {i : α}
    {X : Obj (House R b B)} {v : Raw R.A}
    (r : RepBy ((Obj.change (VP.eval i)).obj X) v)
    (hpos : 0 < R.rankA.raw (𝟙 v)) (f : X ⟶ X) :
    ∃ z : ℤ, ∀ (p : Nat.Primes) (n : ℕ) (k : ℤ),
      (Obj.change (mk i p n : Sonde R b B).change).map f = k • 𝟙 _ →
        Int.ModEq ((p.val ^ n : ℕ) : ℤ) z k := by
  exact TLift.extract r hpos f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
