module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Core

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Reel


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

namespace Octave

open CategoryTheory Plate Common Garden Spray Polar Lever _root_.Matrix Matrix
open scoped Common.Analytic

variable {D L ℓ t : ℕ} [Tall D] [Tall L]
  {E : EC ℚ} {φ : PoseD D E} {ψ : PoseD L E}
  {ι : Type} [Fintype ι]

theorem carry (h : L = D*ℓ) (pr : ℓ.Prime) (d : D ∣ L) (e : ℓ ∣ L)
    (hψ : down d 0 ≫ φ.f = ψ.f)
    (a : ℤ) (ha : ¬ ℓ ∣ D → Eigen φ ℓ a)
    (ht : 0 < t)
    (P : ι → Tile L) (Q : Tile L)
    (hp : ∀ i, redTile e (P i) = ![1,0]) (hq : redTile e Q = ![0,1])
    (hP : ∀ i, redTile d (P i) ≠ 0) (hQ : redTile d Q ≠ 0) :
    proffer ψ t P Q =
      Lever.factor ℓ D a ((ℓ:ℚ)^t) • proffer φ t (redTile d ∘ P) (redTile d Q) := by
  exact carryProof h pr d e hψ a ha ht P Q hp hq hP hQ

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
