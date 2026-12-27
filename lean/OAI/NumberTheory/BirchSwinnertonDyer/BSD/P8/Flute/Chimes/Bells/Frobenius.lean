module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes.Proof

/-!
# Frobenius relation
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes

open Modular.GF Common
open Nat (Primes)

namespace Bells

variable {B : AV ℚ} {N : ℕ} [NeZero N] {x : B.pt (via (F.levelField N))}
  {T D : Primes → B.Hom B}
  [Places ℚ] (w : FPlace ℚ) {ℓ : Primes}

theorem tate (h : Bells B x T D) (hN : ¬ w.p.val ∣ N) (hℓ : ℓ ≠ w.p) :
    w.inertia ≤ (B.dual.ρT ℓ).ker ∧
    let F := B.dual.ρT ℓ w.arithFrob
    (AV.dualHom (T w.p)).onTp ℓ * F =
      F^2 + w.p.val • (AV.dualHom (D w.p)).onTp ℓ := by
  exact tate_impl w h hN hℓ

theorem complex [Algebra ℚ_[ℓ] ℂ] (h : Bells B x T D)
    (hN : ¬ w.p.val ∣ N) (hℓ : ℓ ≠ w.p) :
    w.inertia ≤ (B.dual.ρVC ℓ).ker ∧
    let F := B.dual.ρVC ℓ w.arithFrob
    (AV.dualHom (T w.p)).onVpC ℓ * F =
      F^2 + w.p.val • (AV.dualHom (D w.p)).onVpC ℓ := by
  exact complex_impl w h hN hℓ

end Bells
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Chimes
