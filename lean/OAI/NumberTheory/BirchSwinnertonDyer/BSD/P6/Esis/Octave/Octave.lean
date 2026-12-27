module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Recital
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Droplet

/-!
# Existence of concerts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Common Spray Garden Sing ExtQ Edge Polar
open scoped Common.Analytic TensorProduct Real

namespace Octave

variable {E : EC ℚ} {D t : ℕ} [Tall D]
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem ray {P : Tile D} (hp : P ≠ 0) (t) :
    (family D t).Ray (dot P) (raw t P) := by
  exact (droplet t hp).ray

theorem play (a : SwanD D E) (y : E.cofShape → ℤ)
    {P : ι → Tile D} {Q : Tile D} {Λ : ℂ → ℂ}
    (ht : Tracks (t+1) (fun i ↦ dot (P i)) (fun _ ↦ dot Q) (fun _ _ ↦ 1) (a.K0 y) Λ)
    (hp : ∀ i, Sound t (P i)) (hq : Sound t Q) :
    Nonempty (Concert a.pose t y P Q Λ) := by
  exact recital a y ht hp hq

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
