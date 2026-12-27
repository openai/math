module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Gain

/-!
# Root reduction

Potent affine examples and toric examples for Period Orbit.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate

theorem piece_potent {V : Type} [AddCommGroup V] [Module ℚ V]
    (X : Rzn V) (_h : X.Eligible) :
    ∃ (n : ℕ) (b : BaseLeaf (2*n) Qbar) (t : ℤ),
      0 < n ∧ b.Potent ∧ (X.twist t).Piece (U.center b.g) := by
  exact Root.gain.potent X _h

theorem exists_toric (n : ℕ) (_hn : 0 < n) :
    ∃ b : BaseLeaf (2*n) Qbar, U.top b.g (U.inv b.g) ≠ 0 ∧
      ∃ e : U.B b.g ≃ₗ[ℚ] ℚ, (U.center b.g).Hom (Rzn.tate (-(n : ℤ))) e := by
  exact Root.gain.toric n _hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
