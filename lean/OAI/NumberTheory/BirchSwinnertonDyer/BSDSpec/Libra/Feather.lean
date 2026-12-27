module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration

/-!
# Finite matching condition

A row in each reduction on the arch Laurent stream via calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSDSpec.Libra

open Laurent Ports Ports.Thermo
open scoped Matrix

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
  {M : Menu} {S : Finset Nat.Primes} {N : Lookout L} {s : Scene M S}
  {A : Chronicle N.rig s.W} {I : Inventory M S C D s.W.V}

/-- A map of finite towers expands as the given row on coefficients.
`src` and `tgt` are the arch expansions in each reduction.
Work there via the calibration `enter` (we ask for the lift `z`
to write “inverse of enter ∘ src”).
No Galois-equivariance of the row is assumed. -/
def Tinted (f : Thermo.Entry N s A I)
    (Y X : M.Entries S) (a : Test) (ha : N.fits a) (r : ℝ)
    {E F : Grain C.R} (p : Nat.Primes)
    (src : ∀ n, E.red p n ⟶ (I.L Y a r s.arch).tape p n)
    (tgt : ∀ n, F.red p n ⟶ (I.L X a r s.arch).tape p n)
    (v : Matrix (M.systemOf X).ι (M.systemOf Y).ι ℤ) (β : Tower p E F) : Prop :=
  ∀ n, ∃ u : (snow Y p n).obj ⟶ (snow X p n).obj,
    (∀ x, u ((M.systemOf Y).vector p n x) =
      (M.systemOf X).vector p n (atPrime p v *ᵥ x)) ∧
    ∃ z : E.red p n ⟶ A.L s.arch N.base (N.shape a ha) (snow Y p n),
      z ≫ f.enter Y a ha r s.arch p n = src n ∧
      z ≫ A.map (.laur s.arch) N.base (N.shape a ha) (snow Y p n) (snow X p n) u ≫
          f.enter X a ha r s.arch p n =
        β.val n ≫ tgt n

end BSDSpec.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
