module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open Abelian CategoryTheory
open scoped TensorProduct Matrix

namespace Machine

variable (X : Machine)

/-- Split exactness in the entire category. -/
def SplitPair {A B C : X.D.Obj} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  f ≫ g = 0 ∧ ∃ (r : B ⟶ A) (s : C ⟶ B),
    f ≫ r = 𝟙 _ ∧ s ≫ g = 𝟙 _ ∧ (r ≫ f) + (g ≫ s) = 𝟙 _

def ExactSequence (S : Finset Nat.Primes) (hs : Guard S) (U V W : X.M.Entries S)
    (f : U.obj.obj ⟶ V.obj.obj) (g : V.obj.obj ⟶ W.obj.obj) : Prop :=
  let R := X.plant S hs
  (∀ a, X.SplitPair ((R.star U V (1 ⊗ₜ f)).app a) ((R.star V W (1 ⊗ₜ g)).app a)) ∧
    (∀ n, X.SplitPair (R.lane U V (1 ⊗ₜ f) n) (R.lane V W (1 ⊗ₜ g) n))

end Machine

namespace Pantry

variable (X : Machine) (P : Pantry X.M)

/-- Betti markings and Bloch choices.

* `send` gives arrows of coefficient objects acting on lattice coordinates
  as on the corresponding paths; functorial.
  `action` is its complex-linear extension on endomorphisms.
* For each abelian variety, supply Bloch inclusion and projection;
  identify `Pantry.lift` as the complex-linear
  extension of lifting endomorphisms.
  `send` on inclusion and projection gives a split exact sequence on each
  star and each ambient lane (splittings need not be natural).
  Applies when these inputs are entries; torus input always is.
-/
structure Moorings where
  betti (Y : Points ℚ) (y : P.valid Y) : Betti (X.M.repr (P.input Y y).obj) X.M.j Y
  send {Y Z : Points ℚ} (y : P.valid Y) (z : P.valid Z) :
    (Y ⟶ Z) →+ ((P.input Y y).obj ⟶ (P.input Z z).obj)
  send_id (Y : Points ℚ) (y) : send y y (𝟙 Y) = 𝟙 _
  send_comp {Y Z W : Points ℚ} (y) (z : P.valid Z) (w) (f : Y ⟶ Z) (g : Z ⟶ W) :
    send y w (f ≫ g) = send y z f ≫ send z w g
  path {Y Z : Points ℚ} (y z) (f : Y ⟶ Z) (v t) :
    (betti Z z).path (X.M.mat _ _ (send y z f) *ᵥ v) t = f.app _ ((betti Y y).path v t)
  action (Y : Points ℚ) (y) (f : End Y) :
    P.action Y y (1 ⊗ₜ f) = 1 ⊗ₜ send y y f
  tor (n) : P.valid (torus ℚ (Fin n))
  tor_ready (S n) : P.ready S _ (tor n)
  incl (A : Points ℚ) (ha : A.IsAV) : torus ℚ (Fin A.rank) ⟶ P.bloch A ha
  proj (A : Points ℚ) (ha : A.IsAV) : P.bloch A ha ⟶ A
  bloch (A : Points ℚ) (ha : A.IsAV) :
    let ι := incl A ha
    let π := proj A ha
    (∀ f : End A,
        ∃ u : End (P.bloch A ha), P.lift A ha (1 ⊗ₜ f) = 1 ⊗ₜ u ∧ u ≫ π = π ≫ f) ∧
      (∀ S hs hg he, X.ExactSequence S hs
        (P.tag S _ (tor A.rank) (tor_ready S _))
        (P.tag S _ (P.bloch_valid A ha) hg)
        (P.tag S A (P.av ha) he)
        (send (tor _) (P.bloch_valid A ha) ι)
        (send (P.bloch_valid A ha) (P.av ha) π))

end Pantry
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
