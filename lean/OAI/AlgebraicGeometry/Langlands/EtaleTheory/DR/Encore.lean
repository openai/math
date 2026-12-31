module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.IsCenter.Center
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Regular

/-!
# De Rham for Betti

Additional features used for the Betti comparison. We can select a first
Chern class giving the same API as `DR.API.laws`, natural on schemes,
and common diagonal excision on a resolution with the universal property.
We can also resolve other centers, e.g. points.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space HTheory QIdeal

variable {K : Type} [Field K]

structure Universal {d : ℕ} {X Y : Over (spec K)} {i : X ⟶ Y}
    (ρ : Resolution d i) : Prop where
  regular : ρ.s.Regular
  dense : Dense ρ.s.ideal.good
  lift {W : Spc} (f : W ⟶ Y.left) (t : Stamp W) :
    t.Regular → ρ.I.pull f = t.ideal → ∃! b, b ≫ ρ.π.left = f

structure Encore (c : Chern K) : Prop where
  laws : (theory c).DRLaws Fil
  line : Function.Bijective (fun a : K => a • c (proj K 2) (projO K 2))
  pull_c {X Y : Over (spec K)} [IsScheme X.left] [IsScheme Y.left]
    (f : Y ⟶ X) (L) :
    pull full f 2 (c X L) = c Y (Pic.pull f.left L)
  excision {d : ℕ} {X Y : Over (spec K)} {l r : Y ⟶ X} {i : X ⟶ Y} :
    Diagonal d l r i →
      ∃ ρ : Resolution d i, Universal ρ ∧
        (theory c).Excises ρ ∧ (theory c).Reflects Fil ρ.π
  geometry {d : ℕ} {X Y : Over (spec K)} {I} {i : X ⟶ Y} :
    SP X → SP Y → IsCenter d Y I → I.Defines i.left →
      ∃ ρ : Resolution d i, Universal ρ ∧ ρ.I = I

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
