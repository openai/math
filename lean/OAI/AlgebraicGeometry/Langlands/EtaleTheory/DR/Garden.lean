module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Encore
public import OAI.NumberTheory.Langlands.AG.Rose

/-!
# Geometry of smooth centers via explicit Rose presentation

Auxiliary to étale SPBC. Underlying geometry of `Encore`.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space QC HTheory

structure Garden : Prop where
  blooms {K : Type} [Field K] {d : ℕ} {X Y : Over (spec K)}
    (x : SP X) (y : SP Y) {M : QC Y.left} (c : M ⟶ QC.unit Y.left) {i : X ⟶ Y}
    (center : IsCenter d Y (imageIdeal c)) (defines : (imageIdeal c).Defines i.left)
    (inj : ∀ ⦃A⦄ (z : Y.left A), IsChart z → Function.Injective (c.app z)) :
    ∃ (ρ : Resolution d i), Universal ρ ∧ ρ.I = imageIdeal c ∧
    ∃ (t : Rose c ⟶ ρ.B.left), IsIso t ∧ t ≫ ρ.π.left = Rose.π c ∧
      Pic.pull t ρ.s.L.cls = (Rose.stamp c).L.cls
  pull {X Y : Spc} {M : QC X} (c : M ⟶ QC.unit X) (f : Y ⟶ X) :
    let b := (QC.pull f).map c
    ∃ t, IsPullback t (Rose.π b) (Rose.π c) f ∧
      Pic.pull t (Rose.stamp c).L.cls = (Rose.stamp b).L.cls

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
