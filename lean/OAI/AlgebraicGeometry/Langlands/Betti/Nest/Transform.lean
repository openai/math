module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Sphere.CurrentNe
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.SeedMap.Extend
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Model.Form
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TProducts
public import OAI.AlgebraicGeometry.Langlands.Betti.Bt

/-! # Comparison transformation to forms -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ]
    [Concrete] [LocalAn]
    (h : LocalExact)
    (X Y : Over (spec ℂ))
    [IsScheme X.left] [CompactSpace (An X)] [Nice (An X)]
    [IsScheme Y.left] [CompactSpace (An Y)] [Nice (An Y)]

local notation "H" => RAdic.alg etale ℓ

def seed (h : LocalExact) : SeedMap ℓ X.left (Bt X) where
  run i := (Model.compare h i).toAddMonoidHom.comp (complexCmp ℓ T.products i)
  one a := (congrArg (Model.compare h 0) (complexCmp_one ℓ T.products a)).trans
    (Model.unit_compare h _)
  cup e x y := (congrArg (Model.compare h _) (complexCmp_cup ℓ T.products e x y)).trans
    (Model.product_compare h e _ _)

/-- Multiplicativity and naturality from étale to smooth Betti.
-/
def transform (h : LocalExact) : ((H X.left).baseChange ℂ).Hom (Bt X) :=
  (seed ℓ X h).extend

variable {X Y}

lemma transform_nat (f : Y ⟶ X) (i x) :
    Bt.pull f i (transform ℓ X h i x) =
      transform ℓ Y h i ((RAdic.pull etale ℓ f.left).baseChange ℂ i x) :=
  (seed ℓ X h).natural (seed ℓ Y h) f.left _ (fun y =>
    (Model.pull_compare h (An.holo f) (complexCmp ℓ T.products i y)).trans
      (congrArg (Model.compare h _) (complexCmp_pull ℓ T.products T.products f i y))) x

lemma transform_anti {f} (w : AntiOver Y X f) (i x) :
    Bt.antiPull f w i (transform ℓ X h i x) =
      transform ℓ Y h i ((RAdic.pull etale ℓ f).baseChange ℂ i x) :=
  (seed ℓ X h).natural (seed ℓ Y h) f _ (fun y =>
    (Model.anti_compare h (An.anti f w) (complexCmp ℓ T.products i y)).trans
      (congrArg (Model.compare h _) (complexCmp_anti ℓ T.products T.products w i y))) x

open Sphere

lemma transform_ne [LynFacts] [LynBasis] [IsScheme P.left]
    [CompactSpace (An P)] [Nice (An P)] :
    transform ℓ P h 2 ≠ 0 := by
  intro e
  obtain ⟨x, ne⟩ := complexCmp_ne ℓ (fun _ => T.complex) T.products
  apply ne
  apply (Model.compare h _).injective
  refine ((seed ℓ P h).extend_gen x).symm.trans ?_
  rw [← transform, e, map_zero]
  rfl

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
