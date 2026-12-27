module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV

/-!
# Local period and kernel conditions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
open CategoryTheory

variable {L : Type} [Field L]

def IsKernel {X Y Z : GS L} (u : X ⟶ Y) (v : Y ⟶ Z) : Prop :=
  ∀ {T : Type} [CommRing T] (r : L →+* T), Function.Injective (u.app r) ∧
    Function.Exact (u.app r) (v.app r)

universe u

/-- A homology theory with Lie projection on split semiabelian varieties
over a local field; Betti over ℂ and de Rham over a finite p-adic extension. -/
structure Sound (L : Type) [Field L] where
  space (X : GS L) [X.IsSplitSemiAV] : ModuleCat.{u} L
  map {X Y : GS L} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] (f : X ⟶ Y) :
    space X →ₗ[L] space Y
  id (X : GS L) [X.IsSplitSemiAV] (x) : map (𝟙 X) x = x
  comp {X Y Z : GS L} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
    (f : X ⟶ Y) (g : Y ⟶ Z) (x) : map (f ≫ g) x = map g (map f x)
  kernel {X Y Z : GS L} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsKernel f g) :
    Function.Injective (map f) ∧ Function.Exact (map f) (map g)
  period (X : GS L) [X.IsSplitSemiAV] : space X →ₗ[L] X.Lie
  natural {X Y : GS L} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] (f : X ⟶ Y) (x) :
    period Y (map f x) = f.lie (period X x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient
