module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Statement
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Tate

/-!
# Descending geometric divisor classes
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

class Descent : Prop where
  descend {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
      {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
      {Y : SchFT k} {X : SchFT Ω} (c : Geo Y X)
      {ℓ : ℕ} [Fact ℓ.Prime] (h : (ℓ : k) ≠ 0)
      (x : invQ ℓ c Set.univ)
      (hx : x.val ∈ spanQ ((Good.of_field Y.π h).pull c.hom)) :
    ∃ z, cycleQ ℓ c h Set.univ z = x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
