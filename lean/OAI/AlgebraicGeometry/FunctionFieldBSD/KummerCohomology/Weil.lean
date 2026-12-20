module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# Weil results: smooth projective with ordinary rational étale cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


variable {k : Type} [Field k]

/-- Fixed points of f, semilinear for σ. -/
abbrev semiFixed (X : SchFT k) (f : X.X ⟶ X.X) (σ : k →+* k) :=
  {x : Sp k ⟶ X.X // x ≫ X.π = 𝟙 _ ∧ x ≫ f = Sp.map σ ≫ x}

structure ArithResults {Ω : Type} [Field Ω] (X : SchFT k) (d : ℕ)
    (Y : SchFT Ω) (f : Y.X ⟶ Y.X) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  trace : ∑ i ∈ Finset.range (2*d+1),
      (-1)^i * LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ i f) =
    (Nat.card {x : Sp k ⟶ X.X // x ≫ X.π = 𝟙 _} : ℚ_[ℓ]) / (Nat.card k : ℚ_[ℓ])^d
  weight (i : ℤ) [Module.Finite ℚ_[ℓ] (Et.cohomQ Y.X ℓ i)]
      (j : ℚ_[ℓ] →+* ℂ) {x : ℂ}
      (hx : ((Et.pullQ ℓ i f).charpoly.map j).IsRoot x) :
    ‖x‖ ^ 2 = (Nat.card k : ℝ) ^ (-i)


class Weil : Prop where
  high {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) [IsProjective X.π]
      {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) {i : ℤ} (hi : 2*d < i) :
    Subsingleton (Et.cohomQ X.X ℓ i)
  semi {k : Type} [Field k] [IsAlgClosed k] (X : SchFT k) [IsProjective X.π]
      {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n)
      (σ : k →+* k) (hσ : ∀ x, (σ x) ^ (p^n) = x)
      (f : X.X ⟶ X.X) (hf : f ≫ X.π = X.π ≫ Sp.map σ)
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Finite (semiFixed X f σ) ∧
    ∑ i ∈ Finset.range (2*d+1), (-1)^i * LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ i f) =
      (Nat.card (semiFixed X f σ) : ℚ_[ℓ])

  arith {k : Type} [Field k] [Finite k]
      (X : SchFT k) [IsProjective X.π]
      {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
      {Ω : Type} [Field Ω] [IsAlgClosed Ω] {u : k →+* Ω}
      {Y : SchFT Ω} (c : SFT.Cart (Sp.map u) Y X)
      (σ : Ω →+* Ω) (hσ : ∀ x, σ x = x ^ Nat.card k)
      (f : Y.X ⟶ Y.X)
      (h₁ : f ≫ c.hom = c.hom) (h₂ : f ≫ Y.π = Y.π ≫ Sp.map σ)
      {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ArithResults X d Y f ℓ

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
