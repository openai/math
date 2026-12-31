module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Plain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Full
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.Tensor.Law

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

/-- Unscored prices for any algebra represented in the category. -/
def Wing : Prop :=
  ∀ {X : Type} {p : Tensor.Price X ℚ}, p.Law .trivial →
    ∀ {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C] [TensorMeasured C]
      {x y : X} {w : ℝ}, x ≠ y → 0 < w → Peak.Full C p x y w →
      ∀ {A : Type} [Ring A] [Algebra ℚ A] {Z : C}, 0 < len C Z →
        (A →+* Mor Z Z) → Nonempty (Plain x y p A)

open scoped Ac
open Tensor Peak

variable {X I : Type} [Fintype I]

def Cushion (p : Price X ℚ) (x y : X) (F : Format X I) (d : ℝ)
    (C : Ac.{0}) [Abel C] [Measured C] [QLinear C] (w : ℝ) : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] (t : I → ℚ) (r : I × U × V → ℚ) {S Z W T : C}
      (b : U → Mor W T) (a : V → Mor S Z) (g : Mor Z W) (f : Mor S T),
    (wexp (p.eval F t) * (len C).rk f ^ w) ^ d ≤
      (wexp (p.eval (tie x y F) r) * (len C).rk g ^ w) ^ d +
        ∑ i, ((len C).rk (t i • f - ∑ u, ∑ v, r (i,u,v) • (a v ≫ₐ g ≫ₐ b u)) ^ w) ^ d

def Amber : Prop :=
  ∀ {X : Type} {p : Tensor.Price X ℚ}, p.Law .trivial →
    ∀ {x y : X}, x ≠ y →
    ∀ {I : Type} [Fintype I] (F : Tensor.Format X I),
      ∃ d : ℝ, 0 < d ∧
        ∀ {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C] [TensorMeasured C]
          {w : ℝ}, 0 < w → Peak.Full C p x y w → Cushion p x y F d C w

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
