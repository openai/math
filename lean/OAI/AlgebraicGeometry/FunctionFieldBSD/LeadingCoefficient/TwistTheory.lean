module
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LeadingCoefficient.Tests
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Selmer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L


@[expose] public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Filter _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Sel Index

class TwistTheory : Prop where
  tame (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p)
    (A : AGp (Sp (La.G p))) (hA : A.AbVar)
    (D : Condition A)
    (bij : ∀ v, Function.Bijective fun x : D.geo v => ℓ • x) :
    Tame D.frame ℓ
  length (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p)
    (A : AGp (Sp (La.G p))) (hA : A.AbVar)
    (L : PolyFrac ℚ) (hL : IsL p A L) :
    ∀ᶠ m in atTop, ∀ D : Condition A,
      (∀ v, Function.Bijective fun x : D.geo v => ℓ • x) →
      pass D.frame ℓ m (padicValRat ℓ (L.eval (probe ℓ m)))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
