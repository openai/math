module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Group

/-!
# Degree of Verschiebung on abelian varieties
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class VerschDegree : Prop where
  degree {k : Type} [Field k] {p : ℕ} [Fact p.Prime]
    {h : (p : Γ(Sp k, ⊤)) = 0} {n : ℕ} {A B : AGp (Sp k)}
    (hA : A.AbVar) (a : Cart ((Sp k).iterateFrobenius p h n) B A) :
    Isogeny a.versch ∧ a.versch.degree = (p ^ n) ^ A.dim

end OAI.NumberTheory.Transcendence.AGp
