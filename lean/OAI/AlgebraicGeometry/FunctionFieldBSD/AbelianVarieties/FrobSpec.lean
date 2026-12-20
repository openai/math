module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Group

/-!
# Frobenius/Verschiebung are adjoint for pair lines
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class FVAdjunction : Prop where
  fr {S : Scheme.{0}} [IsLocallyNoetherian S]
    {A D A' D' : AGp S} (hA : A.AbVar) (hD : D.AbVar)
    {P : Bi A D} (hP : IsBi A D P)
    {p : ℕ} [Fact p.Prime] {h : (p : Γ(S, ⊤)) = 0} {n : ℕ}
    (a : Cart (S.iterateFrobenius p h n) A' A)
    (d : Cart (S.iterateFrobenius p h n) D' D) :
    P.pull (𝟙 _) d.versch = (P.base a d).pull a.fr (𝟙 _)

  versch {S : Scheme.{0}} [IsLocallyNoetherian S]
    {A D A' D' : AGp S} (hA : A.AbVar) (hD : D.AbVar)
    {P : Bi A D} (hP : IsBi A D P)
    {p : ℕ} [Fact p.Prime] {h : (p : Γ(S, ⊤)) = 0} {n : ℕ}
    (a : Cart (S.iterateFrobenius p h n) A' A)
    (d : Cart (S.iterateFrobenius p h n) D' D) :
    (P.base a d).pull (𝟙 _) d.fr = P.pull a.versch (𝟙 _)

end OAI.NumberTheory.Transcendence.AGp
