module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.LocalPoly
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Volume
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Completion
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Defs

/-! # All-places local polynomials: API -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

structure LocalFactorFacts (B : Base) {A : AGp (Sp B.K)}
    (N : NeronModel B.η.hom A) (v : B.V) (P : Polynomial ℚ) : Prop where
  at_zero : P.eval 0 = 1
  pos : 0 < P.eval 1
  components : componentNumber N.G v.x ≠ 0
  volume : B.localVolume N.G v = P.eval 1 * componentNumber N.G v.x
  good {G : AGp (Sp v.k)} (c : AGp.Cart v.pt.hom G N.G) (h : G.Good) :
    P = (FFPoly.poly G).reverse ∧ componentNumber N.G v.x = 1

class LocalFactors : Prop where
  exists_unique (B : Base) (A : AGp (Sp B.K)) (a : A.AbVar) (v : B.V) :
    letI := v.loc.toAlgebra
    ∃! P, IsLocalPoly A v.K v.q P
  facts (B : Base) {A : AGp (Sp B.K)} (a : A.AbVar)
    (N : NeronModel B.η.hom A) (v : B.V) :
    letI := v.loc.toAlgebra
    ∀ {P}, IsLocalPoly A v.K v.q P → LocalFactorFacts B N v P

end OAI.AlgebraicGeometry.FunctionFieldBSD
