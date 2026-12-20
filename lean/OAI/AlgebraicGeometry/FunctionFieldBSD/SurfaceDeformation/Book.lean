module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Cover
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {S X T : Scheme.{0}}

/-- Monic spectral polynomial, homogeneous for the given line. -/
structure Book (d : ℕ) (L : S.Line) (P : Polynomial S.Raw) : Prop where
  deg : P.natDegree ≤ d
  lead : P.coeff d = 1
  reg (i) : (L^(d-i)).Reg (P.coeff i)

/-- Universal property of the spectral scheme. -/
structure Casts (L : S.Line) (P : Polynomial S.Raw) (p : X ⟶ S) (u : X.Raw) : Prop where
  reg : (p.lineMap L).Reg u
  root : P.eval₂ p.rawMap u = 0
  ext {T : Scheme} {a b : T ⟶ X} :
    a ≫ p = b ≫ p → a.rawMap u = b.rawMap u → a = b
  lift {T : Scheme} (q : T ⟶ S) {v : T.Raw} :
    (q.lineMap L).Reg v → P.eval₂ q.rawMap v = 0 →
      ∃ a : T ⟶ X, a ≫ p = q ∧ a.rawMap u = v

/-- Existence of the spectral scheme. -/
class Spectral : Prop where
  realize {S : Scheme} {d : ℕ} {L : S.Line} {P : Polynomial S.Raw} :
    Book d L P → ∃ (X : Scheme) (p : X ⟶ S) (u : X.Raw), Casts L P p u ∧ IsCover d p

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
