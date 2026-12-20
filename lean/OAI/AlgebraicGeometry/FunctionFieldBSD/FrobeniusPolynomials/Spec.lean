module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Frobenius polynomial theorem, finite fields
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial
open Modularity.TateModule (torsion)

variable {k : Type} [Field k] (G : AGp (Sp k))

/-- Arithmetic polynomial. -/
def arithPoly : ℚ[X] := C ((poly G).eval 0)⁻¹ * (poly G).reverse

structure Result : Prop where
  byCounts : ByCounts G (poly G)
  unique {P} : ByCounts G P → P = poly G
  torsion_finite {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : k →+* Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Finite (torsion (G.pt (Sp.pt i)) ℓ)
  geo {Ω : Type} [Field Ω] [IsAlgClosed Ω] (i : k →+* Ω)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    (σ : Ω →+* Ω) (hσ : ∀ x, (σ x)^(Nat.card k) = x)
    (h : (Sp.pt i).map σ = Sp.pt i) :
    letI := Tate.finiteV _ ℓ (torsion_finite i ℓ hℓ)
    (poly G).map (algebraMap ℚ ℚ_[ℓ]) = (Tate.map ℓ (G.map σ h)).charpoly
  natDegree (h : G.AbVar) {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) :
    (poly G).natDegree = 2*d
  eval_zero (h : G.AbVar) {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d) :
    (poly G).eval 0 = ((Nat.card k : ℚ)^d)⁻¹

class Available : Prop where
  result {k : Type} [Field k] [Finite k] {G : AGp (Sp k)} (h : G.Good) : Result G

export Available (result)

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
