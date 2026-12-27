module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS

/-!
# Elliptic frames

Predicate on the concrete two-by-two representations: realized by
the Tate module in some basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common

def Framed (E : EC ℚ) (p : Nat.Primes) (ρ : GRep Gℚ ℤ_[p]) : Prop :=
  ∃ b : Module.Basis (Fin 2) ℤ_[p] (E.Tp p), ∀ g,
    LinearMap.toMatrix b b (E.ρT p g) = ρ g

variable {E : EC ℚ} {p : Nat.Primes} {ρ : GRep Gℚ ℤ_[p]}

theorem Framed.rational (h : Framed E p ρ) :
    ∃ b : Module.Basis (Fin 2) ℚ_[p] (E.Vp p), ∀ g,
      LinearMap.toMatrix b b (E.ρV p g) = (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨Algebra.TensorProduct.basis ℚ_[p] b,fun g => ?_⟩
  rw [← hb]
  change LinearMap.toMatrix _ _ ((E.ρT p g).baseChange ℚ_[p]) = _
  rw [LinearMap.toMatrix_baseChange]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
