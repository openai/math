module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport

/-!
# Laws for a pool change
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Log Pack

variable {C : Context} (V : Primary)
open scoped _root_.Matrix ComplexConjugate


structure Step (P Q : Pool C) (f : (P.D V).rational ⟶ (Q.D V).rational) : Prop where
  jet (p : Nat.Primes) (x) : (P.jetD V p).col x ≫ f.toFinite p = (Q.jetD V p).col x
  period (x : V.obj.ι → ℂ) (hx : V.obj.conj.castInt ℂ *ᵥ x = fun k => conj (x k)) :
    P.cCol V x ≫ f.toReal = Q.cCol V x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double
