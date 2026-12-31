module

public import OAI.NumberTheory.Langlands.Thermometer
public import OAI.NumberTheory.Langlands.SGBin

/-!
# Time-dyadic registers

Raw ingredient for defining "Foam" scores. In application these are powers
by **time**, not rate. Including thermal marker for the anchor
parallelism condition on scores. See `FoamBasic`.
-/

@[expose] public section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

/-- Neutral registers successively squares, with thermal marker at time 1.
No compatibility demanded between square roots and marker here. -/
structure FoamSpray (Γ : SG) (C : Ac) [Abel C] [Measured C] [Tensor C]
    [TensorMeasured C] where
  rep : ℕ → SGFun Γ C.core
  square : ∀ n, SGBin (rep (n+1)) (rep (n+1)) (rep n)
  therm : Thermometer (rep 0)
  dim (n : ℕ) (A : Γ) : len C (rep n A) = 1

namespace FoamSpray

variable {Γ Δ : SG} {C : Ac} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]

noncomputable def pre (F : FoamSpray Γ C) (e : SGFun Δ Γ) :
    FoamSpray Δ C where
  rep n := e.seq (F.rep n)
  square n := (F.square n).pre e
  therm := F.therm.pre e
  dim n A := F.dim n (e A)

end OAI.ArithmeticGeometry.Langlands.FoamSpray
