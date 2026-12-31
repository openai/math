module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Net
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Token

/-!
# Nets: arbitrary fixed token (even illegal)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Measurements
open scoped Ac PF.PrimeCentral
open Arith PF PF.Charts Directed

namespace Loom
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {N L I : Type} [Finite L] [Finite I] (X : Roster B N) (p : Nat.Primes)

theorem token_mesh (A C : Ports (B.prime p).L) (F : Tensor.Format (Book N) I) (s : I → ℝ)
    (f : L → I → Mor A.obj C.obj) :
    Net (X := X) (p := p) (L := L) (fun i => (X.localD p i).token A C F s f) := by
  unfold Scene.token
  by_cases h : Legal (C := (B.prime p).L) Bundle.BoundedSlopes A C F s f
  · simp only [dite_eq_left h]
    exact net_issue X ⟨_,_,_,_,_,h⟩
  simp only [dite_eq_right h]
  intro; exact bot_le

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
