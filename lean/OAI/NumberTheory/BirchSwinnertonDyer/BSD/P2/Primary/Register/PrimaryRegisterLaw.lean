module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register.MatrixRegisterLaw

/-! # Law on a primary register after priors

The conclusion of the matrix argument.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register

open SharedCat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Problem ι} (r : Register p)
  [∀ i, (p.P i).IsArith] {A : Pole} (h : 0 ≤ A) (hl : A.AtLevel r.F)
  {e : Term (Marker p.P)} (he : ∀ m ∈ e.vars, m.AtLevel r.F)

include h hl he

theorem size_eval (t) :
    size ((e.eval (r.score A)).level t) = reference p.u p.P p.a (p.W - A.width) e t := by
  exact Proof.size_eval r h hl he t

theorem eval_split :
    (e.eval (r.score A)).Split := by
  exact Proof.eval_split r h hl he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
