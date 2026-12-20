module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Defs
public import OAI.NumberTheory.BSD.C11.Mural.Pi
public import OAI.NumberTheory.BSD.Cat.Ultra.Link

/-!
# Limiting graded cuts from Murals and Transport

For factored degree proofs it helps to separate this definition and its concrete
instantiation at W from further API (Good, Tensor, Stable).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.GrLim

open ShaFiniteness ShaFiniteness.Stage

variable {C : ℕ → Stage} [∀ n, (C n).Full] {D : Stage} {tr : Transport C D} [tr.Exact]
variable {ι : ℕ → Type} [∀ n, PartialOrder (ι n)] [∀ n, Finite (ι n)]
variable {X Y : ∀ n, (C n).Obj} {W : D.Obj}

/-- Linearize columns per stage, then transport. -/
def ofMural (m : ∀ n, Mural (ι n) (X n) (Y n)) (l : tr.Link Y W) : GrLim X W where
  cut {s} _ a :=
    (Transport.Link.pi fun _ : s => l).cut fun n => ((m n).cp s).linear (a n)

end OAI.NumberTheory.BSD.C11.GrLim
