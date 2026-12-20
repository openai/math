module

public import OAI.NumberTheory.BSD.C09.Chart.Subquot
public import OAI.NumberTheory.BSD.C10.Twins.Profile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier
open ShaFiniteness ShaFiniteness.Stage

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

structure Seat (I : Idx) (X : M.Obj) where
  coeff : L.Obj
  sub : (P.cube I coeff).Subquot X
  q : QHerm I

namespace Seat

variable [M.Full] {P} {I : Idx} [Nonempty I] {X : M.Obj} (S : P.Seat I X) (π : P.Profile)

/-- Regular endpoints and correct center. We will subtract q from
slopes (subtract len times q from degrees). -/
structure Ready : Prop where
  bot : (π.D I S.coeff).reg (S.sub.pull ⊥)
  top : (π.D I S.coeff).reg (S.sub.pull ⊤)
  centered :
    (π.D I S.coeff).d (S.sub.pull ⊤) - (π.D I S.coeff).d (S.sub.pull ⊥) =
      X.vol • S.q

end Seat
end OAI.NumberTheory.BSD.C10.Carrier
