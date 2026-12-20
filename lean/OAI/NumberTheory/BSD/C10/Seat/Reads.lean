module

public import OAI.NumberTheory.BSD.C10.Seat.Def
public import OAI.NumberTheory.BSD.C10.Loss.WOn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat

open ShaFiniteness ShaFiniteness.Stage
open HeckeWeil.AR (len)

variable {L M : Stage} [L.Tensor] [M.Tensor] {P : Carrier L M}

variable [M.Full] {I : Idx} [Nonempty I] {X : M.Obj}
  (S : P.Seat I X) (π : P.Profile)

def W (x : QCol I) (t : ℝ) (p : Penalty X.Cut) : ℝ :=
  WOn (π.W I S.coeff) x (S.sub.pull ⊥) (S.sub.pull ⊤)
    (t - S.q.eval x) (p.push S.sub.pull)

def law (x : QCol I) (a b : X.Cut) : Law :=
  (C10.spectrum (π.W I S.coeff) x (S.sub.pull a) (S.sub.pull b)).shift (-S.q.eval x)

structure Agrees (D : QDegree I X.Cut)
    (V : QCol I → ℝ → Penalty X.Cut → ℝ) : Prop extends S.Ready π where
  reg (u) : D.reg u ↔ (π.D I S.coeff).reg (S.sub.pull u)
  d {u} : D.reg u →
    D.d u = (π.D I S.coeff).d (S.sub.pull u) -
      (π.D I S.coeff).d (S.sub.pull ⊥) - len u • S.q
  pressure (x t p) : (∀ u ∈ p, D.reg u) → V x t p = S.W π x t p

end OAI.NumberTheory.BSD.C10.Carrier.Seat
