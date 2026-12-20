module

public import OAI.NumberTheory.BSD.C10.Twins.Carrier
public import OAI.NumberTheory.BSD.Prob.Penalty.Basic
public import OAI.NumberTheory.BSD.C11.B.QDegree

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier

open ShaFiniteness ShaFiniteness.Stage

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)

structure Beam where
  W (I : Idx) [Nonempty I] (E : L.Obj) :
    QCol I → ℝ → Penalty (P.cube I E).Cut → ℝ

variable [M.Full]

structure Profile extends P.Beam where
  D (I : Idx) [Nonempty I] (E : L.Obj) : QDegree I (P.cube I E).Cut

namespace Profile

variable {P} (π : P.Profile)

def Visible (I : Idx) [Nonempty I] (E : L.Obj) (a : (P.cube I E).Cut) : Prop :=
  a ∈ closure {b | (π.D I E).reg b}

theorem visible {I : Idx} [Nonempty I] {E : L.Obj} {a} (ha : (π.D I E).reg a) :
    π.Visible I E a :=
  subset_closure ha

end Profile
end OAI.NumberTheory.BSD.C10.Carrier
