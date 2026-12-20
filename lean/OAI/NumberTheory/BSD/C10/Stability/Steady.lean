module

public import OAI.NumberTheory.BSD.C10.Reactor.Vertical
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import OAI.NumberTheory.BSD.C10.Stage.Supply

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier.Profile
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {M : Stage} [M.Tensor] [M.Full] [M.TensorFlat] [M.TensorVol]

def Steady {L : Stage} [L.Tensor] {P : Carrier L M} (π : P.Profile) (T : L.Obj) : Prop :=
  ∀ (I J : Idx) [Nonempty I] [Nonempty J] (E : L.Obj)
    (X : QHerm I) (hX hz) (t : ℝ) (p : Penalty (P.cube I E).Cut),
    (∀ a ∈ p, (π.D I E).reg a) →
    ((π.D (I.sum J) (E ⊗ₒ T)).scalar (X.block 0 0) hz).pressure t
        (p.push (P.blk I J E T).left) =
      ((π.D I E).scalar X hX).pressure t p * total (P.cube J T).Cut

def Stable {e : Engine} {P : Carrier e.L M} (π : P.Profile) (s : Supply e) : Prop :=
  ∀ T, s.Allows T → π.Steady T

end OAI.NumberTheory.BSD.C10.Carrier.Profile
