module
public import OAI.NumberTheory.BSD.C10.Reactor.Good
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C10.Reactor.D
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD

variable {L M : Stage} [L.Tensor] [M.Tensor] {A : AC}

/-- Tensor two forms on images along a tensor functor, seen as a form on the image. -/
abbrev AC.Form.tensAlong [A.Tensor] (f : AddFun M A.G) [f.Monoidal] {X Y : M.Obj}
    (U : A.Form (f.obj X)) (V : A.Form (f.obj Y)) : A.Form (f.obj (X ⊗ₒ Y)) :=
  (U.tens V).transport (f.tensIso X Y).symm

namespace C10.Carrier
variable (P : Carrier L M)

structure Reactor (f : AddFun M A.G) where
  base (I : Idx) [Nonempty I] (x : QCol I) : A.Form (f.obj (P.pow I))
  coeff (E : L.Obj) : A.Form (f.obj (P.F.obj E))

namespace Reactor

variable {P} {f : AddFun M A.G} (R : P.Reactor f) [A.Tensor] [f.Monoidal]

def coat (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) :
    A.Form (f.obj (P.cube I E)) :=
  AC.Form.tensAlong f (R.base I x) (R.coeff E)

structure BaseValid : Prop where
  base_neutral (I : Idx) [Nonempty I] (x : QCol I) : (R.base I x).Neutral
  base_braid (I J : Idx) [Nonempty I] [Nonempty J] (e : I ≃ J) (y : QCol J) :
    (R.base I (y.submatrix e id)).transport (f.mapIso (P.powBraid I J e)) =
      R.base J y
  base_block (I J : Idx) [Nonempty I] [Nonempty J] (x : QCol I) (y : QCol J) :
    (AC.Form.tensAlong f (R.base I x) (R.base J y)).transport
        (f.mapIso (P.powBlock I J)) =
      R.base (I.sum J) (Matrix.fromRows x y)

structure Valid : Prop extends R.BaseValid where
  coeff_neutral (E : L.Obj) : (R.coeff E).Neutral
  coeff_integral {E T : L.Obj} (u : E ⟶ₒ T) :
    (R.coeff E).Integral (R.coeff T) (f.map (P.F.map u))
  coeff_deg (E : L.Obj) (u : E.Cut) : (R.coeff E).deg (f.cut (P.F.cut u)) = 0
  coeff_tens (E T : L.Obj) :
    (AC.Form.tensAlong f (R.coeff E) (R.coeff T)).transport
        (f.mapIso (P.F.tensIso E T).symm) =
      R.coeff (E ⊗ₒ T)

variable [M.Full] (π : P.Profile)

structure Works : Prop extends R.Valid, π.Regular where
  horizontal (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) :
    Horizontal (π.D I E) (π.W I E) x f.cut (R.coat I E x).D
  regular (I : Idx) [Nonempty I] (E : L.Obj) {U} (vis : π.Visible I E U)
      (h : ∀ x, (R.coat I E x).D.reg (f.cut U)) : (π.D I E).reg U
  visible_map (I : Idx) [Nonempty I] {E T : L.Obj} (u : E ⟶ₒ T)
      {U} (vis : π.Visible I E U) : π.Visible I T ((P.map I u).map U)
  visible_comap (I : Idx) [Nonempty I] {E T : L.Obj} (u : E ⟶ₒ T)
      {U} (vis : π.Visible I T U) : π.Visible I E ((P.map I u).comap U)
  visible_slot (I J : Idx) [Nonempty I] [Nonempty J] (e : I ↪ J)
      {E T : L.Obj} (s : Slot E T) {U} (vis : π.Visible I E U) :
    π.Visible J T ((P.slot I J e s).cut U)

end Reactor
end C10.Carrier
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.C10

class ReactorAPI : Prop where
  good {L M : Stage} [L.Tensor] [M.Tensor] [L.TensorFlat] [M.TensorFlat]
    [L.TensorVol] [M.TensorVol] [L.Full] [M.Full]
    {P : Carrier L M} [P.Good] {A : AC} [A.Tensor] [A.Tilted]
    {f : AddFun M A.G} [f.Monoidal] [f.Exact] [f.Vol]
    {R : P.Reactor f} {π : P.Profile} (h : R.Works π) : π.Good

namespace Carrier.Reactor.Works

theorem good [ReactorAPI] {L M : Stage} [L.Tensor] [M.Tensor] [L.TensorFlat] [M.TensorFlat]
    [L.TensorVol] [M.TensorVol] [L.Full] [M.Full]
    {P : Carrier L M} [P.Good] {A : AC} [A.Tensor] [A.Tilted]
    {f : AddFun M A.G} [f.Monoidal] [f.Exact] [f.Vol]
    {R : P.Reactor f} {π : P.Profile} (h : R.Works π) : π.Good :=
  ReactorAPI.good h

end Carrier.Reactor.Works
end OAI.NumberTheory.BSD.C10
