module

public import OAI.NumberTheory.BSD.C10.Outer.Base
public import OAI.NumberTheory.BSD.C10.Indice
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C10

variable {C L M : Stage} {ι : Type}
variable [L.Tensor] [M.Tensor]

/-- Raw representatives for carrier cubes. -/
structure Spool (forget : ι → Ind)
    (T : Transport (fun _ : Ind => C) L)
    (P : Carrier L M)
    (U : Transport (fun _ : ι => C) M) where
  piece : ι → C.Obj
  link : U.Link piece P.piece
  externalLink (E : T.External) :
    U.Link (fun i => E.fin (forget i)) (P.F.obj E.lim)

namespace Spool

variable {forget : ι → Ind} {T : Transport (fun _ : Ind => C) L}
variable {P : Carrier L M} {U : Transport (fun _ : ι => C) M}
variable (S : Spool forget T P U)

/-- Compatibility of all external representatives with a square. -/
def Compatible (sq : Transport.Square forget (fun _ => .id C) P.F T U) : Prop :=
  ∀ E : T.External,
    sq.Compat (fun _ => (AddFun.id C).root _) (P.F.root _) E.link (S.externalLink E)

variable [C.Tensor]

@[implicit_reducible]
def raw (I : Idx) (E : T.External) (i : ι) : C.Obj :=
  Obj.tensor (fun _ : I => S.piece i) ⊗ₒ E.fin (forget i)

def linkRaw [U.Monoidal] (I : Idx) (E : T.External) :
    U.Link (S.raw I E) (P.base I E) :=
  (Transport.Link.tensor (fun _ : I => S.link)).tens (S.externalLink E)

end Spool
end OAI.NumberTheory.BSD.C10
