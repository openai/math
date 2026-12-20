module

public import OAI.NumberTheory.BSD.Central.Arith.ExtOps

/-!
# Descent across changes preserving all coherent data

Across a strong extension inducing equivalence of coherent categories,
one can transport arithmetic coordinates back. If the source is dense,
it has automatic specialization operations, which match any target ones.

Though the coordinate maps are only generic and there is no fullness
condition on generic arrows, they can be lifted via their integrality
into budget twists.

Also, for an extension with the coherent functor full, another extension
to its target can be factored through it whenever the underlying strong
extension can.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.ArithSys

class Pull : Prop where
  exists_pull (T : ArithSys)
    {A : AC} [A.Tensor] [A.Ambient] [A.Ntensor] [A.Scalable] [A.Dense]
    (F : A.Strong T.A) [F.C.Full] [F.C.EssSurj] :
    ∃ d : A.Arithmetic, Nonempty (ExtData d.sys T F)
  exists_factor {S T U : ArithSys} (e : T.Ext U) [e.F.C.Full]
    (F : S.A.Strong T.A) (d : ExtData S U (e.F.comp F)) :
    ∃ d' : ExtData S T F, (e.comp ⟨F, d'⟩).data = d

export Pull (exists_pull exists_factor)

end OAI.NumberTheory.BSD.ArithSys
