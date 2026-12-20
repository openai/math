module

public import OAI.NumberTheory.BSD.Central.Arith.Ext

/-!
# Extension principle

Supply the extra structure of an arithmetic system after a strong
extension of the underlying arithmetic category. In general one must
also extend the specialization operations at the rational places. This
requirement can be dropped when extending between dense systems, as then
specialization data are automatic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.ArithSys

class Extend : Prop where
  exists_ext_rat (S : ArithSys)
    {B : AC} [B.Tensor] [B.Ambient] [B.Ntensor] [B.Scalable]
    (F : S.A.Strong B)
    (v : Option Nat.Primes → B.Place) (hv : ∀ p, F.PlaceLink (S.rat p) (v p)) :
    ∃ d : B.Arithmetic, (∀ p, d.sys.rat p = v p) ∧ Nonempty (ExtData S d.sys F)
  exists_ext_dense (S : ArithSys) [S.A.Dense]
    {B : AC} [B.Tensor] [B.Ambient] [B.Ntensor] [B.Scalable] [B.Dense]
    (F : S.A.Strong B) :
    ∃ d : B.Arithmetic, Nonempty (ExtData S d.sys F)

export Extend (exists_ext_rat exists_ext_dense)

end OAI.NumberTheory.BSD.ArithSys
