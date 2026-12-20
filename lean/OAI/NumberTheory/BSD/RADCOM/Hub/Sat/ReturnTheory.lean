module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

/-!
# Internal returns — signatures

`ReturnTheory.{u}` where u is the universe of your (small) index type.
Any unrestricted limit V of powers of a monster W admits returns
for constant maps. See `Sat.Defs` for the return API.

`ReturnTheory.{0}` also supplies completeness on the monster itself.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
universe u

/-- Return from unrestricted ultralimits (see `Returns`). -/
class ReturnTheory : Prop where
  returns {ι : Type u} [Small.{0} ι] [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} [FreeUl U]
    {W V : Coh} [W.Core] [W.Monster] [V.Core]
    (L : Limit U (fun _ => W) V) (D : L.Const) :
    Returns D.toStrong
  complete (W : Coh) [W.Core] [W.Monster] : W.FormComplete ∧ W.TorComplete

lemma Monster.torComplete [ReturnTheory.{0}]
    (W : Coh) [W.Core] [W.Monster] : W.TorComplete :=
  (ReturnTheory.complete.{0} W).2

lemma Monster.formComplete [ReturnTheory.{0}]
    (W : Coh) [W.Core] [W.Monster] : W.FormComplete :=
  (ReturnTheory.complete.{0} W).1

end OAI.NumberTheory.BSD.RADCOM.Coh
