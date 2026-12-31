module

public import OAI.NumberTheory.Langlands.FjordSticker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

/-! # Playbills before choosing a vertex inventory -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT

variable {I : Type}

structure Lobby (M : Machine I) (D ι : Type) where
  edict : Edict M D ι
  reader : Reader M D
  hedge : Hedge M
  stamp : Stamp M

namespace Lobby

variable {D ι : Type} {M : Machine I} (X : Lobby M D ι)

abbrev issue (vertices : Grove M) : Playbill M D ι :=
  ⟨X.edict,X.reader,vertices,X.stamp⟩

abbrev full := X.issue X.hedge.grove

abbrev short := X.issue (sparse X.hedge)

abbrev yaw [AddCommGroup D] := relief X.edict.head.eff

abbrev widen [AddCommGroup D] : X.short.seeds.Map X.full.seeds := putSparse _ _

end Lobby
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
