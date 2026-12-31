module

public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Biproduct instance bridge.
-/

open CategoryTheory Limits

instance DGCat.hasBinaryBiproducts (C : DGCat) [Stable C] : HasBinaryBiproducts C.Obj :=
  (fun (T : TriCat) => (inferInstance : HasBinaryBiproducts T)) C.triCat

end OAI.NumberTheory.Langlands.DG
