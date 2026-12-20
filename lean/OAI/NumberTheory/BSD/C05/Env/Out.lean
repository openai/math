module

public import OAI.NumberTheory.BSD.C05.Env.Exist
import OAI.NumberTheory.BSD.Cat.Ultra.Exists
import OAI.NumberTheory.BSD.Cat.Ultra.Limit
import OAI.NumberTheory.BSD.Cat.Ultra.Linear
import OAI.NumberTheory.BSD.Cat.Ultra.TensorDesc
import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies

/-!
# Ambient tensor rank ultrapowers
-/

namespace OAI.NumberTheory.BSD.C05.Env
open ShaFiniteness Stage

public theorem extensionAPI : ExtensionAPI where
  extend A {I} u := by
    obtain ⟨D, bd, _, P, pex, h⟩ := Transport.exists_ultra (fun _ => A.C) u
    obtain ⟨tensor, ⟨mon⟩, tvol⟩ := h.exists_tensor
    have := h.strict
    have := h.presents.tensorFlat
    let B := of D (P.pushKLin (fun _ => A.k))
    have ad := h.diag_adm (fun _ => AddFun.id A.C)
    let d := P.diagAccompanies _ ad
    refine ⟨B, ⟨{
      F := P.diag _ ad
      P := P
      ultra := h
      diag := d
      diagMonoidal := P.diag_isMonoidal _ ad
      linear := d.linear (P.linear_pushKLin _) (fun _ => AddFun.Linear.id)
    }⟩⟩
  full {A B I u} e hu :=
    letI : UFree u := ⟨hu⟩
    e.ultra.full

end OAI.NumberTheory.BSD.C05.Env
