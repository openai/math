module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ReturnTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagNeutral
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Neutral
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Ret

/-!
# Saturation on the neutral category

Use the return for the diagonal extension. Compose neutral ultralimit
and neutral-category return. Both have monoidal comparison isomorphisms
on the way up; pasting gives a comparison with the strict roundtrip
functor. Then strictify the square, so the return is exactly the
roundtrip on constants.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Map Filter

public theorem nSatTheory
    [Limit.Theory.{0}] [Limit.DiagTheory.{0}] [ReturnTheory.{0}] :
    NSatTheory where
  sat W := by
    intro _ _
    constructor
    intro ι U _ Z _
    obtain ⟨V, _, L⟩ := Limit.Theory.exists_limit U (fun _ => W)
    obtain ⟨L⟩ := L
    let D := L.const
    have pin : ∀ᶠ F in W.near, ∀ a : Z, F.n.arr a = a.val :=
      W.near_forall (fun a => W.near_n_arr a)
    obtain ⟨T, _, _, _, r, fix⟩ := ReturnTheory.returns L D pin
    let η : ((r.n.comp L.neutral).comp (UP.diag U W.N)).MonIso r.roundtrip.n :=
      ((MonIso.assoc _ _ _).trans (D.nConstIso.post r.n)).trans r.nRoundtrip
    obtain ⟨ret,hret⟩ := ret_of_iso _ _ _ η.toTrans η.isIso η.monoidal
    exact ⟨ret, fun a ha => hret a (fix ⟨a, ha⟩)⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
