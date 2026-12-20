module

public import OAI.NumberTheory.BSD.C10.Top.Room
public import OAI.NumberTheory.BSD.C12.Diag.Sum
public import OAI.NumberTheory.BSD.C10.Scan.Success
public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C10.Twins.Builder
import OAI.NumberTheory.BSD.C10.Top.Shop
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Desc
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Linear

/-!
# Building the room

* shop ultrafilter: given extension system, combine with initial
  ultrafilter and quadrature index.
* the functor from limiting neutral stage L: outer diagonal on L,
  compatible with through-terms by the reindexing square.
  This also gives linearity.
* Build Carrier etc. using success and device theorems.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness Stage Deck

public theorem built [ScreenAPI] [ShopBuild]
    [Scan.Existence] [FiniteQuery] [TwinBuilder] : RoomAPI where
  room {G A D} u a af k hl {Ω} X := by
    obtain ⟨E,rate,⟨f⟩⟩ := exists_shop u.story ⟨X.ultra, BareRate.base X.ultra⟩
    have eu : E.u = X.ultra := congrArg ScreenRate.u rate
    have hu : f.PM.Ultra X.ultra := eu ▸ f.ultra_PM

    have map : X.ultra.map X.forget = indFilter :=
      Ultrafilter.eq_of_le (ExtInd.tendsto_forget X.Sel)
    obtain ⟨F,ex,vol,mon,sq,h⟩ :=
      Transport.Square.exists_monoidal_ultra X.forget (fun _ => .id _) a.ultra hu map
    have lin : F.Linear k.toScalars E.kM.toScalars :=
      sq.linear_right hl f.linear_PM (fun _ => AddFun.Linear.id)

    obtain ⟨piece,S,O,σ,cg,compat,og,success⟩ := Scan.exists_success a X hu h
    let := a.queryable
    let : a.engine.N.Master := a.player.master
    obtain ⟨π,film,g,d⟩ := TwinBuilder.build (p := u) (b := f)
      (P := Carrier.of F piece) rate h compat success
    exact ⟨_,E,_,O,π,cg,⟨f⟩,lin,og,g,film,d⟩

end OAI.NumberTheory.BSD.C10
