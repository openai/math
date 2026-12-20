module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.Append
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Index
public import OAI.NumberTheory.BSD.C05.Grid.Rep.Sub
public import OAI.NumberTheory.BSD.C05.Grid.Raise.CallData
public import OAI.NumberTheory.BSD.C05.Var.Border.Art
public import OAI.NumberTheory.BSD.C05.Var.Call.Interval
public import OAI.NumberTheory.BSD.C05.DSys.Defs
public import OAI.NumberTheory.BSD.C05.Env.Basic

/-!
# Realization of calls, single diagram stage

Used as input to the realization of families by raising.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls
open Term Paints

class API : Prop where
  realize {M : MarkAlg} {A : Env} (W : DSys M A.C A.scalars)
    {κ : Bool → Type} [∀ b, Fintype (κ b)] (S : Setting W.d κ)
    (a : S.Art) (s : S.Lot) {L R : S.Cut}
    (hl : L.Here s) (hr : R.Here s) (h : L ≤ R)
    {ι : Bool → Type} [∀ b, Fintype (ι b)] (Z : DCols κ ι) :
    Rep.CallData A.scalars
      (fun i =>
        ((stage s i).cut Z (hl.ge (le_stage s i))).interval
        ((stage s i).cut Z (hr.ge (le_stage s i))))
      u (a.r 0 R - a.r 0 L) Z
      (fun b q t => a.canvas.call L R ((Paint.pair κ).probe b q) (-t))
  reg {M : MarkAlg} {A : Env} (W : DSys M A.C A.scalars)
    {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ} (s : P.Lot)
    {ι : Bool → Type} [∀ b, Finite (ι b)] (Z : DCols κ ι)
    {X : Bundle W.d} (hx : X.Good s.scope) :
    (s.diag Z hx).Reg A.scalars

end OAI.NumberTheory.BSD.C05.Calls
