module

public import OAI.NumberTheory.BSD.C03.Trim.Strong
public import OAI.NumberTheory.BSD.Central.Arith.Pull

public section
noncomputable section

namespace OAI.NumberTheory.BSD

instance {A : AC} [A.Tensor] [A.Ntensor] : A.trim.Ntensor where
  tens h k := (AC.Bundle.neutral_untrim _).mp
    (((AC.Bundle.neutral_untrim _).mpr h).tens ((AC.Bundle.neutral_untrim _).mpr k))

namespace ArithSys

variable [Pull] (T : ArithSys)

def trimData : T.A.trim.Arithmetic :=
  (exists_pull T T.A.trimStrong).choose

@[expose, implicit_reducible]
def trim : ArithSys :=
  T.trimData.sys

def trimExtData : ExtData T.trim T T.A.trimStrong :=
  (exists_pull T T.A.trimStrong).choose_spec.some

@[expose, implicit_reducible]
def trimExt : T.trim.Ext T :=
  ⟨T.A.trimStrong, T.trimExtData⟩

instance : T.trim.A.Dense := inferInstanceAs T.A.trim.Dense

instance : T.trim.A.Trimmed := inferInstanceAs T.A.trim.Trimmed

instance : T.trimExt.F.C.Full := inferInstanceAs T.A.trimStrong.C.Full

instance : T.trimExt.F.C.EssSurj := inferInstanceAs T.A.trimStrong.C.EssSurj

variable {T}

namespace Ext

variable {S : ArithSys} [S.A.Dense] [S.A.Trimmed] (e : S.Ext T)

def narrowData : ExtData S T.trim e.F.narrow :=
  (exists_factor T.trimExt e.F.narrow e.data).choose

@[expose, implicit_reducible]
def narrow : S.Ext T.trim :=
  ⟨e.F.narrow, e.narrowData⟩

theorem comp_narrow : T.trimExt.comp e.narrow = e :=
  congrArg (Ext.mk e.F) (exists_factor T.trimExt e.F.narrow e.data).choose_spec

end Ext

@[expose, implicit_reducible]
def Ext.trim {S : ArithSys} (e : S.Ext T) : S.trim.Ext T.trim :=
  (e.comp S.trimExt).narrow

theorem Ext.comp_trim {S : ArithSys} (e : S.Ext T) :
    T.trimExt.comp e.trim = e.comp S.trimExt :=
  (e.comp S.trimExt).comp_narrow

end ArithSys
end OAI.NumberTheory.BSD
