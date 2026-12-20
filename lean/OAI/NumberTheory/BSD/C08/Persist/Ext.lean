module

public import OAI.NumberTheory.BSD.Central.Arith.ExtOps
public import OAI.NumberTheory.BSD.Central.Arith.Env
public import OAI.NumberTheory.BSD.C08.Persist.Persistence

/-!
# Evaluation pullback on arithmetic extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.ArithSys.Ext

open Filter

variable {S T V : ArithSys} (e : S.Ext T)
variable (pr : Set Nat.Primes) [Fact (pr ∈ cofinite)]

def eMap : (S.env pr).EMap (T.env pr) :=
  (S.env pr).eMap (T.env pr) e.F.toMap

@[simp] theorem eMap_id : (id S).eMap pr = .id (S.env pr) :=
  (S.env pr).eMap_id

variable [AC.BarePlace.EvalGap] [AC.BarePlace.PullEvalGap]

theorem persists_eMap : (e.eMap pr).Persists e.F.toMap 1 :=
  (S.env pr).persists_eMap (T.env pr) e.F.toMap (fun p => e.place p.val)

theorem compat_eMap : (e.eMap pr).Compat e.F.toMap 1 :=
  (e.persists_eMap pr).compat

theorem eMap_comp (f : T.Ext V) :
    (f.comp e).eMap pr = (f.eMap pr).comp (e.eMap pr) :=
  (S.env pr).eMap_comp (T.env pr) e.F.toMap (V.env pr) f.F.toMap
    (fun p => (e.place p.val).bare) (fun p => (f.place p.val).bare)

end OAI.NumberTheory.BSD.ArithSys.Ext
