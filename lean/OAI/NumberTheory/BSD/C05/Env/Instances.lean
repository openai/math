module

public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.Cat.Link

/-! # Two instance shims for Env -/

public noncomputable section
namespace OAI.NumberTheory.BSD.C05.Env
open ShaFiniteness Stage

instance (A : Env) : A.C.Rational :=
  ⟨⟨A.scalars.restrict (algebraMap ℚ Kalg)⟩⟩

instance {A B : Env} {I : Type} {u : Ultrafilter I} (e : A.Ext B u) : e.F.Vol :=
  ⟨e.vol⟩

end OAI.NumberTheory.BSD.C05.Env
