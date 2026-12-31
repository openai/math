module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Strung

/-! # Tracing an X seed to its origin -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records}
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M}
  {h : Shell g x U m}

namespace Shell

def Origin (h : Shell g x U m) (v : h.h.seed) (e : Grain (fun _ : I => K)) : Prop :=
  v.grain = (h.h.ex.lot U g.t.fx m).grain e

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
