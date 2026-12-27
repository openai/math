module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateAway

/-! # Archimedean keys via boards -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps : List (Cut (STw p I))} {V : Set I}

lemma accurate_arch (h : S.ListensArch ps V) :
    S.Accurate (WKey.InArch V) ps (fun _ => True) :=
  S.accurate_away (pl := .infinite ratInf) (by simp) h

lemma accurate_arch_edge {x y : I} {e : Cut Seam}
    (h : S.ListensArch ps V)
    (he : S.Listens ps (.edge x y e))
    (_hx : x ∈ V) (hy : y ∈ V) (hw : (WKey.edge x y e).WF) :
    S.Accurate (WKey.InArchEdge V x y e) ps (WKey.edge x y e).Labels :=
  S.accurate_away_edge (pl := .infinite ratInf) (by simp) h he _hx hy hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl
