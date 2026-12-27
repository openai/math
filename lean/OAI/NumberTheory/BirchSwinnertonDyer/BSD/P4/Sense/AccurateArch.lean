module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Impl.AccurateArchImpl

/-! # Multiple archimedean pins, optionally connected by a seam -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps : List (Cut (STw p I))} {V : Set I}

lemma accurate_arch (h : S.ListensArch ps V) :
    S.Accurate (WKey.InArch V) ps (fun _ => True) := by
  exact Impl.accurate_arch S h

lemma accurate_arch_edge {x y : I} {e : Cut Seam}
    (h : S.ListensArch ps V)
    (he : S.Listens ps (.edge x y e))
    (hx : x ∈ V) (hy : y ∈ V) (hw : (WKey.edge x y e).WF) :
    S.Accurate (WKey.InArchEdge V x y e) ps (WKey.edge x y e).Labels := by
  exact Impl.accurate_arch_edge S h he hx hy hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
