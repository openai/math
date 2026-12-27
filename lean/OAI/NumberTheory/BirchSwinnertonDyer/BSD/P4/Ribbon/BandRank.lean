module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.RankProof.RankProof


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

lemma Ranked.one : Ranked 1 := by
  exact RankProof.scalar

lemma Ranked.all (w : Wrd Unit) : Ranked w := by
  exact RankProof.all w

lemma Ranked.prim (A : Primary) (c : ℝ) : Ranked (.ins (.plus A) () c) :=
  Ranked.all _

lemma Valid.band_arch_rank {X : Ribbon} {C : Context} (hx : X.Valid C) (k l : ℝ) :
    (X.wide C).dimB (.infinite ratInf) k l = X.density C * max (l-k) 0 := by
  exact RankProof.arch hx k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
