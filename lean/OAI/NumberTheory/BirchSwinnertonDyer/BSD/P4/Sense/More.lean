module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Access

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3 Patch
variable {R : Realization} [R.World] {p : Nat.Primes}

variable (S : Sense R p Unit) (w : Wrd Unit) {d : Pole} (f : R.OSat S.dir d)

lemma wind_lifts :
    S.Lifts w (S.gust () f) (S.wind w f) :=
  S.wind_eq w f ▸ S.breezeOp_lifts w f

lemma wind_eta :
    (S.eta w).Chord (S.eta w) (S.wind 1 f) (S.wind w f) :=
  (S.wind_lifts w f).eta (S.wind_lifts 1 f)

lemma wind_base :
    S.baseTxn.Rel S.baseTxn (S.gust () f) (S.wind 1 f) :=
  (S.wind_lifts 1 f).base

lemma wind_red_aux {n} (h : n ≤ S.n) :
    (S.red h w).Rel (S.red h w) (S.wind w f) ((S.withN n).wind w f) :=
  (S.wind_lifts w f).red h ((S.withN n).wind_lifts w f) (S.gust_red () f h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
