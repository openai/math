module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortBeacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-! Arithmetic rank and realized rank. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth RankCat P3.Vol

variable {P : Probe} [P.Saturated] {W : Lat P}

lemma rk_evalRaw {A B : Log.Raw W.A} (f : A ⟶ B) :
    Ban.rk ((Ban.evalRaw W.actArchA).map f) = ENNReal.ofReal (rk f) := by
  change Ban.rk (W.evalA.map f).arch = ENNReal.ofReal (W.evalA.map f).rank
  rw [Lat.rank_eq, Ban.arrowRank,
    ← Ban.rk_toReal_eq_dim_image (W.evalA.obj A).finite, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (W.evalA.obj A).finite.rank_ne_top (Ban.rk_le_source _)

lemma rk_complexLit {A B : RCat W.tameA .L} (f : A ⟶ B) (y : B.ι) (x : A.ι) :
    Ban.rk (((PropCat.complexify P).map ((lit W).map f)).mat y x) =
      2 * ENNReal.ofReal (rk (f.mat y x)) := by
  rw [← rk_evalRaw]
  exact Ban.rk_complex _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
