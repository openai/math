module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Counted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Counted

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Vol.Lat

/-- Integral plot tameness, at ordinary budgets, has countable tests. -/
theorem counted_plotA {P : Probe} [P.Saturated] (W : Lat P) : W.plotA.Counted :=
  (counted_weight (fun _ => 0) (fun x => (W.actArchA x).coeHom)).congr
    fun _ _ => by rw [W.plotA_tame_iff_weight]; rfl

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
