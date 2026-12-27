module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti.Color
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti.ProphecyImpl


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti

open _root_.CategoryTheory CategoryTheory Limits Log P2 SharedCat Rebound P4


variable {C : Context} {X : Ribbon} {c : ℝ} {a : Wide.Pole (Place ℚ)}

noncomputable def predict (h : Fit C X c a) (k : ℝ) : Prophecy h.valid h.high k := by
  exact spell h k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Betti
