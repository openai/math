module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.FG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.E67
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Xray.E8.E8

/-!
# Contact test for exceptional root systems
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

public theorem Exceptional.contact_test
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {R : Finset V} {n : ℕ} {a : Fin n → V}
    (e : Exceptional R a) (h : Roots R) : ContactTest R := by
  have c : Xray.Cleared n := by
    rcases e.rank with rfl | rfl | rfl | rfl | rfl
    · exact Xray.G2.cleared
    · exact Xray.F4.cleared
    · exact Xray.E6.cleared
    · exact Xray.E7.cleared
    · exact Xray.E8.cleared
  exact c.sound e h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
