module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Integral.Ring
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Closed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Generated
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Desk.Charted
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Perform
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.MDSProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Arrange

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open Atmosphere

theorem AtmosphereKit.proved : AtmosphereKit := by
  constructor
  intro _ K _ S G H _ _ σ size fwd bwd t ht hand B _ _ F w hw
  obtain ⟨P⟩ := Integral.exists_desk (closed _) ht (generated ht hand) hand
  obtain ⟨π⟩ := exists_performance P hw.laws (fun _ => closed _)
  rw [funext size] at fwd bwd
  exact π.arrange P.charted size hw (π.mds hw fwd bwd)
    (fun h => exists_performance P h (fun _ => closed _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
