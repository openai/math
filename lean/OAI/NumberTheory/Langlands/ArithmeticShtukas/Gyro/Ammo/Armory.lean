module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Charge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Desk.Carousel

/-!
# Ammo wiring
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

/-- Gyro payload supply for earnings tests. -/
theorem Ammo.proved : Ammo := by
  constructor
  intro _ _ _ _ _ _ _ _ _ _ h
  exact Desk.Tickets.ammo (Desk.tickets h) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
