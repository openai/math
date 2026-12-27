module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Enamel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Focus


public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition

theorem recognizes (p : Nat.Primes) : BSDSpec.Timepiece.Recognizes.{u} (enamel p) := by
  exact BSDSpec.Timepiece.Recognition.Lantern.focus p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Recognition
