module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gust

/-! # Clock property for Cove systems -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Cove
variable {B : Basin} (c : Cove B)

theorem keepL (Y : Primary) (v) : (c.pondL Y v).KeepsTime := by
  exact c.staticKeepL ..

theorem keepY (Y : Entries c.S) : (c.pondY Y).KeepsTime := by
  exact c.staticKeepY ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Cove
