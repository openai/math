module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Absolute
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.H.Action

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

public theorem gal_eq {p : Nat.Primes} (t : Packet p) : H.gal t = Absolute.action t := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
