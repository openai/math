module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Reflect

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
open P2

public theorem relays (R : Realization) [R.World] (c p : Nat.Primes) :
    Relays R c p := by
  exact relays.impl R c p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
