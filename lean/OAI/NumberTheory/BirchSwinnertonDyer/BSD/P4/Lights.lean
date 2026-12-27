module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Tie

/-! # Buoyancy of star systems -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

theorem Context.buoyant_buoy (C : Context) (Y : Primary) (p : Nat.Primes) (a : C.Coast) :
    (C.buoy Y a).Buoyant p := by
  exact Spiral.buoyant_buoy C a Y p

namespace Basin

variable (B : Basin) (Y : Primary) (p : Nat.Primes)

theorem lights : B.Lights Y p :=
  B.buoyant_buoy Y p

lemma buoyant_harbor (d k n) : (B.harbor d Y k n).Buoyant p :=
  (B.lights Y p).harbor d k n

lemma buoyant_hub (d n) : (B.hub d Y n).Buoyant p :=
  (B.lights Y p).hub d n

lemma buoyant_lane (n) : (B.lane Y n).Buoyant p :=
  (B.lights Y p).lane n

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
