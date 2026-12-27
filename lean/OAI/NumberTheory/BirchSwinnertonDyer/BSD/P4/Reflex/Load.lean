module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Billow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Dust
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling.Corona
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-!
# Amplified probe recovery theorem
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex
open P3.Raw Filter

/-- Load capacity at all sufficiently high grid cutoffs for
a specified probe on a cabin that covers both low axes. -/
theorem load (B : Basin) (Y : Primary) {p : Nat.Primes}
    {r : Cabin B.toContext}
    (s : Springlet (Y.obj.localRep p)) (e : r.Seats (shoreTip B))
    (east : B.axis 1 ∈ r.range) (w : s.E.DRWeights 0 Y.height) :
    ∀ᶠ q in atTop, Loadable B Y s e q := by
  have x := Y.height_spec.localRep p
  exact (billow B Y s e east x w).load (fun q _ => Filling.traces q x w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex
