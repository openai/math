module

public import OAI.NumberTheory.ABC.Effective.Fold.Network
import OAI.NumberTheory.ABC.Effective.Fold.NetworkConstruction
import OAI.NumberTheory.ABC.Effective.Fold.CongruenceBridge
import OAI.NumberTheory.ABC.Effective.Fold.ElementaryMove
import OAI.NumberTheory.ABC.Effective.Fold.BoxExpansion
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

/-- Transport for a target and congruent replacements. -/
public theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    (by scl only [p.bounds, r.bounds]) (by scl only [p.bounds, r.bounds])
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.Effective.Fold
