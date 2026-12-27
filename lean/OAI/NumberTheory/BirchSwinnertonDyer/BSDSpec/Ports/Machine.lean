module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Plant

/-!
# Ports — the machine (type)

Common interface used in several statements. For certification
of this determinant recipe see Core.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open Laurent

/-- Common data, with the plant (system of kinetic complexes and
paired models) for every guarded puncture set. -/
structure Machine where
  M : Menu
  P : Plaza
  L : Alphabet P
  C : Chamber L
  D : Dock C.Z
  plant (S : Finset Nat.Primes) (hs : Guard S) : Plant M S D

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
