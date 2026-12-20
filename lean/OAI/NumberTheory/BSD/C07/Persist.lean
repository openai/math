module

public import OAI.NumberTheory.BSD.C07.Payload.Defs
public import OAI.NumberTheory.BSD.C08.Persist.Ext
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong

/-!
# Replenishing calibrated data through extensions

Along an extension of arithmetic systems, all payload structure
persists. For clients we retain the compatibility of the probes
and rotations.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C07

open RankCircuits.EC

structure Payload.Link [RFClosed] {S T : ArithSys} {E : Geo} {G : PhaseGroup}
    (e : S.Ext T) (p : Payload S E G) (q : Payload T E G) where
  probes : Probes.Link e.F.N p.probes q.probes
  r : q.r = p.r.map (e.eMap (goodPrimes E))

class Persist [RFClosed] : Prop where
  step {S T} {E G} (p : Payload S E G) (e : S.Ext T) :
    ∃ q : Payload T E G, Nonempty (Payload.Link e p q)

end OAI.NumberTheory.BSD.C07
