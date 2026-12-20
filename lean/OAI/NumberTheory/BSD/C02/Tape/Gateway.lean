module
public import OAI.NumberTheory.BSD.C02.Tape.Hub
public import OAI.NumberTheory.BSD.C02.Entropy.Atlas

/-!
# Passage from atlas to tape laws
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

class HubAPI : Prop where
  hub {C s K} (A : Atlas C s K) :
    ∃ H : Hub C s K, H.toFullPages = A.toFullPages

namespace Atlas
export HubAPI (hub)
end Atlas

end OAI.NumberTheory.BSD.C02
