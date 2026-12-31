module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendWind
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TwistScreen

/-!
# More detail on the installed senders

For passing to token programs and investigating residual emissions
on the senders' hardware.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth
open Fifth.Send

section
variable [Epoch]

/-- Final screen/gate geometry and token installation per fibre. -/
structure FinalLaw (i : ℋ Fibre) : Prop where
  screen {k : ℋ Addr} : Ev (k ∈ (finalGate i).recipe.keys) →
    SingleScreen 0 (finalGate i) k finalScreen
  signal : Ev (∀ j, (finalGate i).label (i.starGate.leaf [] j) = quartet.leaf j)
  out : Ev ((finalGate i).label [] = quartet.out)
  valid {j : ℋ Addr} : Ev (j ∈ i.slots) → Token.Valid (senderToken i j)
  installed {j : ℋ Addr} : Ev (j ∈ i.slots) → Installed (senderToken i j).layout

/-- Installed gates of both senders; the only other gates in the sender
zone are token gain stages. -/
class FinalKit : Prop where
  layout : Ev (senderLayout = senderBuild)
  law {i : ℋ Fibre} (hi : Ev (i ∈ fibres)) : FinalLaw i
  sender_cases {g : ℋ Gate} {b : ℋ Bool}
      (hg : OnBoard g) (hz : Ev (g.zone = .send b)) :
    ∃ i : ℋ Fibre, Ev (i ∈ fibres) ∧ Ev (i.sender = b) ∧
      (Ev (g = finalGate i) ∨
        ∃ j : ℋ Addr, Ev (j ∈ i.slots) ∧
          ∃ n : ℋ ℕ, Ev (n < (senderToken i j).line.count) ∧
            Ev (g = ((senderToken i j).line.hop n).gate))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
