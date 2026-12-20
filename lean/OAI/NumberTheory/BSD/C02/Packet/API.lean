module

public import OAI.NumberTheory.BSD.C02.Packet.Library
public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Chime.Outcome

/-!
# Pressure packet supply
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Packet

open Filter
open Mill

/-- Eventual approximate absorption at every finite place. -/
def cartFree [Timbre] {K : NF} : Freedoms K :=
  fun a v D => ∀ ε : ℝ, 0 < ε → ∀ᶠ t in endF,
    enc v.2 (a.cfg t) * (D.pull (a.port t)).run ≤
      enc v.2 (a.cfg t) * Bell.cash ε

/-- Absolute constants; a packet library at every ambient field and
compatible product-formula price system. -/
class Supply [Timbre] : Prop where
  get : ∃ c : Constants, ∀ (K : NF) (R : Rot.PF K),
    Nonempty (Library c R.cold.offer R.finQuote cartFree)

end OAI.NumberTheory.BSD.C02.Packet
