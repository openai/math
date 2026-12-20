module

public import OAI.NumberTheory.BSD.C07.Horiz.Unary
public import OAI.NumberTheory.BSD.Central.Arith.Env
public import OAI.NumberTheory.BSD.C04.Packet.Fixed
public import OAI.NumberTheory.BSD.Good

/-! # Horizontal packet panel -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz
open RankCircuits RankCircuits.EC Filter

class PktPanelAPI : Prop where
  pkt_localPanel (S : ArithSys) (E : Geo) {pr : Set Nat.Primes}
      [Fact (pr ∈ cofinite)] (hp : pr ⊆ goodPrimes E) {w : ℚ} (hw : 0 < w) :
    LocalPanel (S.env pr) (Z S.coord w) w (fun g : Dyad => pkt S.coord E w g)

export PktPanelAPI (pkt_localPanel)

end OAI.NumberTheory.BSD.Horiz
