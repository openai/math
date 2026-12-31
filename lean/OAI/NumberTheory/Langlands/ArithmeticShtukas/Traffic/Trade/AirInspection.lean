module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Open.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winder.Inspector
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.TradeLow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current.BriefCurrent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winder.Inspection
import OAI.NumberTheory.Langlands.ArithmeticShtukas.G3Proof

/-!
# Inspection clears traffic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

namespace Traffic

variable [HasDonors g K] {u : Traffic R G s}

theorem Trade.open_of_inspection {q : Fuel} (t : u.Trade S)
    (hr : RUp R q) (hg : GUp G q s)
    {r : Micron} (p : r.Pullable) {D}
    (w : u.winder.Inspected S G.bureau R.bureau r D) :
    u.Open S := by
  have pre : u.winder.Preflight S :=
    fun hp hh hh' near =>
      (t.taxi hp hh hh' near).mono fun _ hc => hc.reel
  have a := w.audit p t.low pre
  exact
    { toTrade := t
      weave := fun hw ht hd hx _ =>
        Shift.Goes.of_fuel (hg.scale _ _) (hg.scale _ _) (ht.current hd).briefing.quotients
          (fun _ hd => a.passage_weave hw ht hx hd)
      fly := fun hf ht hd hx hy =>
        Shift.Goes.of_fuel (hg.scale _ _) (hr.scale _ _ _) (ht.current hd).briefing.quotients
          (fun _ hd => a.passage_flight hf ht hx hy hd) }

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
