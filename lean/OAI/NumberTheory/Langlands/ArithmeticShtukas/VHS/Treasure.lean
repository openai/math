module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Embark.Pier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Embark.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Golden

/-!
# Combining paydays

Fix an era and two donors at the very end. Their pricing weather can
be arranged jointly. Unlike the two hourly wage ledgers, only
one donor is needed to earn the ride alerts and gate credentials
for the pair, so a single well-chosen bid suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]


  {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
  {I : Type} {U : UFrame I}

open Vice Cumulus Choreo

variable [TravelKit]
variable (x : Estate W.street)


/-- The station can cash in a whole ledger, with a verified bill for
every focus; the bill always refers to the very same voyage. -/
def Embark.Funded (q : Embark W S h hs U) :=
  ∃ r : q.Ledger, q.Verified r ∧
    ∃ w, ∀ i j, r i j (q.hut.rush.years (fun _ => q.ep.W j)).asWorn w =
      (x.a q.d q.hd).fee (side q.b i).face q.ep.f (q.ep.T j) (q.ep.W j)

variable (D : Daylight g.setup) (z : Iris.Dealer g.setup)
  {c₀ : Census} (y : Townhall W.toAgora c₀)

/-- Conditions to meet the era payroll at this estate. -/
structure Riches : Prop where
  festival : Festival W D
  spin (p : Nat.Primes) (l : g.setup.Scope p) : (g.slotNest l).Spun
  coverage : z.Coverage
  valid : Rush.tempo.Valid
  pays {S : _} {h : _} {hs : _} {I : Type} {U : UFrame I} (q : Embark W S h hs U) :
    q.D = D → q.c.ShiftPay x q.d q.hd q.ha → q.SetSail →
    q.Recital y z ∧ q.Boost ∧ q.Funded x

variable {x D z y}

namespace Riches


variable [W.toPalace.Installed] [TicketKit] [Vacuum.VacuumKit]
  (r : Riches x D z y)
include r

private lemma buy
    {c : Cumulus W S h hs} (lt : c.Light)
    {P : Pact W S (h.next hs)} {b : Spark g}
    (pr : P.Premiere b D c)
    {d : Donor W.T.K} {hd ha}
    (a : c.ShiftPay x d hd ha)
    (sp : P.toGear.Pays b W.toPallas D hd)
    (ι : Bool) {i : Node (W.G S (h.next hs)) U}
    (j : Stem b _ i) (w : I → Multiplier) :
    (∀ bid, Contract z d.p P.D bid → P.Esteem c b ι bid i w) ∧
      P.Buys c b ι i w (c.gratuity x d hd ha) := by
  let q (ν) : Embark W S h hs U :=
    ⟨c,P,D,b,d,hd,ha,(y.warranty d hd).polished,i,ι,w,ν⟩
  have s ν : (q ν).SetSail := ⟨lt,pr,sp,j,r.valid⟩
  have t ν := r.pays (q ν) rfl a (s ν)
  constructor
  · exact fun bid => (s w).esteem (t w).1 (t w).2.1
  · intro ν
    obtain ⟨l, m, t₀, e⟩ := (t ν).2.2
    exact (q ν).coin x l t₀ m e


theorem golden : x.Golden := by
  intro S h hs c _ lt d d' hd hd' ha ha' pay pay' b sh
  let both := fun j => cond j d d'
  have ok (j) : (both j).p ∉ g.S₀ := by
    cases j
    · exact hd'
    · exact hd
  obtain ⟨e, _, gives⟩ :=
    Gear.equip b W.toPallas D both ok (fun _ => r.spin ..) sh
  obtain ⟨P, rfl, pr⟩ :=
    r.festival _ _ _ c lt b sh e ⟨d,hd,ha,gives true⟩
  obtain ⟨bid, contract⟩ :=
    Contract.exists_bid r.coverage pr.floats.zone.good d.p
  refine ⟨P, pr.floats.toReady, pr.floats, pr.rings, pr.moorage, bid, contract.good, ?_⟩
  intro ι _ _ i j w
  have m := r.buy lt pr pay (gives true) ι j w
  exact ⟨m.1 _ contract,m.2,(r.buy lt pr pay' (gives false) ι j w).2⟩

end Riches
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
