module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Oar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Dock.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Cruise.Berth
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Sleigh.SleighRide

/-!
# Deriving balances from the paired payout assertions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {s : Stage g.d.N} {P : Nat.Primes}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}
variable {G H : Hull g E}
variable {B : Buoy G} {v : Voyage U V} {q : Haven g E P σ}
variable {J' M : Type} {V' : UFrame J'} {W : UFrame M}
variable {b : V.Branch V'} {r : Line s V' W}

namespace Oar

variable {x : G.Front U} {o : Oar q B v b r} {f : B.Fee σ}
variable [Theme.GrowLaw] [CableKit] [BareLaw] [TicketKit] [Lab.BookLaw]

theorem Fits.sound (ho : o.Fits f) {c : Dock x B v}
    {p : Spark g} {i : G.gov.Pad U} {n}
    (hp : p.Short) (hn : c.Touch σ p i n) :
    Nonempty (Sounding q.plate (o.handle c) q.a p.face (o.T p) i (c.tally f p i n)) := by
  unfold Dock.tally
  rw [ho.reads]
  exact o.ride.via ho.steers hn.hoist (ho.receipt hp hn.active)

variable {α : Donor K}

theorem follows {a : I → Multiplier}
    {c : Dock (G.deck U) B v} {h : Sleigh α q G s}
    (hh : h.Ready) (ht : h.Trial) (ho : o.Fits f)
    (hr : (r.before (v.b.trans b)).Realizes a)
    (pair : ∀ ⦃p : Spark g⦄ ⦃i⦄, p.Short → G.Active p i → o.LongPay h c p i) :
    c.Follows a h.tips f :=
  fun _ _ _ hp hi hn =>
    pair hp hi (Sleigh.tipsSound hh ht hr hp hi) (ho.sound hp hn)

theorem shadows {a : J' → Multiplier}
    {c : Dock x B v} {k : WestPath H x (v.b.trans b)}
    {h : Sleigh α q H s}
    (hh : h.Ready) (ht : h.Trial) (ho : o.Fits f)
    (hr : r.Realizes a)
    (pair : ∀ ⦃p : Spark g⦄ ⦃i⦄, p.Short → G.Active p i → o.ThinPay h c k p i) :
    c.Shadows k a h.tips f :=
  fun _ _ _ hp hi hn w =>
    pair hp hi (Sleigh.pullTipsSound hh ht hr hp w.hoist w.active) (ho.sound hp hn)

end Oar

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
