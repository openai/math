module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Generous
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Calendar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Dock.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mate.Nudge

/-!
# The long and thin balances of a single donor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Emission
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g} {S : Finset Nat.Primes}
variable {h : Stage g.d.N} {hs : h.size < g.d.N}
variable (c : Cumulus W S h hs)

open Ketch

/-- For a single donor, wages and both types of readout balance. -/
structure Balances (x : Estate W.street)
    (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (ha : d.p ∉ S) : Prop where
  pays : (c.gratuity x d hd ha).Pays
  follows {I J : Type} {Y : UFrame I} {V : UFrame J}
      (v : Voyage Y V) {m} (long : v.Long m) :
    (c.southerly v).Follows (σ := .direct) m (x.tips S (h.next hs) d hd)
      (c.gratuity x d hd ha)
  shadows {I J M : Type} {Y : UFrame I} {V : UFrame J} {R : UFrame M}
      (w : Winter Y V R) (thin : w.Thin) :
    (c.easterly w).Shadows (σ := .direct) (c.heel w) (w.voyage.ratio ∘ Sigma.fst)
      (x.tips S h d hd) (c.gratuity x d hd ha)

variable {c} {x : Estate W.street}
variable {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {ha : d.p ∉ S}

lemma ShiftPay.ready (r : c.ShiftPay x d hd ha)
    (cap : c.Capsule) (hp : (W.act d hd).Polished) :
    (c.mate (x.chandler d hd hp) ha).Ready :=
  ⟨r.toHired, fun v => ⟨cap.open_cruise _ _ v, rfl⟩⟩

variable [BareLaw] [TicketKit] [CableKit]
variable [Theme.GrowLaw] [Lab.BookLaw]

theorem ShiftPay.balances (r : c.ShiftPay x d hd ha)
    (cap : c.Capsule) (hp : (W.act d hd).Polished)
    (trials : x.Trials) (course : x.Course) :
    c.Balances x d hd ha := by
  have both := course S cap.covers d hd hp ha
  have trips := both.2 h hs c cap
  have ready := r.ready cap hp
  have tested : ∀ s, ((x.chandler d hd hp).ride S s).Trial :=
    fun s => trials S cap.covers s d ha
  refine ⟨r.gratuity_pays, ?_, ?_⟩
  · intro I J Y V v m long
    exact (trips.bump v long).follows ready (both.1 _) (tested _) long
  · intro I J M Y V R w thin
    exact (trips.brush w thin).shadows ready (both.1 _) (tested _) (Fin.castSucc_injective _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus
