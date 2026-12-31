module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Sun
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mariner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Border
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.BookUtil

/-! The sampled price window (as for Caravel's accelerated sample). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Cache Diagonal Jewel Buoy Mariner

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}
  {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}
  {π : (W.bind Z).Reindex L.U} {rs : Table π m}
  {p : L.years.Buttons}
  (b : Reef.Border π h.h p g.schedule g.σ h.recp rs g.Ω)
  {u : (L.pier m).Rate} {v : ∀ j, (pier π m j).Rate}

open Lab

include b

lemma scope : L.years.Choir π p g.schedule g.t.fy m :=
  ⟨b.ci, b.bij, b.listed.valid.fy, b.rows.mono fun _ i => i.valid.fy⟩

variable [BareLaw] [BookLaw] [Price.InitialAPI]

lemma window (f : Floats π u v) :
    Nonempty (Sun (K := (fleet π m).bup) (scan π m) (L.pier m).price u
      (fun j => (pier π m j).price) v) := by
  have k := scope b
  have := k.ci
  have law := bareLaw K .direct
  have stock : (fleet π m).Stock (g.t.fy.light g.schedule) :=
    Catalog.family_stock (k.rows.mono fun _ i => law.base.bench i)
  have hp := stock.inPrint
  have e := (law.scanRules.passport k).shows (law.base.bench k.full)
    hp.bench g.zone (.self g.zone)
  obtain ⟨w,c,l,r⟩ := f.price
  refine ⟨⟨hp.family_matches g.zone, ?_, w, c, f.valid, r, l⟩⟩
  exact (hp.family_price g.zone).symm ▸ e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
