module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Matches
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

/-!
# Bilateral appointment syntax

A short appointment and a portfolio of terrain bids at members invited
with zero lag. Thus no two dossiers need vary for horizontal comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {w : Street g K L}

structure Meeting (w : Street g K L) where
  p : AbsPlan g K
  b : Spark g
  short : b.Short
  i : w.R.Pad mainU
  salary : w.R.Salaried p b.slot (b.palette mainU) i
  c : Multiplier

namespace Meeting

abbrev hub (m : Meeting w) := w.R.hub w.D m.b.face m.i

structure Guest (m : Meeting w) where
  d : Donor K
  hd : d.p ∉ g.S₀
  shows : m.p.Shows d 0

namespace Guest

variable {m : Meeting w} (k : m.Guest)

abbrev Q := w.Q k.d k.hd

abbrev l := k.Q.scope
abbrev terrain := g.plainLag k.l 0 m.b.colors

/-- The price quoted by the guest for this tariff. -/
abbrev bill (a : k.Q.film.Tariff w.D) : m.hub.C.Obj → ℂ :=
  k.Q.rClaim (w.r k.d k.hd) a (fun _ => m.c) m.b.face m.b.face (fun _ => k.terrain) m.i

end Guest
end Meeting
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence
