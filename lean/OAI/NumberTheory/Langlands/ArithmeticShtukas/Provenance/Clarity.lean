module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Itinerary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Settled

/-!
An insurance claim for itineraries: no ambiguity in the
conditions put on route choices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] {p₀ : Nat.Primes}

/-- Once stations and engine shifts are fixed, no ambiguity
in motion despite path choices. Also individual entries
and return portions have no holonomy. -/
structure Crisp (G : GGov g L) (D : Depot L)
    (engine : (Fin g.n → ZF K g.ι) → Engine G) : Prop where
  enters {x y i j f f'} : Enters G D x y i j f → Enters G D x y i j f' → f = f'
  return_path {n x y i j f f'} :
    Commuting G D n x y i j f → Commuting G D n x y i j f' → f = f'
  travels {p j i board z f f'} : Travels G D p j i board z (engine z) f →
    Travels G D p j i board z (engine z) f' → f = f'

/-- No ambiguity in projections, either, for these exposure shifts. -/
def ClearShot (G : GGov g L) (D : Depot L)
    (Q : Service g.setup L p₀) (c : Multiplier) (exp : Exposure Q G c) :=
  ∀ (p : Spark g), p.Short → ∀ i : G.Pad mainU, OpenPad G (fullSpark p) i →
    Sharp Q.film D (G.coupon _) Q.dials g.dimensions p.face
      (terrain Q p) (width c) exp i

theorem Itinerary.unique {G : GGov g L} {D : Depot L} {Q : Service g.setup L p₀}
    {engine : (Fin g.n → ZF K g.ι) → Engine G} (a : Crisp G D engine)
    {c exp} (b : ClearShot G D Q c exp)
    {p j i board fee move salary board' move' salary'}
    (h : Itinerary G D Q p c j i board engine exp fee move salary)
    (h' : Itinerary G D Q p c j i board' engine exp fee move' salary') :
    board = board' ∧ move = move' ∧ salary = salary' := by
  cases a.enters h.enter h'.enter
  exact ⟨rfl,funext fun _ => a.travels (h.moves _) (h'.moves _),
    h.reads.unique (b _ h.short _ h.enter.dst) h'.reads⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
