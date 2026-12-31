module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Itinerary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charge

/-!
# Itinerary criterion for triples

A triple has been `Filmed` if it's exactly what's read off
at a literal singleton via a common itinerary.
Requires authentication of the parameters, of course!
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


open SatakeEq DG

variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {p₀ : Nat.Primes}


variable {G : GGov g L} {D : Depot L} {Q : Service g.setup L p₀}
variable {p : Spark g} {c : Multiplier}
variable {j i : G.Pad mainU}
variable {board : dplus G D p j ⟶ (salon G D (fullSpark p) i).C}
variable {engine : (Fin g.n → ZF K g.ι) → Engine G}
variable {exposure : Exposure Q G c}
variable {fee : Fees Q D p c}
variable {move : (Fin g.n → ZF K g.ι) → (dplus G D p j ⟶ dplus G D p j)}
variable {salary : (salon G D (fullSpark p) i).C.Obj → ℂ}

variable (board move salary) in
def triple : Triple (ZF K g.ι) g.n where
  D := (dplus G D p j).triCat
  move X z := (move z).h.obj X
  y X := salary (board.h.obj X)

def Filmed (G : GGov g L) (D : Depot L) (Q : Service g.setup L p₀)
    (p : Spark g) (c : Multiplier)
    (engine : (Fin g.n → ZF K g.ι) → Engine G)
    (exposure : Exposure Q G c)
    (fee : Fees Q D p c)
    (t : Triple (ZF K g.ι) g.n) : Prop :=
  ∃ j i board move salary, Itinerary G D Q p c j i board engine exposure fee move salary ∧
    t = triple board move salary

lemma Itinerary.filmed (h : Itinerary G D Q p c j i board engine exposure fee move salary) :
    Filmed G D Q p c engine exposure fee (triple board move salary) :=
  ⟨_,_,_,_,_,h,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
