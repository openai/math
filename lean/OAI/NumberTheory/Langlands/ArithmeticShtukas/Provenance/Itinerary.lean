module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reads

/-!
# Itinerary for a determinant triple

Policy contract at entry, motion, salary. All parameters explicit.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {p₀ : Nat.Primes}

/-- Authentic rank stations; entry from singleton to full reading palette;
motions on singleton via engine at reading palette;
salary at reading palette via exposure to actual film. -/
structure Itinerary (G : GGov g L) (D : Depot L) (Q : Service g.setup L p₀)
    (p : Spark g) (c : Multiplier)
    (j i : G.Pad mainU)
    (board : dplus G D p j ⟶ (salon G D (fullSpark p) i).C)
    (engine : (Fin g.n → ZF K g.ι) → Engine G)
    (exposure : Exposure Q G c)
    (fee : Fees Q D p c)
    (move : (Fin g.n → ZF K g.ι) → (dplus G D p j ⟶ dplus G D p j))
    (salary : (salon G D (fullSpark p) i).C.Obj → ℂ) : Prop where
  safe : RankSafe G
  enter : OnBoard G D p j i board
  short : p.Short
  moves (z) : Travels G D p j i board z (engine z) (move z)
  reads : Reads Q.film D (G.coupon _) Q.dials g.dimensions p.face
    (terrain Q p) (width c) exposure i fee salary

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
