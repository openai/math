module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Menu

/-!
# Radial shelf

Package a bare chronicle together with an assortment enabling
clearance at its venues.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance

open LatticeModifications Moray Filigree Wall FieldSetup

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  (g : Config F) (l : g.setup.Scope p)

/-- A choice of bare chronicle (also called Dusk)
and an assortment of roots for geometric clearance. -/
structure Shelf where
  k : (g.arcCenter l).Chronicle
  Y : Set (Root (g.arcRise l))

abbrev Measures :=
  Radii (a := g.slot l) (g.arcCenter l).a

namespace Shelf

variable {g l} (s : Shelf g l)
local notation "G" => g.arcRise l

abbrev salon : Salon (G) :=
  letI := g.arc_no_aux l
  Salon.bare s.k s.Y

abbrev pantry : Pantry (G) := s.salon.pantry

/-- Radial for the standard choice of exposures.
Hence compatible with clearance for other scopes. -/
structure Prepared (r : Reservoir) : Prop where
  stock : s.salon.Stock r
  radial (h : Nonempty (Measures g l)) :
    s.salon.L.Radial s.Y (g.arcCenter l).a (Classical.choice h)

lemma assortment [HaveRadial] (m : Menu (G)) :
    ∃ Y, ∀ (k : (g.arcCenter l).Chronicle) {r},
      let u : Shelf g l := ⟨k, Y⟩
      u.salon.flare.Tour → k.market.Ready r → u.Prepared r := by
  have h : Nonempty (Measures g l) := HaveRadial.radii ..
  let := g.arc_no_aux l
  obtain ⟨Y, qual⟩ := m.radial (g.arcCenter l) (Classical.choice h)
  refine ⟨Y, ?_⟩
  intro k r u tour ready
  exact ⟨(qual k tour ready).1, fun _ => (qual k tour ready).2⟩

end Shelf
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance
