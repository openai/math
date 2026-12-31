module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.Belt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Price

/-! Left spectator compatibility in an EP year. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet

open CategoryTheory.Langlands

open LatticeModifications PIT Coat Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable (q : Fleet) (w : Height)

variable (z : q.N)

abbrev Belting := (q.E.socket w).Belt (q.endpt z)

theorem belting [ActionRealization.{0}] :
    Nonempty (q.Belting w z) :=
  Socket.has_belt _ _ (q.E.backlit w)

namespace Belting
variable {q w z} (b : q.Belting w z) {g h k : PIT.Grade} {X Y : q.N}

abbrev axle (X : q.N) (g : PIT.Grade) :
    IsoA (b.F (q.Room w X g)) (q.Room w (z ⊗ₒ X) g) :=
  b.row (q.endpt X) (q.coeff g)

theorem price (X : q.N) (p : Sb (q.Plain w g)) :
    (axle b X g).hom.push (b.F.sub (q.stake w g X p)) =
      q.stake w g (z ⊗ₒ X) p :=
  b.cut (q.endpt X) (q.coeff g) p

theorem shift {e : h + g = k}
    {a : q.DCar g X Y} {f}
    (u : q.Taking w e a f) :
    q.Taking w e (a.whiskL z)
      ((axle b X h).inv ≫ₐ b.F.map f ≫ₐ (axle b Y k).hom) := by
  obtain ⟨c,hc,rfl⟩ := (q.taking_iff ..).mp u
  exact (q.taking_iff ..).mpr ⟨_,hc.whiskL z,(b.side c e).symm⟩

theorem scaleD : b.F.Scales (q.D.B.rank z) := by
  rw [← q.rank]
  exact b.scales

end Belting
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
