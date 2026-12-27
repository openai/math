module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Telegraph

/-!
# Archimedean taper tests in one window

The same high stage with the same prefix band can be used with
different coefficients; one `Antenna` collects these.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P4 P4.WX P4.Bead

variable {C : Context}

/-- Common settings for a family of transmitters in one
window, at bead cutoff. -/
abbrev Antenna (W : WX C) := W.Airwave

variable {W : WX C}

namespace Antenna
variable (u : Antenna W)

/-- Transmitter at the bead cutoff. -/
abbrev tx (V : Primary) : W.Transmitter where
  toAirwave := u
  Y := V
  q _ := u.s.hi
  lin := .const ..
  under _ := le_rfl

abbrev High (V : Primary) : Prop :=
  (u.tx V).High

/-- Room for a window of depth k. -/
def Room (V : Primary) : Prop :=
  0 ≤ u.k ∧ ∀ i, ((u.B i).wireY V u.s.hi).High
    ((u.a - W.north.single u.k) i)

/-- Screen op in the window. -/
abbrev ink (φ : LocallyConstant ArchSector ℤ) :=
  (W.zoneInk u.x φ).op u.sun

abbrev stamp (φ : LocallyConstant ArchSector ℤ) : u.cell 1 ⟶ u.cell 1 :=
  W.station.eval0 u.ps (u.ink φ)

/-- Sector action on the pin band. -/
abbrev screen (φ : LocallyConstant ArchSector ℤ) : u.pin ⟶ u.pin :=
  (u.gauge 1).send (u.gauge 1) ((Γmap (u.stamp φ)).app _)

variable {V : Primary} (h : u.High V)

abbrev page := (u.tx V).page h

/-- Prefix read in a Betti coordinate. -/
abbrev pulse (j : V.obj.ι) (i : W.α) :
    (u.page h).raw i ⟶ u.pin.raw i :=
  (u.tx V).pulse h j i

end Antenna

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
