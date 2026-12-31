module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo

/-!
# Width-test panel of the pinning comparison

The label axis common degree `d` is based on the all-ones ray of the
face. Other axes used for enlarging the stencil are the coordinate
directions (separate degrees). For scale estimates the tuner uses one
hub color.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply Stereo Mountain Clearance

structure Panel where
  slot : ℕ
  F : Face
  hub : F

namespace Panel

variable (x y : Panel) (s : ℕ → ℕ) (d : ℕ)

structure Ready : Prop where
  slots : x.F.slots = {x.slot}
  degree : x.F.light s = d

abbrev beam : Beam x.F := ⟨fun _ => 1, x.hub⟩
abbrev solo := x.beam.lot d

theorem positive : x.beam.Positive := fun _ => zero_lt_one

theorem Ready.ok {x : Panel} {s d} (h : x.Ready s d) : (x.solo d).Ok x.F s :=
  x.positive.lot h.degree

abbrev twin : Twin := ⟨x.slot,y.slot,x.F,y.F⟩

abbrev thermo (d : ℕ) (c : TariffCard) : Thermo (x.twin y) :=
  ⟨x.beam, y.beam, d, c⟩

variable {x y s d}

theorem thermo_ready (hx : x.Ready s d) (hy : y.Ready s d) (ne : x.slot ≠ y.slot)
    {c : TariffCard} (g : 0 < c.g) (high : c.g < c.C) :
    (x.thermo y d c).Ready s :=
  ⟨⟨ne,hx.slots,hy.slots⟩,x.positive,y.positive,hx.degree,hy.degree,g,
    g.trans high, by change _ < _ * 1; simpa⟩

end Panel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
