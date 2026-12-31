module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook

/-!
# Nested momenta and balanced exposures

Geometric and combinatorial vocabulary for angular suppression in the
station lemma of ADS, especially janchor ("balanced").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

namespace WF

/-- Family representative near an interaction. Here `y` is a pitch;
we use positive-frequency representatives. -/
structure Trio where
  q : K
  y : K
  h : K

namespace Trio

abbrev Large (N : ℝ) (i : Trio) : Prop := Radial.Large N i.q i.h

/-- Same oval family. -/
def Close (N : ℝ) (i j : Trio) : Prop :=
  Price 0 (i.q - j.q) ∧ Price N (i.y - j.y) ∧ Price 0 (i.h - j.h)

abbrev energy (i : Trio) := Radial.energy i.q i.h

/-- Inner and outer oval in the same chamber, strictly ordered,
with separated pitch and charge. -/
structure Nest (p : Plane) (N : ℝ) (i j : Trio) : Prop where
  pitch : Low 0 (i.y - j.y)
  charge : Low (-N) (i.q - j.q)
  separate (s x : K) (allow : 0 ≤ i.energy x ∨ High 0 (i.energy x)) :
    let x' := x + (i.y - j.y) * p.ξ s / p.ρ s
    let gap := j.q ^ 2 * j.energy x' - i.q ^ 2 * i.energy x
    0 < gap ∧ Low (-2 * N) gap

end Trio
end WF

namespace Book

open WF

variable [Request] [Design] [Forecast] (b : Book) (s : Stage)

def trio (i : b.Wave) : Trio :=
  ⟨(b.lab s i).q, b.pitch s i, (b.voice i).level⟩

/-- The geometry needed in the catalog for angular suppression. -/
structure ReserveWF : Prop where
  small (i : b.Wave) (r : b.weight i ≠ .resHi) (t : b.team i ≠ .tanner) :
    Price 0 (b.voice i).level
  high (i : b.Wave) (big : b.weight i = .resHi ∨ b.team i = .tanner) :
    ExactPrice (-s.bandN) (b.voice i).level
  pair (i j : b.Wave) (hi : b.weight i = .resHi) (hj : b.weight j = .resHi)
      (near : Price 0 (b.pitch s i - b.pitch s j)) :
    Trio.Close s.bandN (b.trio s i) (b.trio s j) ∨
    Trio.Nest s.toPlane s.bandN (b.trio s i) (b.trio s j) ∨
    Trio.Nest s.toPlane s.bandN (b.trio s j) (b.trio s i)

/-- A balanced word on one side, with few high leaves. -/
def Exposure (e : Ink b.Wave) : Prop :=
  e.card ≤ s.shelves ∧ e.word = 0 ∧
    ((∀ i ∈ e, b.side i.2 = -1) ∧
      e.countP (fun i => b.weight i.2 = .resHi) ≤ 4 ∨
     (∀ i ∈ e, b.side i.2 = 1) ∧
      e.countP (fun i => b.team i.2 = .tanner) ≤ 2)

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
