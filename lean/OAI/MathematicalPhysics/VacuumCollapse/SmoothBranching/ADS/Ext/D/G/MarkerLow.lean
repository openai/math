module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIPost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage

/-!
# Transition waves: grouping the markers

Packet recipes using all the *initial leaves* (prescribed vertices with
unit program). Each positive leaf is enclosed with its conjugate. The
two versions are:

* `Issue.seat`: one packet among the long chords; for ordinary exterior
  use, where the color packets are paid separately;
* `Issue.parade`: all chords, including shorter auxiliary ones, and
  starting closer to the quiet region; used inside the annular construction.

One may displace the launch in time/rotation (in Cartesian units).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Lyre Head
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] {m : Menu}

namespace Leaf

/-- In particular omit the reserved vertex in each transaction. -/
def initial (l : Leaf m) : Prop :=
  l.Valid ∧ (solo l.pool || !l.gold)

open Classical in
def batch (h : Hue m) : Finset (Leaf m) :=
  Finset.univ.filter fun l => l.hue = h ∧ l.initial

open Classical in
theorem mem_batch {l : Leaf m} {h : Hue m} : l ∈ batch h ↔ l.hue = h ∧ l.initial :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

end Leaf

variable [Zoom]

namespace Yard

variable [E.Size] {ρ : Type}

/-- One color packet, as a field also in the yard variables. -/
def bell (y : Yard m ρ) (P : Post m K) (a : K) (h : Hue m) :
    Mode m K × (ρ → K) × K4 → KM :=
  ∑ l ∈ Leaf.batch h, (a : KC) • (y.seed P l 1 + fun z => (y.seed P l 1 z).map conj)

theorem bell_apply (y : Yard m ρ) (P : Post m K) (a : K) (h : Hue m) (z) :
    y.bell P a h z = ∑ l ∈ Leaf.batch h,
      let v := y.seed P l 1 z
      (a : KC) • (v + v.map conj) := by
  simp only [bell, Finset.sum_apply, Pi.smul_apply, Pi.add_apply]

end Yard

namespace Issue
variable (i : Issue)

abbrev post : Post i.menu K := ⟨i.cotton⟩

/-- Launch displacement, in pocket units. -/
abbrev drift (t z : K) : K × K :=
  (t / i.ann.red / i.ann.pocketUnit, z * 3 / i.ann.pocketUnit)

/-- The common marker amplitude. -/
abbrev parity : K := mon (i.y.f * Spice.leaf i.menu)

/-- A dummy yard. Only skin and wind matter. -/
abbrev depart (s : Skin m) (d : K × K) : Yard m Unit where
  skin := s
  poses := ∅
  wind _ := d
  limit := 0
  mask := 0

variable [Flute] [E.Size]

def pile (e : Option EChi) (t z : K) (h : Hue i.menu) : MP (Fin (dim i.menu)) :=
  fun u => (depart (i.skin e) (i.drift t z)).bell i.post i.parity h (u.1,0,u.2)

/-- One packet of the long-band construction. -/
def seat (t z : K) (j : Seat) : MP (Fin (dim i.menu)) :=
  i.pile none t z (toLex (0, j))

/-- Initial packets across all bands. -/
def parade (e : EChi) (t z : K) : MP (Fin (dim i.menu)) :=
  ∑ h, i.pile (some e) t z h

variable {ρ : Type} {e : Option EChi} {t z : K}

theorem pile_apply (y : Yard i.menu ρ) (σ : ρ → K)
    (hs : y.skin = i.skin e) (hw : y.wind σ = i.drift t z) (h : Hue i.menu) (u) :
    i.pile e t z h u = y.bell i.post i.parity h (u.1,σ,u.2) := by
  rw [pile, Yard.bell_apply, Yard.bell_apply, ← hs, ← hw]
  rfl

end Issue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
