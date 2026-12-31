module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage

/-!
# Beat indices

`Beat` is an index for the coarse tones in the ADS junction. It has a
discrete representation. We use valuation bounds (`Stage.Allows`) for
spectral support. In the digit argument we increase the exponent of the
tone range at each step (a slight simplification of ADS).

The index pair is ordered fast then slow. `Stage.sound` gives the frequency.
If the slow frequency is zero, we use only beats with second index zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

abbrev Beat := Zed × Zed

namespace Beat

def pair (i : Beat) : Tone := (i.1.val, i.2.val)

@[simp] theorem pair_fst (i : Beat) : i.pair.1 = i.1.val := rfl
@[simp] theorem pair_snd (i : Beat) : i.pair.2 = i.2.val := rfl
@[simp] theorem pair_zero : pair 0 = 0 := rfl
@[simp] theorem pair_add (i j : Beat) : pair (i + j) = pair i + pair j := rfl
@[simp] theorem pair_neg (i : Beat) : pair (-i) = -pair i := rfl
@[simp] theorem pair_sub (i j : Beat) : pair (i - j) = pair i - pair j := rfl

/-- Nonnegative for lexicographic order. -/
def Up (i : Beat) : Prop := 0 < i.1 ∨ (i.1 = 0 ∧ 0 ≤ i.2)

/-- The box of index pairs with both coordinates in `Zed.set b`. -/
def box (b : Zed) : Set Beat := b.set ×ˢ b.set

@[simp] theorem mem_box {b : Zed} {i : Beat} :
    i ∈ box b ↔ |i.1| ≤ b ∧ |i.2| ≤ b := .rfl

/-- Summation in a box. -/
def count (b : Zed) : MeasureZ Beat :=
  (tabZ (b.set × b.set)).map (box b) (fun p => (p.1, p.2)) fun p _ => ⟨p.1.property, p.2.property⟩

@[simp] theorem set_count (b : Zed) : (count b).set = box b := rfl

end Beat

namespace Stage

variable [Request] [Design] [Forecast] (s : Stage)

abbrev fullWidth := s.fy (30 * s.b')

abbrev sound (i : Beat) : K := s.tone i.pair

def Allows (w : ℝ) (i : Beat) : Prop :=
  (s.slow = 0 → i.2 = 0) ∧ Price (-w) i.pair

def topBeat : Zed := Zed.floor (mon (s.fy (-35 * s.b')))

def beats : MeasureZ Beat := Beat.count s.topBeat

@[simp] theorem set_beats : s.beats.set = Beat.box s.topBeat := rfl

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
