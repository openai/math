module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SiteSum

/-!
# Angular moments for synthesis

Reflecting proof; see `ADS`, section on the moments to be prescribed (`isynth`).

The vector here uses real sine and cosine tests. For the cotangent entry
we sum over all sites as for the other entries: the primary sits at zero,
where we assign zero to the test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Collection of angular moments used to prescribe the through field
and one impact derivative.

Entries are indexed by integers in [-cap, cap+1].
0 .. cap: cosine tests (with through time multiplied by 2k)
-1 .. -cap: sine tests (positive frequencies → 2|k| as well)
cap+1: cotangent test.
The other entries are set to zero.
-/
abbrev MomentVec [Zoom] := K → KS2 → K

namespace MomentVec
variable [Zoom]

def cap : K := K.floor (mon (-3))

def Allowed (k : K) : Prop := IntK k ∧ -cap ≤ k ∧ k ≤ cap + 1

open Classical in
def weight (k q : K) : K :=
  if ¬ Allowed k then 0
  else if k = cap + 1 then K.cos (-q) / K.sin (-q)
  else if k < 0 then K.sin (2 * -k * q)
  else K.cos (2 * k * q)

/-- Trigonometric part: set the cotangent entry to zero. -/
def trig (m : MomentVec) : MomentVec :=
  fun k => if k = cap + 1 then 0 else m k

def NoCot (m : MomentVec) : Prop := m (cap + 1) = 0

def Axial (m : MomentVec) : Prop := ∀ k, KS2.Axial (m k)

structure OK (r : ℝ) (m : MomentVec) : Prop where
  supp (k : K) : ¬ Allowed k → m k = 0
  evenZ (k : K) : EvenZ0 r (m k)
  lifts : LiftsOn (fun p : K × KS2 => m p.1 p.2) {p | IntK p.1}

theorem OK.mono {m : MomentVec} {r s : ℝ} (h : OK r m) (hrs : r ≤ s) : OK s m :=
  { h with evenZ := fun k => (h.evenZ k).weaken hrs }

end MomentVec

variable [Request] [Design] [Block]

/-- Independent prescriptions for common field `W`, coefficient `g` of
the sin(2q) command, and through impact potential `h` at the primary from
distant waves. Here we work with nonconstant even modes only. -/
class Wish [Loom] where
  target (W g h : KS2 → K) : MomentVec

variable [Loom]

def MomentVec.sample (q : Site → K) (ρ : Site → KS2 → K) : MomentVec :=
  fun k x =>
    (∫ᶻ i, weight k (q i) * (ρ i x - integralZ kProb2 (ρ i)) ∂siteZ) / Loom.N

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
