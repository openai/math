module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

/-!
# Tail energy and tightness

`SLaw.tail` is the nonnegative extended integral of calls and puts
outside a central range. `SLaw.UI2` means uniform control of masses
and of these tail integrals, i.e. square-uniform integrability.

Also notation for puts of degrees (`Deg.H` are calls).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

namespace SLaw

def tail (a : SLaw) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi r, ENNReal.ofReal (a.call t + a.put (-t))

def tailReal (a : SLaw) (r : ℝ) : ℝ :=
  ∫ t in Ioi r, a.call t + a.put (-t)

def UI2 {ι : Type*} (a : ι → SLaw) (l : Filter ι) : Prop :=
  (∃ C, ∀ᶠ i in l, (a i).mass ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ r ≥ 0, ∀ᶠ i in l, (a i).tail r ≤ ENNReal.ofReal ε

end SLaw

namespace Deg

def put {L : Type*} [Top L] [Len L] (d : Deg L ℝ) (t : ℝ) : ℝ :=
  d.H t - d.score t ⊤

/-- Square-uniform integrability of slope laws, for use e.g. under
`Full` or `EFin` on a large set. -/
def ETight {ι : Type*} {L : ι → Type*} [∀ i, Len (L i)] (l : Filter ι)
    (d : ∀ i, Deg (L i) ℝ) : Prop :=
  SLaw.UI2 (fun i => (d i).slope) l

end Deg

end OAI.NumberTheory.BSD.RADCOM
