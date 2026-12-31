module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSignals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Tones
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Driver

/-!
# Light at the writing gates

Cr and replay (Ck9). There really are waveforms sent all the way from
the tape through logic gates to the writing gates. For the analysis
of the writing emission we can view them at this last stop as very
pure carriers, with fairly slow modulations. The resulting quartic
has a lot of terms. Only the ones with common carriers, collected in
the `bill`, can need any accounting. And that bill can be settled one
page at a time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param Cal Code Low Stab

/-- Pure leaves for write emissions (conjugations already built in).
Arguments are source stack and lane, low variation; then

* destination page and harmonic, for the first slot;
* slot number and harmonic, for the rest.

Normalized without the amplitude factors (see `castLight`). -/
class Glow where
  first : Hy (ℤ → Lane → Fld → ℤ → Harm → CFld)
  rest : Hy (ℤ → Lane → Fld → Fin 4 → Harm → CFld)

/-- Local field absorbing the bill, up to the sent pulse. -/
class Erase where
  slab : Hy (ℤ → Lane → Fld → ℤ → Fld)

export Glow (first rest)
export Erase (slab)

/-- The input slots, given each slot's harmonic. -/
def leaf [Glow] : Hy (ℤ → Lane → Fld → ℤ → (Fin 4 → Harm) → Terms) :=
  fun k l n p j i =>
    if i = 0 then first k l n p (j i)
    else rest k l n i (j i)

variable [Device] [WriterMap]

section
variable [Bench] [Stock] [Annual] [Colors]

def jobRed : Hy (ℤ → Lane → RedFuse) :=
  fun k l => Colors.red (ticket (cal.labelStack k)) (jobGate k l) (cal.write k)

def jobCanvas : Hy (ℤ → Lane → Quad.Canvas) :=
  fun k l => Quad.canvas (ticket (cal.labelStack k)) (jobGate k l) (cal.write k)

end

variable [Ribbons]

def gateMark : Hy (ℤ → Lane → V 4) :=
  fun k l => Ribbons.mark (jobGate k l) (cal.write k)

def gateTime : Hy (ℤ → Lane → ℝ) :=
  fun k l => gateMark k l 0

variable [Playback]

/-- Longitudinal scale of a page at this job. -/
def K : Hy (ℤ → Lane → ℤ → ℝ) :=
  fun k l p => Bridge.pageK k p (gateTime k l)

/-- Total amplitude factor of an emission term. -/
def inkScale : Hy (ℤ → Lane → ℤ → ℝ) :=
  fun k l p => K k l p ^ (-(rates (cal.labelStack k)).m) * darkScale k l * h k

/-- Amplitude factor of the first leaf. -/
def coat : Hy (ℤ → Lane → ℤ → ℝ) :=
  fun k l p => inkScale k l p / h k ^ (4 * aW + 12)

variable [Glow]

/-- What arrives: the pure light, including amplitudes. Still need the
common normalization factor `h^aW` on each slot in forming emissions. -/
def castLight : Hy (ℤ → Lane → Fld → Terms) :=
  fun k l n i =>
    if i = 0 then
      ∑ p ∈ pages (dest k), coat k l p • (∑ j ∈ harmonics k, first k l n p j)
    else
      h k ^ 4 • (∑ j ∈ harmonics k, rest k l n i j)

/-- Accounted terms: only common harmonics; all amplitudes outside. -/
def bill [Quartic] : Hy (ℤ → Lane → Fld → ℤ → Fld) :=
  fun k l n p =>
    inkScale k l p • twiceReal (∑ j ∈ harmonics k, qRoot n (leaf k l n p (fun _ => j)))

attribute [irreducible] castLight bill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
