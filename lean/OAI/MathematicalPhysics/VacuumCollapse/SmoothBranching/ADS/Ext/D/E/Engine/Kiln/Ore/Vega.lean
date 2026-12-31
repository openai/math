module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin

/-!
# Single-transaction title for the optical pole
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Place Aurora

/-!
For a coherent moon transaction (squarefree coefficients of one
focused sample). Alongside metric monochromaticity and bare vacuum
equations, record the proper-subset optical conditions used in the
doubled-pole calculation.
-/

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
  {b : Book} (o : Office b) (e : Age) (p : Sample b.page Part) (k : Part → Stem o.a)

namespace Vega

/-- All indicated keys have their active slot and hit. -/
def Hits (I : Finset Part) (d : SeatPoint) : Prop :=
  ∀ i ∈ I,
    (e.showing o.toJar).Active d (k i).c (k i).job ∧
    (e.program o.a).Hit (k i).c (k i).job (o.here (k i).c d) (k i).r

/-- Seat of a Hamiltonian profile at fixed momentum. -/
def beam {m : Menu} (f : Air → OP (Fin (G.dim m))) (q : K4) : Tray m :=
  seat (fun z => f z.1 (z.2.1, z.2.2, q))

def Speck (I : Finset Part) (f : Air → OP (Fin (G.dim b.page))) : Prop :=
  ∀ ⦃d : SeatPoint⦄ ⦃q l⦄, (d.2.2, q) ∈ o.oracle.Ω → CartInt l → beam f q d l ≠ 0 →
    l = ∑ i ∈ I, (k i).word ∧ Hits o e k I d

end Vega

/-- Certificate from a focused batch. In addition to the general
graded profile and optical equation conditions, records the vanishings
and slot tests particular to such a batch. Used for pole and locality. -/
structure Vega : Prop where
  graded (I) : (o.hearth e).Graded (o.rig.furnace p.t) (p.grit o.rig I)
  gleam (I a) :
    Butterfly.Gleam o.oracle.Ω ((o.rig.furnace p.t).dev a) (p.grit o.rig) I a
  vanishes {I : Finset Part} : I.Nonempty → I ≠ Finset.univ →
    ∀ ℓ a, Set.EqOn ((p.grit o.rig I).V ℓ a) 0 o.oracle.Ω
  optics {I : Finset Part} : I.Nonempty → I ≠ Finset.univ →
    Vega.Speck o e k I (p.grit o.rig I).H ∧ ∀ ℓ, Vega.Speck o e k I ((p.grit o.rig I).G ℓ)
  metric {I : Finset Part} : I.Nonempty → I ≠ Finset.univ → ∀ ⦃d l⦄,
    CartInt l → Packet.seats (p.grit o.rig I).y d l ≠ 0 → Vega.Hits o e k I d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore
