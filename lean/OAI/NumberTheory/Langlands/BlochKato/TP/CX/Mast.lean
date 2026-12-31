module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Standard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fanout

/-!
# Catalyst interface
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point}
variable {U P X : Hull E I K} {D ι : Type} [Fintype ι]

/-- Access to a family of star-shaped slots by winding generators.

Width budget in 'gen' is a deliberate fixed power with margin; can vary
via Angle.mono. -/
structure Mast (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (m : Dock U P X) (rp : Roll P.F (D × ι)) (rx : Roll X.F (D × ι)) : Prop where
  connect {x y s J d} :
    x ≠ y → Fanout p x y s J → Angle p x y 1 s d →
    (standard p S π m rp rx x y).Connect J d 2
  ports {x y s J d} :
    x ≠ y → Fanout p x y s J → Angle p x y 1 s d →
    (standard p S π m rp rx x y).Ports J d 2
  gen {x y s J d A} :
    x ≠ y → Fanout p x y s J → Angle p x y (HB.natScale^20) s d →
    Sample p.P A →
    (standard p S π m rp rx x y).Epic A J d 2

end OAI.NumberTheory.Langlands.BlochKato.TP.CX

