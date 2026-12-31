module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Deflected
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Shift

/-!
# Resonance test in scaled edge geometry
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale

variable {D R : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {L : Dust F} {cuts : Set D} {g w v : D}

def Resonant (h : L.OK) {m : HZ} (hm : Den m) (hg : g ≤ v) (hw : w ≤ v)
    (z : L.X.slot cuts v) : Prop :=
  Deflected hg hw (((h.shift_goes hm).map cuts v).f z)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
