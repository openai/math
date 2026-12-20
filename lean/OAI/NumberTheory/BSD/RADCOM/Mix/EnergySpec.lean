module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
public import OAI.NumberTheory.BSD.RADCOM.Mix.Energy
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

/-!
# Rank and semistability for mixed objects

`M.Energy` records expected ranks and semistable slopes for all frames.
`Mix.EnergyService` will reduce this to pure marker and pure auxiliary
frames (`M.MarkerEnergy`, `M.AuxEnergy`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- Marker normalization. -/
structure MarkerEnergy : Prop where
  rank {b Q} : Frame.OK b Q → b.slots = ∅ →
    W.r (M.obj b Q) = (Q.restr b.mark).det
  neutral {b Q} : Frame.OK b Q → b.slots = ∅ →
    W.Neutral (M.obj b Q)

/-- Auxiliary normalization. -/
structure AuxEnergy : Prop where
  rank {b Q} : Frame.OK b Q → b.mark = ∅ →
    W.r (M.obj b Q) = 1
  semi {b Q} : Frame.OK b Q → b.mark = ∅ →
    W.Semi (M.obj b Q) ⟪Q, b.gram⟫

/-- Mixed normalization. -/
class Energy : Prop where
  rank {b Q} : Frame.OK b Q → W.r (M.obj b Q) = (Q.restr b.mark).det
  semi {b Q} : Frame.OK b Q → W.Semi (M.obj b Q) (b.energy Q)

lemma rank [M.Energy] {b Q} (h : Frame.OK b Q) :
    W.r (M.obj b Q) = (Q.restr b.mark).det :=
  Energy.rank h

lemma semi [M.Energy] {b Q} (h : Frame.OK b Q) :
    W.Semi (M.obj b Q) (b.energy Q) :=
  Energy.semi h

class EnergyService : Prop where
  build {T : Tower} {W : Coh} {a : ℕ} [T.Laws]
    [W.Strict] [W.Metric] [W.TensorCompat] (M : Mix T W a) [M.Laws] :
    M.MarkerEnergy → M.AuxEnergy → M.Energy

end OAI.NumberTheory.BSD.RADCOM.Mix
