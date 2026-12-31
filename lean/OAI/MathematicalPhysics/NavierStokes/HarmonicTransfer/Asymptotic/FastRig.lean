module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Convenience lemmas for rigidity of packet expressions

As `RigOn.cmap`, `RigOn.add` etc.; specialized to packets for elaboration speed.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.Asymptotic

open HarmonicTransfer
open scoped FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {b : Tile X} {c : Tile Y}

theorem Disc.pmap {f : 𝓡 → Packet b} (hf : Disc f) (L : Packet b →L[𝓒] Packet c) :
    Disc (fun z => L (f z)) := hf.cmap L

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {s : Set E} {f : E → Packet b}

theorem RigOn.pmap (hf : RigOn f s) (L : Packet b →L[𝓒] Packet c) :
    RigOn (fun z => L (f z)) s := fun _ hp hu => Disc.pmap (hf hp hu) L

variable {g : E → Packet b}

theorem RigOn.pneg (hf : RigOn f s) :
    RigOn (fun z => -f z) s := fun _ hp hu => (hf hp hu).neg

theorem RigOn.padd (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun z => f z + g z) s := fun _ hp hu => (hf hp hu).add (hg hp hu)

theorem RigOn.psub (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun z => f z - g z) s := fun _ hp hu => (hf hp hu).sub (hg hp hu)

theorem RigOn.pmul (hf : RigOn f s) (hg : RigOn g s) :
    RigOn (fun z => f z * g z) s := fun _ hp hu => (hf hp hu).mul (hg hp hu)

end HarmonicTransfer.Asymptotic

end

end OAI.MathematicalPhysics.NavierStokes
