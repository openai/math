module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post

/-!
# Canonical structure used in controlling string length

On a fixed reference, pressure differential and area have vanishing
speed derivative and the horizontal equations are exact. In these
equations the moving part of area omits a static taper; we'll have
flatness of the taper on a sufficiently large region to get the
canonical structure regardless — see [KelvinIdentityOnFoldedSheet.lean](SheetCirculation/KelvinIdentityOnFoldedSheet.lean).

-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

open scoped FastPack


open Ride Packet

/-- Extra regularity for the Kelvin calculation. -/
structure Wake.Reference.Canonical (r : Wake.Reference) : Prop extends r.Good where
  Yrate : Qpkt.YRate r.kit.Y₀
  dYrate : Qpkt.YRate r.kit.dY
  short : Short r.kit.dY
  flat : ZeroOnZ {z | ‖z‖ ≤ ‖emissionTimescale‖} (Packet.dz r.kit.Y₀)

namespace SheetCirculation

variable [Challenge] [SceneRule]

/-- The release is within the wake class of a single canonical reference. -/
def Certified (b : Block) (i : Strip) (f : Post → Duo Motion) : Prop :=
  ∃ r : Wake.Reference, r.Canonical ∧
    ∀ p ∈ Post.box b i, Wake.Carried .wide r (f p .wet)

class Anchored [Spool] : Prop where
  cert {b i} : track b i = .compact → Certified b i (Spool.solve b i)

end SheetCirculation
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
