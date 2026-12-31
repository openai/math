module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Transit
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadingJetsThroughBore
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential

/-!
# Bore velocity of a flat-cylinder flux
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open scoped FastPack
variable [Scale]

variable [ExRad]

abbrev board (τ : Tile 𝓡) := τ.prod (PhysicalExtension.cartTile .inner)
abbrev VecPkt (τ : Tile 𝓡) := Fin 3 → Packet (board τ)

variable {τ : Tile 𝓡}

/-- One label of the vector packet. -/
def strand (v : VecPkt τ) (i : Label) (p : BX) : CV := fun j => v j i p

/-- Summed physical velocity (real for real packets). -/
def combine (v : VecPkt τ) (p : BX) : CV := fun j => Pack.total (v j) p

def combR (v : VecPkt τ) (p : BX) : AsymptoticVector3 := fun j => cre (combine v p j)

/-- Linear bulk velocity operator for bore transit estimates.
See also `PhysicalExtension.Operator` for the underlying label-by-label operations.

* The flat-cylinder flux input uses the reduction convention, i.e.,
  in high labels of angular mode zero, it is scaled by the carrier
  wavenumber scale times the actual axial primitive.
* No uniform axial background term, no scaling of time.
-/
class Platform where
  Vel {τ : Tile 𝓡} : Packet (τ.prod zTile) →L[𝓒] VecPkt τ

export Platform (Vel)

variable [Platform]

/-- Slow-time velocity of a flat flux on the short slab,
with the uniform axial background velocity included. -/
def raw (g : Skt) (p : BX) : AsymptoticVector3 :=
  emissionTimescale • combR (Vel g) (emissionTimescale * p.1, p.2) +
    (emissionTimescale * U) • asymptoticUnitVec 2

open PhysicalExtension

/-- Interface to shape, jet reading, and local comparison in physical space. -/
class PlatformLaw [Operator] [Meters] : Prop where
  strand_vel {τ : Tile 𝓡} (g : Packet (τ.prod zTile)) (i : Label) (p : BX) :
    strand (Vel g) i p = fun j => bulkSpeed (Label.m i) j ((Packet.relax g) i) p

  vel_star {τ : Tile 𝓡} (g : Packet (τ.prod zTile)) :
    Vel (star g) = star (Vel g)

  read_combine {w : Width} {g : Skt} (hg : Packet.Macro w g) {t : 𝓡} (ht : t ∈ timeTile.dom)
      {d} (l : ObsKey d) :
    observe d (fun x => combine (Vel g) (t, x)) 0 l = readProbe l g t

  local_sub {τ υ : Tile 𝓡} {g : Packet (τ.prod zTile)} {h : Packet (υ.prod zTile)}
      {s t : 𝓡} (hs : s ∈ τ.dom) (ht : t ∈ υ.dom) {x} (hx : x ∈ (cartTile .inner).dom)
      {M : ℝ} (bound : ∀ i z, ‖z - x 2‖ ≤ 1 → ‖g i (s, z) - h i (t, z)‖ ≤ M) :
    JetBound {v | ‖v‖ ≤ depth}
      (fun y => combine (Vel g) (s, y) - combine (Vel h) (t, y)) x
      (Real.exp 1 * M)

  raw_harm {g : Skt} {s x} : (s, x) ∈ region → clap univ (fun y => raw g (s, y)) x = 0
  raw_jet {g : Skt} : ‖g‖ ≤ ‖emissionTimescale‖ → ∀ {s x}, (s, x) ∈ region →
    JetBound {h | ‖h‖ ≤ depth} (fun y => raw g (s, y)) x (Real.exp 4)

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
