module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadingJetsThroughBore
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotentialDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tiles
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Eval

/-!
# Extending the potential flows to physical space

This is the bulk version of the vacuum operators of Paper II. Besides the
wall data we accept a pressure trace (`pr`) consistent with the reduced
pressure computed by the wall operator, and an initial potential trace
(`ai`) likewise consistent. This determines the gauge; the packet-level
bounds on these inputs mean we don't have to integrate a gradient over
long distances to obtain a bounded scalar potential, even in the bore.

See Final (`extension`, mapping `Input` to `Output`).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Set Function Analysis.AsymptoticField Packet
open scoped FastPack

set_option autoImplicit false

variable [Scale]

/-- Background velocity, in the axial direction. -/
def breeze : AsymptoticVector3 := U • asymptoticUnitVec 2

abbrev Potential := 𝓡 → AsymptoticVector3 → 𝓡

def Potential.vel (φ : Potential) (t : 𝓡) (x : AsymptoticVector3) :=
  breeze + cgrad univ (φ t) x

/-- Physical Bernoulli equation (`A7:bernoulli` with squared speeds collected). -/
def Bernoulli (φ : Potential) (t : 𝓡) (x : AsymptoticVector3) (p : 𝓡) : Prop :=
  p - U ^ 2 / 2 + dotProduct (φ.vel t x) (φ.vel t x) / 2 + dirDerivWithin univ 1 (φ · x) t = 0

/-- Graph coordinates: time, axial, angular. -/
abbrev WallPoint := (𝓡 × 𝓡) × 𝓡

def evalReal (f : Skt) (q : WallPoint) :=
  cre (eval q.1 q.2 f)

def edge (y : Skt) (q : WallPoint) :=
  polar q.1.2 q.2 (evalReal y q)

/-- Physical harmonic extension to the full Cartesian tile of a side. -/
structure HarmonicOnSide [ExRad] (s : Side) (φ : Potential) : Prop where
  reg : RegularOn (uncurry φ) (timeTile.dom ×ˢ (cartTile s).dom)
  jet {t x} : t ∈ timeTile.dom → x ∈ (cartTile s).dom →
    JetBound (timeTile.prod (cartTile s)).cap (uncurry φ) (t, x) (Real.exp 1e36)
  harmonic {t x} : t ∈ timeTile.dom → x ∈ (cartTile s).dom → clap univ (φ t) x = 0

variable [Vacuum]

/-- Wall height (area coordinate) and flux primitive, pressure and initial potential.
Reduced compatibility conditions are enough. -/
structure Input (s : Side) (y f pr ai : Skt) : Prop where
  valid : ExteriorPotential.Valid y
  real_y : star y = y
  real_f : star f = f
  macro_y : Macro .wide y
  macro_f : Macro .wide f
  norm_f : ‖f‖ ≤ 1
  norm_pr : ‖pr‖ ≤ Real.exp 1e35
  norm_ai : ‖ai‖ ≤ Real.exp 1e15
  kinematic : red f = dt y + (U : 𝓒) • dz y
  pressure : red pr = ExteriorPotential.pressure s y f
  initial (i : Label) (z : 𝓡) :
    red ai i (Time.start, z) = ExteriorPotential.pot s y f i (Time.start, z)

variable [ExRad] [Meters]

/-- Conclusion for extending the potential. At the graph:
vacuum velocity has the correct graph-normal component (the velocity
is a possible rate on the moving edge); Bernoulli and launch potential
match the inputs. Also read out the observables at center. -/
structure Output (s : Side) (y f pr ai : Skt) (φ : Potential) : Prop
    extends HarmonicOnSide s φ where
  width (q) : ‖evalReal y q - 1 / 2‖ ≤ depth
  wall {q : WallPoint} : q.1.1 ∈ timeTile.dom →
    (∃ z a, HasRegularDerivAlongAt q ((1, z), a) (edge y) (φ.vel q.1.1 (edge y q))) ∧
      Bernoulli φ q.1.1 (edge y q) (evalReal pr q)
  initial (z a : 𝓡) :
    φ Time.start (edge y ((Time.start, z), a)) = evalReal ai ((Time.start, z), a)
  read_bore (hs : s = .inner) {t : 𝓡} (ht : t ∈ timeTile.dom) {d : ℕ} (l : ObsKey d) :
    observe d (φ.vel t) 0 l = cre (readProbe l (ExteriorPotential.cvt .inner y f) t) +
      (if l.i = 2 ∧ l.k = 0 then U else 0)

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
