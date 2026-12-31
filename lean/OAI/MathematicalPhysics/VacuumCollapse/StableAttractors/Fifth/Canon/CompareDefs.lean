module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex

/-!
# Post-superposition comparison: definitions

In `Compare` (see proof guide there), compare at an infinitesimal chart
change. The two backgrounds:
* actual: `b` with variation `δ`, also tracked by an arc of actual
  calculations with retarded waves on it;
* canonical: same `b` with variation `c.trim b δ`, so with metric
  variation repositioned by the chart.

Here `forcing g` is conormal synthesis for a `Front` g. `Tracks` says
we reproduce the actual force through variation with designated groups of
channels of a certificate density `S`, up to negligible errors (`Negl`).
`Backs` gives certification *before* synthesis, plus reproduction of all
channels after.

Take reset variations (subtract `t.reset` times nominal wave/force);
for the constraint output, the estimate holds even without reset.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

set_option autoImplicit false

open ER Wave Ret
open Ep (K)

variable [Epoch]

/-- Wave coefficient variation, computed on a tiny linear arc. -/
def Base.dp [Cur] (b δ : Base) : LinearEq IdS :=
  let k := K.val ^ (10 : ℝ)
  k • K.pcoeff .arc (fun t => (Base.ofPack (b.pack + (t / k) • δ.pack)).p) 1

/-- Retarded solution and acceleration right hand side along an arc of actual
calculations. -/
structure Track where
  env : ℝ → Base
  u : ℝ → WaveField IdS
  source : ℝ → WaveField IdS
  /-- Factor multiplying the linear Taylor coefficient to read a variation. -/
  gain : ℝ
  /-- Complete scalar reset (four times a chosen real bias). -/
  reset : ℝ

namespace Track

def du [Cur] (t : Track) : WaveField IdS :=
  t.gain • K.pcoeff .arc t.u 1 - t.reset • t.u 0

def dSource [Cur] (t : Track) : WaveField IdS :=
  t.gain • K.pcoeff .arc t.source 1 - t.reset • t.source 0

def constraint (t : Track) (r : ℝ) : X 4 → Four ℂ :=
  (t.env r).frozen.linCℂ (t.env r).g (t.u r)

/-- Unreduced variation. -/
def dConstraint [Cur] (t : Track) : X 4 → Four ℂ :=
  t.gain • K.pcoeff .arc t.constraint 1

/-- Regularity, arc plot, nominal and variation match (base fields),
and retarded solve along the arc. No plot hypothesis for the source. -/
structure Ok (e : ℝ) (t : ℋ Track) (b δ : ℋ Base) : Prop where
  regular (r : ℋ ℝ) (hr : K.Bd 0 r) : Base.Regular (t.env r)
  close (r : ℋ ℝ) (hr : K.Bd 0 r) (x : ℋ (X 4)) (hx : World x) :
    K.Bd (-0.1) ((t.env r).g x - b.g x)
  arc (x : ℋ (X 4)) (hx : World x) :
    K.Plot .arc (fun r => (t.env r).pack x)
  base (x : ℋ (X 4)) (hx : World x) :
    K.Negl ((t.env 0).pack x - b.pack x)
  base_var (x : ℋ (X 4)) (hx : World x) :
    K.Negl (t.gain • K.pcoeff .arc (fun r => (t.env r).pack x) 1 - δ.pack x)
  sol (r : ℋ ℝ) (hr : K.Bd 0 r) :
    Sol e (t.env r).p (t.source r) (t.u r)
  cost (r : ℋ ℝ) (hr : K.Bd 0 r) (x : ℋ (X 4)) (hx : Slab x) :
    K.Bd 200000 (t.source r x)
  u_arc (x : ℋ (X 4)) (hx : Slab x) :
    K.Plot .arc (fun r => t.u r x)
  gain : K.Bd 1000 t.gain
  reset : K.Bd 1000 t.reset

end Track

abbrev Plate := WaveDensity Ink

def column (S : Plate) (j : IdS → Ink) : WaveDensity IdS :=
  fun x i => S x (j i)

/-- Hyperfinite mesh of certified sources reproducing the oscillatory
integral of the certificate density on the slab. -/
structure Backs (b δ : ℋ Base) (c : ℋ GFix) (g : ℋ Front) (S : ℋ Plate)
    {ι : Type} (mesh : ℋ (Finset ι))
    (w : ℋ (ι → ℂ)) (s : ℋ (ι → WaveField Ink)) : Prop where
  card : K.Bd 100000 (mesh.card : ℋ ℝ)
  weight (i : ℋ ι) (hi : Ev (i ∈ mesh)) : K.Bd 100000 (w i)
  cert (i : ℋ ι) (hi : Ev (i ∈ mesh)) : Certified b δ c (s i)
  synth (x : ℋ (X 4)) (hx : Slab x) :
    K.Negl ((∑ i ∈ mesh, w i • s i x) - forcing g S x)

/-- Match of density to actual right hand side through variation. -/
structure Tracks (g : ℋ Front) (S : ℋ Plate) (t : ℋ Track) : Prop where
  source (x : ℋ (X 4)) (hx : Slab x) :
    K.Negl (t.source 0 x - forcing g (column S Ink.F) x)
  dSource (x : ℋ (X 4)) (hx : Slab x) :
    K.Negl (t.dSource x - forcing g (column S Ink.dF) x)

/-- Result of chart comparison: both retarded solves (so that `Ret` outgoing
estimates apply), small actual constraint and its variation on `Out`,
and agreement after chart law modulo Lie wave and small error there.
`u` = canonical (reset) variation; `V` = gauge vector. -/
structure Compared (e d : ℝ) (b δ : ℋ Base) (c : ℋ GFix) (g : ℋ Front)
    (S : ℋ Plate) (t : ℋ Track)
    (u : ℋ (WaveField IdS)) (V : ℋ (WaveField (Fin 4))) : Prop where
  nominal : Sol e b.p (forcing g (column S Ink.F)) (t.u 0)
  variation : Sol e b.p
    (varSource (b.dp (c.trim b δ)) g (column S Ink.new) (t.u 0)) u
  constraint (x : ℋ (X 4)) (hx : Out x) :
    K.Bd (-1.95 * Ep.b) (t.constraint 0 x)
  dConstraint (x : ℋ (X 4)) (hx : Out x) :
    K.Bd (-0.07 * Ep.b) (t.dConstraint x)
  wkb (x : ℋ (X 4)) (hx : Out x) :
    K.Sym d 300000 (demod g V) x
  comparison (x : ℋ (X 4)) (hx : Out x) :
    K.Bd (-0.07 * Ep.b)
      (u x - (t.du x + c.actC b δ (t.u 0) x + b.frozen.Jℂ b.g V x))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
