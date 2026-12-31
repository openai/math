module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRTorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionAsCLM

/-!
# Compressed return operator

Level s stays in the type. Choose actual torus Fourier states for both boundary
conditions and work on the same space, with projection (`cut`). Although any good
choice of projection onto representatives would do, we want the **same**
projection across levels. The return operator (`mono`) is projected on
both sides. For well-definedness see FIR.Cylinder.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology

variable {ι : Type} [Fintype ι]

def cylCover (D : Set (X 3)) : ConeCover 3 :=
  letI : Nonempty (ConeCover 3) := ⟨grid ∅ 0⟩
  Classical.epsilon fun c => c.Valid D

/-- Domain projection with fixed valid cone cover. -/
def Boundary.cut (bc : Boundary) (D : Set (X 3)) : State ι → State ι :=
  bc.proj (cylCover D) D

abbrev SeamOp (ι : Type) [Fintype ι] (s : ℝ) :=
  (Y ι).Space s →L[ℂ] (Y ι).Space s

/-- Package as a bounded operator (if possible). -/
def asOp (s : ℝ) (f : State ι → State ι) : SeamOp ι s :=
  (Y ι).asCLM s (Y ι) s f

def Boundary.cutOp (bc : Boundary) (ι : Type) [Fintype ι] (s : ℝ) (D : Set (X 3)) :
    SeamOp ι s :=
  asOp s (bc.cut D)

namespace LinearBlock

def compressed (b : LinearBlock ι) (s : ℝ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ) :
    SeamOp ι s :=
  asOp s fun x => bc.cut D (b.run t u (bc.cut D x) 0 u)

/-- Torus hypotheses for a domain evolution. -/
structure DomValid (b : LinearBlock ι) (s : ℝ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ) :
    Prop extends b.TorValid t u s where
  domain : CylDomain D
  outflow : Outflow b.eqn.wp (Icc t u) (fun _ => bc.side D)
  sensor : ∀ f ∈ b.channels, ∀ x ∈ slab (Icc t u), f.sensor x ≠ 0 → x.tail ∈ interior D
  act : bc = .supp → ∀ f ∈ b.channels, ∀ x ∈ slab (Icc t u), x.tail ∉ orbit D → f.act x = 0

/-- For a valid block on a cylinder, take *any* torus extension's compressed return.
The definition at a given level doesn't depend on hypotheses of validity at any
other level. -/
def mono (b : LinearBlock ι) (s : ℝ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ) :
    SeamOp ι s :=
  Classical.epsilon fun L => ∀ c : LinearBlock ι, c.DomValid s bc D t u →
    BlockMatch (cyl D t u) b c → L = c.compressed s bc D t u

/-- Power stability of the cylinder monodromy. -/
def Stable (b : LinearBlock ι) (s : ℝ) (bc : Boundary) (D : Set (X 3)) (t u : ℝ) :=
  IsStable (b.mono s bc D t u)

end LinearBlock

/-- State in the domain represented by data (at level 1 or higher).
Representatives living only on D, hence need not have been extended smoothly. -/
def cylData (bc : Boundary) (D : Set (X 3)) (u v : X 3 → ι → ℝ) : State ι :=
  Classical.epsilon fun x => ∀ U V : X 3 → ι → ℝ, Continuous U → Continuous V →
    Per U → Per V → (Y ι).Has 1 (ofRealFields U V) →
    (bc = .supp → ∀ y, y ∉ orbit D → U y = 0 ∧ V y = 0) →
    EqOn u U D → EqOn v V D → x = bc.cut D (ofRealFields U V)

/-- Value/velocity trace as a projected Fourier state. -/
def cylTrace (bc : Boundary) (D : Set (X 3)) (h : X 4 → ι → ℝ) (r : ℝ) : State ι :=
  cylData bc D (slice h r) (slice (pd 0 h) r)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
