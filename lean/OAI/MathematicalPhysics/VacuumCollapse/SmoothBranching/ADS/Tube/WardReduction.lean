module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardEngine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabDefs

/-!
# Projection and reduction of the split evolution

We give the retarded reduction used both in the parametrix (linear, for
the soft slots) and in perturbing to an exact projected solution. Compare
ADS aprobe on retarded reduction.

* `project`: the residual test.
* `longitudinal`: low longitudinal modes and potential gauge modes.
* `Reduced`: conditions on these (the solution is sought as a correction
  to an approximate solution; both requirements on the correction are
  then homogeneous when the source defect is included in the residual).
* `Panel`: equations to get a reduced solution. These have good regularity
  structure for iteration and a priori estimates.
* `ReductionAPI`: solutions to these indeed give `Reduced`.
* `RecoveryAPI`: recover the full equations (for stability; exactly in cones).

We use polynomial normalization and a trick with an auxiliary unknown.
Rather than deriving an approximate commutation law, we arrange to
know a projected current **exactly**, using the omitted subsystem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix
open Ultra

/-! ## Test for the kinetic row

We need a projection on currents modulo the algebraically forbidden
row. First project off that row and change representation at once by
`trail`. The polynomial normalization is convenient, e.g., on
fields extended outside the slab.

Let ρ be the coframe determinant. We convert a pair of internal
vector indices to coordinate ones, with weight ρ². In these
coordinates a symmetric pair of tensors (on each, symmetry between
its current index and new coordinate index) will be allowed. The
converse is not required. Starting from a general field this change
would cost a denominator, except that we also use a factor of the
weight. See the formulas.

Finally `purge` subtracts a divergence error via a symmetric primitive
(`grout`), working in these new coordinates.
-/

namespace Panel

def both (m : Mtx) (u : HP) : HP :=
  (m *ᵥ u.1, m *ᵥ u.2)

def each (m : Mtx) (h : Tri HP) : Tri HP :=
  fun i => both m (h i)

/-- Rescaled coordinate change matrix. -/
def sealMat (m : Mtx) : Mtx :=
  m.det • m.adjugate

/-- Convert a current. -/
def fileAt (m : Mtx) : Tri HP → Tri HP :=
  each (sealMat m)

/-- Transfer function for the forbidden part. -/
def stain (m : Mtx) (t : LorAlg) : Tri HP :=
  each m.adjugate (push m.adjugate (lowLift t))

/-- The operation `fileAt`, with forbidden part first removed. -/
def trail (m : Mtx) (h : Tri HP) : Tri HP :=
  fileAt m h - stain m (lowSlot (colegs m) h)

def purify [Setup] [UIdx] (t : Fld (Tri HP)) : Fld (Tri HP) :=
  t - grout.send (edge₃ t)

/-- Scaled test for the kinetic row. -/
def purge [Setup] [UIdx] (m : Fld Mtx) (h : Fld (Tri HP)) :=
  purify (fun x => trail (m x) (h x))

end Panel

section
variable [Setup] [UIdx]

/-- Scaled residual test. (Includes a representation change for
the kinetic row; a projection in the literal sense is not needed.) -/
def project (m : Fld Mtx) (y : Fld Res) (x : V 4) : Res :=
  (edge₀ (H₁.send (Res.E ∘ y)) x,
   edge₁ (H₂.send (Res.F ∘ y)) x,
   edge₂ (H₃.send (Res.G ∘ y)) x,
   Panel.purge m (Res.H ∘ y) x)

def longitudinal (v : Fld Split) (x : V 4) : Split :=
  (0, edge₀ (H₁.send (Split.U ∘ v)) x,
   edge₁ (H₂.send (Split.b ∘ v)) x,
   edge₀ (H₁.send (Split.a ∘ v)) x)

/-- Retarded reduction and gauges. -/
structure Reduced (m : Fld Mtx) (y : Fld Res) (v : Fld Split) : Prop where
  projected : slab.EqOn (project m y) 0
  gauge : slab.EqOn (longitudinal v) 0

end

/-! ## Panel equations

Here are the equations we actually solve to get a reduced solution.
They give a particularly convenient Picard form.

We seek a correction `v` around a field `u`. We use divided differences,
with `z` a scaling for the correction:
`(T(u + z • v) - T(u))/z`; at `z=0` this is the linearization.
The residual `R` is this quantity minus a source `Y`.

The lower slots I,U,b are specified by the primitives H on an effective
source. Gauge for them then follows from H²=0; projection is straightforward.

The potential a is solved from Maxwell equations and a gauge. The only
derivative of a in the problem is to be precisely that Maxwell operator.
Here is how this works for projecting the kinetic row. Put:

* m coframe, C the scaled matrix `sealMat(m)`.
* L kinetic form of a relative to m.
* q (`quietTerm`) lower-order remainder such that the kinetic row of R
  is q plus symbol applied to a (i.e. `hWedge` on da).
* s the projection+representation via `trail` of that whole row. So
  s = C dL + r, where r (`report`) is still lower-order and expressed
  via q; no da.
* c an auxiliary unknown (like s in type).
* j (`match` current) = D Div r + c, with D=`grout`.
* W (`verdict`) = C⁻¹(j-r).

Equations: use Maxwell source so the Maxwell extraction of dL-W vanishes.
And set c = D((∂C)W). Note the right side for c involves c itself
but contains D, smoothing and retarded.

This suffices! Then Div W = 0 exactly, by taking Div j in two ways.
Thus dL-W is divergence-free and has vanishing Maxwell extraction.
Its forbidden low slot vanishes since C(dL-W) = s-j where s already
allowed (in converted form) and j is symmetric. This gives homogeneous
Dirac, hence dL-W=0 and s=j. Now s = D Div s as desired for projection.
Indeed take divergence of s = C dL + r and note dL=W, then use c equation.

Picard organization: whenever first derivatives of lower slots
are needed on the RHS, use the **output** expression via derivatives
of H. Then all RHS's, those for primitives and for Maxwell, are of
order zero with good structure (see `Wired`).
-/

namespace Panel

/-- State: split-field variation and auxiliary. -/
def State := Split × Tri HP
cefe_inst State as Split × Tri HP

def State.V (s : State) := s.1
def State.aux (s : State) := s.2

def lowDiff (z : ℝ) (u v : Split) : Res :=
  low₁ u v + z • low₂ u v + z^2 • low₃ u v + z^3 • low₄ v

def ellDiff (z : ℝ) (u v : Split) : Two HP :=
  ell₁ u v + z • v.ell

def diffT (z : ℝ) (u v : Fld Split) (x : V 4) : Res :=
  dHigh v (fun y => ellDiff z (u y) (v y)) x + lowDiff z (u x) (v x)

/-- RHS for lower primitives (last entry for convenience). -/
def drive (z : ℝ) (u : Fld Split) (Y : Fld Res) (s : Fld State) (x : V 4) :=
  Y x - lowDiff z (u x) (s x).V

def coframe (z : ℝ) (u : Fld Split) (s : Fld State) (x : V 4) :=
  (u x).cof + z • (s x).V.cof

/-- Cofactor derivative contraction (as for Div(C h)). -/
def rub (m : Mtx) (dm : Frm Mtx) (h : Tri HP) : HP :=
  sum4 fun i => both (fderiv ℝ sealMat m (dm i)) (h i)

def curlLegs (dm : Frm Mtx) : Two (V 4) :=
  d₁ (colegs ∘ dm)

def unsealMat [Setup] : Mtx → Mtx :=
  blanket port.range (fun m => (m.det ^ 2)⁻¹ • m)

/-- Maxwell extraction of a current with smooth cutoff. -/
def read [Setup] (m : Mtx) (h : Tri HP) : CEFE.MaxA :=
  let n := blanket port.range (fun l => l⁻¹) m
  readH (pull₃ n h)

section
variable [Setup] [UIdx] (z : ℝ) (u : Fld Split) (Y : Fld Res) (s : Fld State)

/-- Coframe derivative of the output variation. -/
def newDM (x : V 4) : Frm Mtx :=
  fun i => legsMat (legs (pd i (H₂.send (Res.F ∘ drive z u Y s)) x))

/-- Surrogate coframe derivative. -/
def fullDM (x : V 4) : Frm Mtx :=
  (fun i => (pd i u x).cof) + z • newDM z u Y s x

def wedgeDM (x : V 4) : Tri HP :=
  pack12 (s x).V.a (curlLegs (fullDM z u Y s x))

def quietTerm (x : V 4) : Tri HP :=
  -(drive z u Y s x).H +
  hWedge (s x).V.e (d₁ (Split.a ∘ parts u x)) -
  pack12 (u x).a (curlLegs (newDM z u Y s x)) -
  wedgeDM z u Y s x

def report (x : V 4) : Tri HP :=
  let m := coframe z u s x
  trail m (quietTerm z u Y s x) + fileAt m (wedgeDM z u Y s x)

def verdict (x : V 4) : Tri HP :=
  let r := report z u Y s
  let j := grout.send (edge₃ r) x + (s x).aux
  each (unsealMat (coframe z u s x)) (j - r x)

/-- Maxwell RHS -/
def driveA (x : V 4) : CEFE.MaxA :=
  read (coframe z u s x) (verdict z u Y s x + wedgeDM z u Y s x)

/-- Auxiliary RHS, before applying D -/
def driveAux (x : V 4) : HP :=
  rub (coframe z u s x) (fullDM z u Y s x) (verdict z u Y s x)

end

/-- Fixed equations for the state. -/
structure Fixed [Setup] [UIdx] (z : ℝ) (u : Fld Split) (Y : Fld Res) (s : Fld State) :
    Prop where
  I : slab.EqOn (fun x => (s x).V.I) (H₁.send (Res.E ∘ drive z u Y s))
  U : slab.EqOn (fun x => (s x).V.U) (H₂.send (Res.F ∘ drive z u Y s))
  b : slab.EqOn (fun x => (s x).V.b) (H₃.send (Res.G ∘ drive z u Y s))
  maxwell : slab.EqOn
    (fun x => antiAt (coframe z u s x) (edge₁ (fun y => (s y).V.a) x)) (driveA z u Y s)
  gauge : slab.EqOn (edge₀ (H₁.send (fun x => (s x).V.a))) 0
  aux : slab.EqOn (State.aux ∘ s) (grout.send (driveAux z u Y s))

/-! ## Structure of the right hand sides

Both data terms (u and its first derivatives) and unknowns enter.
Inputs are ordered z,u,Y,s. Roughly:

* Start load (Y,s).
* Accumulate smooth gates, all vanishing at load zero and linear
  in load in the linearization case. Data modulation allowed.
* Also order-zero constant-coefficient operators built from slab kernels.

This certificate is convenient for regularity and estimates.
-/

def Prim := Split × Frm Split
cefe_inst Prim as Split × Frm Split

def primer (u : Fld Split) : Fld Prim := fun x => (u x, parts u x)

abbrev Action (E : Type) := [UIdx] → ℝ → Fld Split → Fld Res → Fld State → Fld E

inductive Wired [Setup] :
    {E : Type} → [NormedAddCommGroup E] → [NormedSpace ℝ E] → [FiniteDimensional ℝ E] →
      Action E → Prop where
  | input : Wired (fun _ _ Y s x => (Y x, s x))
  | pair {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {f : Action E} {g : Action F} (hf : Wired f) (hg : Wired g) :
      Wired (fun z u Y s x => (f z u Y s x, g z u Y s x))
  | gate {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (B : ℝ × Prim × E → F)
      (cd : ContDiff ℝ ∞ B)
      (off : ∀ z p, B (z,p,0) = 0)
      (lin : ∀ p, IsLinearMap ℝ (fun x => B (0,p,x)))
      {f : Action E} (hf : Wired f) :
      Wired (fun z u Y s x => B (z, primer u x, f z u Y s x))
  | wave {E F : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (W : Wavelet E F)
      {f : Action E} (hf : Wired f) :
      Wired (fun z u Y s => parts (W.send (f z u Y s)))
  | groutDiv {f : Action (Tri HP)} (hf : Wired f) :
      Wired (fun z u Y s => grout.send (edge₃ (f z u Y s)))

end Panel

/-! ## Reduction laws -/

open Panel

class ReductionAPI : Prop where

  /- Main reduction -/

  reduced [Setup] [UIdx] (hb : Span)
      (z : ℝ) {u : Fld Split} {Y : Fld Res} {s : Fld State}
      (hu : Fine u) (hY : Quiet Y) (hs : Quiet s)
      (safe : ∀ x ∈ slab, coframe z u s x ∈ port.range)
      (h : Fixed z u Y s) :
    Reduced (coframe z u s) (diffT z u (State.V ∘ s) - Y) (State.V ∘ s)

  /-- Verdict identifies kinetic derivative (hence control of the auxiliary
  whenever we control physical components). -/
  verdict_eq [Setup] [UIdx] (hb : Span)
      (z : ℝ) {u : Fld Split} {Y : Fld Res} {s : Fld State}
      (hu : Fine u) (hY : Quiet Y) (hs : Quiet s)
      (safe : ∀ x ∈ slab, coframe z u s x ∈ port.range)
      (h : Fixed z u Y s) :
    slab.EqOn (verdict z u Y s)
      (edge₂ (fun x => kinetic (colegs (coframe z u s x)) (s x).V.a))

  wired [Setup] : Wired drive
  wiredA [Setup] : Wired driveA
  wiredAux [Setup] : Wired driveAux

  diffT_zero (u v : Fld Split) : diffT 0 u v = linT u v

  diffT_one {u v : Fld Split} (hu : Fine u) (hv : Fine v) :
    diffT 1 u v = T (u + v) - T u

  /- Algebra with projected test -/

  quiet_project [Setup] [UIdx] (hb : Span)
      {m : Fld Mtx} {y : Fld Res} (hm : Fine m) (hy : Quiet y) :
    Quiet (project m y)

  project_add [Setup] [UIdx] (hb : Span)
      {m : Fld Mtx} {y y' : Fld Res} (hm : Fine m) (hy : Quiet y) (hy' : Quiet y') :
    project m (y + y') = project m y + project m y'

  project_smul [Setup] [UIdx] (hb : Span)
      {m : Fld Mtx} {y : Fld Res} (hm : Fine m) (hy : Quiet y) (a : ℝ) :
    project m (a • y) = a • project m y

  projected_negl [Setup] [Ready] [Pick]
      {y y' : HF Res} (hy : Ev (Quiet y)) (hy' : Ev (Quiet y'))
      (h : Ghost (Spot slab 2) (y - y'))
      (h' : Ev (slab.EqOn (project frame y') 0)) :
    Ghost (Spot slab 2) (project frame y)

  /-- Reduced solution: lower equations. -/
  lower [Setup] [UIdx] (hb : Span) {m : Fld Mtx}
      {v : Fld Split} {k : Fld (Two HP)} {y : Fld Res}
      (hv : Quiet v) (hy : Quiet y) (hk : Quiet k)
      (h : Reduced m (dHigh v k - y) v) :
    slab.EqOn (Split.I ∘ v) (H₁.send (Res.E ∘ y)) ∧
    slab.EqOn (Split.U ∘ v) (H₂.send (Res.F ∘ y)) ∧
    slab.EqOn (Split.b ∘ v) (H₃.send (Res.G ∘ y))

/-!
## Recovery of the projected-out equations

We record the recovery results needed in stability and exact solution
construction. These are consequences of the divergence identities,
the forbidden row and the retarded projections.

* `through`: Installed Pad u, correction v quiet and known-zero within
  the smallness threshold δ through order k. If the projected
  residual problem (with homotopy parameter s) is solved then the
  difference of the **full** residuals is small even through order k
  on the residual itself.
* `exact`: projected solution with exact history solves the full system
  in a vacuum domain.

See ADS atube, especially the high regularity argument and the
recovery on cones.
-/

class RecoveryAPI : Prop where
  through [Setup] [Ready] [Pick] {k : ℕ} (hk : 20 ≤ k)
      {u : HF Split} (hu : ThroughBounds (u - refSol))
      (huK : Ev (known.EqOn u history))
      {δ : Hy ℝ} (hδ : Ev (0 < δ)) (ht : Tiny δ)
      (hY : Ghost (Spot slab 2) (δ⁻¹ • (T u - target)))
      (hT : Ghost (Spot active 2) (δ⁻¹ • target))
      {s : Hy ℝ} (hs : Ev (s ∈ Set.Icc 0 1)) {v : HF Split}
      (hv : Ev (Quiet v)) (hvK : Ev (known.EqOn v 0))
      (hb : Ev (burden k v ≤ δ))
      (hr : Ev (Reduced (Split.cof ∘ (u+v))
        (T (u+v) - T u - s • (target - T u)) v)) :
    Tiny (burden k (δ⁻¹ • (T (u+v) - T u)))

  exact [Setup] [UIdx] [Load] (h : Sound)
      {u : Fld Split} (hu : Fine u)
      (hrange : ∀ x ∈ slab, (u x).cof ∈ port.range)
      (hk : known.EqOn u history)
      (hp : slab.EqOn (project (Split.cof ∘ u) (T u - target)) 0) :
    ExactThrough u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
