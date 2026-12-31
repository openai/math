module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Slots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull

/-!
# Wave slot prescription [V] F3.4 (implementation)

This file defines the slot ODE right hand side. The recursion is implemented
by a finite number of substitutions on all nodes simultaneously, exploiting
triangularity (node depends on parents). The recursion variable B is the
table of once-transported column matrices. Given any proposal for B:

* It implies slot velocities. (At root use gauge projection.)
* This gives a total derivative.
* Differentiate B along the total derivative to get the twice-transported tables.
* Use the error terms from a parent to update B for each child.

One more iteration than tree depth gives an exact fixed point at usable
arguments: see `VelocityTable`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl ER

/-! ## Root lift -/

variable {c : Config}

/-- Aligned rotating frame for the negative-vertical-covector branch,
in Eulerian vector components. -/
def Frame.axes (z : Frame c) (g : Ten ℝ) (p : X 3) : Basis2 ℝ :=
  let y := screenY (unpack g) p
  let w := screenZ (unpack g) p
  ![Real.cos z.2 • y + Real.sin z.2 • w,
    -(Real.sin z.2) • y + Real.cos z.2 • w]

def Frame.screen (z : Frame c) (g : Ten ℝ) : Basis2 ℝ :=
  z.axes g z.1.ray.2

/-- Null spacetime covector, Eulerian components; `q_v = −1`. -/
def Frame.cov (z : Frame c) (g : Ten ℝ) : X 4 :=
  Ray.cov (unpack g) 0 z.1.ray.2

/-- Action normalization for TT transport. Expressed as a density;
no aligned chart velocity needed. -/
def Frame.density (z : Frame c) (g : Ten ℝ) : ℝ :=
  let volume := Real.sqrt |Mat.det (unpack g)|
  let speed := Raw.mv (invTen g) (z.cov g) 0
  Real.sqrt (volume * speed * |(jac z.1.fwd focus).det|)

def Frame.project (z : Frame c) (g h : Ten ℝ) : X 2 :=
  z.density g • Raw.readTT (z.screen g) h

def Frame.readGauge (z : Frame c) (g h : Ten ℝ) : X 4 :=
  let ξ := z.cov g
  let u := invTen g
  Raw.readX u ξ (timePartner u ξ) h

namespace Kernel

abbrev Column := Fin 2 → Ten ℝ
abbrev Mixer := IdS → Ten ℝ

def applyCol (p : Column) (u : X 2) : Ten ℝ :=
  ∑ i, u i • p i

def lead (g : Ten ℝ) (z : Frame c) (w : Voices c) : Column := fun j =>
  (z.density g)⁻¹ • Raw.liftTT g (z.screen g) (Pi.single j 1) +
  Raw.symJ g (z.cov g) (w.lead j)

def column (g : Ten ℝ) (s : Slots c) (n : Node c) : Column :=
  if h : n = root c then lead g s.1 s.2 else s.2.high ⟨n, h⟩

/-! ## Total derivatives and chart jet -/

/-- All background arguments; Voices not included. We accept *formal*
settings data (normally `Frozen.data`), so that we can evaluate the velocity
on models even with possibly incompatible jets. -/
structure Scene (c : Config) where
  data : X 4 → Data ℝ
  g : TenF
  v : Rates
  t : ℝ
  z : Frame c

namespace Scene

def base (r : Scene c) : X 4 := r.z.1.event r.t

def C (r : Scene c) (w : Voices c) : Node c → Column :=
  column (r.g r.base) (r.z, w)

def z1 (r : Scene c) : Frame c := frameVel (tensor r.g) r.v r.t r.z

def step (r : Scene c) (a : ℝ) : Scene c := { r with t := r.t + a, z := r.z + a • r.z1 }

def z2 (r : Scene c) : Frame c := deriv (fun a => (r.step a).z1) 0

/-- Total derivative of an expression in all arguments. -/
def dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Scene c) (w w' : Voices c) (F : Scene c → Voices c → E) : E :=
  deriv (fun a => F (r.step a) (w + a • w')) 0

def quadratic (r : Scene c) (t : ℝ) : Frame c :=
  r.z + (t - r.t) • r.z1 + ((t - r.t)^2 / 2) • r.z2

def map (r : Scene c) : X 4 → X 4 :=
  chart (fun t => (r.quadratic t).1)

/-- `Frozen.eWave` formula. -/
def lab (r : Scene c) : Wave.LinearEq IdS := fun x =>
  (Inp.mk (r.g x) (grad4 r.g x) (hes4 r.g x) (r.data x)).eCoeff

/-- Aligned wave coefficients, on this slice. -/
def aligned (r : Scene c) (x : X 3) : Wave.Coeff IdS :=
  Wave.LinearEq.align r.lab r.map (X.cons r.t x)

/-- Scale correction; zero at ordinary stations with ℓ(t)=−t. -/
def mu (r : Scene c) : ℝ :=
  let vel := X.cons 1 (r.z.1.dt r.z1.1 focus);
  -1 - Raw.z (r.data r.base).a ⬝ᵥ vel

end Scene

/-! ## Taylor coefficients -/

def diag (a : ℝ) : Mixer := fun i j => if i = j then a else 0
def mixVector (A : Mixer) (h : Ten ℝ) : Ten ℝ := fun i => ∑ j, A i j * h j
def mix (A : Mixer) (p : Column) : Column := fun j => mixVector A (p j)

/-- Coefficients in the decomposition with `D_*` in place of `∂_t`. -/
def weightMatrix (a : Wave.Coeff IdS) (v : Rates) (x : X 3) : Op → Mixer :=
  let V := dilator v x
  let d := a.p.d
  let b := X.cons v.κ v.b
  let bt := a.low (some 0)
  fun
    | .time2 => diag 1
    | .mixed i => diag (-2 * (d i + V i))
    | .space2 i j => diag (-a.p.c i j + d i * V j + d j * V i + V i * V j)
    | .time => -bt
    | .space i =>
        diag ((2 * d i + V i) * b i) + V i • bt - a.low (some i.succ)
    | .value => -a.low none

def taylorMatrix (a : X 3 → Wave.Coeff IdS) (v : Rates) (i : Term c) : Mixer :=
  (i.vars.length.factorial : ℝ)⁻¹ • pds i.vars (fun x => weightMatrix (a x) v x i.1) focus

end Kernel

/-- Mixed `∂_v∂_t` principal coefficient of an aligned wave equation. -/
def crossCoeff {ι : Type} (a : Wave.Coeff ι) : ℝ := -2 * a.p.d 0

/-- Indicial transport R. -/
def indicial {ι : Type} [DecidableEq ι] (v : Rates) (a : Wave.Coeff ι) : ι → ι → ℝ :=
  (fun i j => if i = j then v.κ else 0) + (crossCoeff a)⁻¹ • a.low (some 1)

namespace Kernel

def Scene.d (r : Scene c) : ℝ := crossCoeff (r.aligned focus)
def Scene.R (r : Scene c) : Mixer := indicial r.v (r.aligned focus)

/-! ## Recursion -/

/-- Tables indexed by the nodes. -/
abbrev Table (c : Config) := Scene c → Voices c → Node c → Column

/-- Right composition with profile generator, including scale correction. -/
def Scene.right (r : Scene c) (n : Node c) (p : Column) : Column :=
  fun j => applyCol p (gen r.v (n.word.gain r.v) (Pi.single j 1)) + r.mu • p j

/-- From proposed once-transported table to velocities. -/
def velOf (B : Table c) (r : Scene c) (w : Voices c) : Voices c :=
  let target n := B r w n - r.right n (r.C w n)
  fun
    | .lead j i =>
        r.z.readGauge (r.g r.base)
          (target (root c) j - (r.dt w 0 (fun s u => s.C u (root c))) j) i
    | .high n j i => target n.val j i

/-- Twice-transported columns. -/
def more (B : Table c) : Table c :=
  fun r w n => r.dt w (velOf B r w) (fun s u => B s u n) + r.right n (B r w n)

/-- Use the appropriate number of transports for a Taylor term. -/
def forOp (B : Table c) : Op → Table c
  | .time2 => more B
  | .time | .mixed _ => B
  | _ => Scene.C

/-- Column factor of a Taylor term applied to a node. -/
def push (B : Table c) (r : Scene c) (w : Voices c)
    (i : Term c) (n : Node c) : Column :=
  mix (taylorMatrix r.aligned r.v i) (forOp B i.1 r w n)

/-- Correction contributed by the parent. -/
def parentTerm (B : Table c) (r : Scene c) (w : Voices c) : Node c → Column
  | ⟨[], _⟩ => 0
  | ⟨i :: l, h⟩ =>
      push B r w i.val ⟨l, by rw [pathWord_cost_cons] at h; omega⟩

def step (B : Table c) : Table c :=
  fun r w n => mix r.R (r.C w n) - r.d⁻¹ • parentTerm B r w n

/-- Simultaneous substitutions. -/
def table (c : Config) : Table c := step^[c.D+1] 0

def velocity (r : Scene c) : Voices c → Voices c := velOf (table c) r

end Kernel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
