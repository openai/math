module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Bicharacteristics: API definitions

In `Defs`: `Regular` (metric C², sliced), `domain`, `rays` (ODE),
`wav` (raises to a past null vector), `ham`, `vel`.

Use `Lives g s e t` when one can follow rays of the sliced metric `g`
from phase `e` at time `s` to time `t`. The ray flow is `ray g s e t`.
Use `Through` to restrict to a working region.

For comparing flows it is useful to conjugate by a base-preserving
correction of phase space (cf. the corrected ray comparison in V.B3.6).
`Corr` describes such a correction, `Weak` is comparison with correction,
and `Lite` and `Plus` are weaker and stronger versions. Comparison is
expressed as local convergence at every limiting flow segment staying
within a specified open set.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

abbrev Met := V 4 → Mat 4 4
abbrev Phase := V 3 × V 3

/-! ## Raw rays -/

def tang (G : Mat 4 4) (p : V 3) : V 4 := tx 1 (vel G p)

def aff (G : Mat 4 4) (p : V 3) : ℝ := (G⁻¹ *ᵥ wav G p) 0

/-- A past-raising null covector. -/
structure Wav (G : Mat 4 4) (k : V 4) : Prop where
  null : bil G⁻¹ k k = 0
  neg : (G⁻¹ *ᵥ k) 0 < 0

def cov (g : Met) (s : ℝ) (e : Phase) : V 4 :=
  wav (g (tx s e.1)) e.2

abbrev Lives (g : Met) := (rays g).Lives

abbrev ray (g : Met) := (rays g).flow

/-- The ray exists and stays over the region. -/
structure Through (g : Met) (U : Set (V 4)) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  lives : Lives g s e t
  mem : ∀ u ∈ uIcc s t, tx u (ray g s e u).1 ∈ U

def throughSet (g : Met) (U : Set (V 4)) : Set (ℝ × Phase × ℝ) :=
  {a | Through g U a.1 a.2.1 a.2.2}

def rescale (r : ℝ) (e : Phase) : Phase := (e.1, r • e.2)

def normed (e : Phase) : Phase := rescale (rad e.2)⁻¹ e

/-- Projective ray flow: any nonzero starting momentum is allowed;
at the end, reset the Euclidean length of momentum to 1. -/
def pRay (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Phase :=
  normed (ray g s e t)

def mult (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : ℝ :=
  rad e.2 / rad (ray g s e t).2

def taut (e v : Phase) : ℝ := e.2 ⬝ᵥ v.1

def dtaut (v w : Phase) : ℝ := taut v w - taut w v

/-- Derivative in phase, e.g. `phaseD (ray g)`. -/
def phaseD (F : ℝ → Phase → ℝ → Phase) (s : ℝ) (e : Phase) (t : ℝ) : Phase →L[ℝ] Phase :=
  fderiv ℝ (fun y => F s y t) e

def inputs {E : Type*} (F : ℝ → Phase → ℝ → E) (y : ℝ × Phase × ℝ) : E :=
  F y.1 y.2.1 y.2.2

/-! ## Corrections -/

/-- Pair of maps of spatial momentum fibers. -/
@[ext]
structure Corr where
  fwd : V 4 → V 3 → V 3
  bwd : V 4 → V 3 → V 3

namespace Corr

def unit : Corr := ⟨fun _ p => p, fun _ p => p⟩

def symm (c : Corr) : Corr := ⟨c.bwd, c.fwd⟩

def trans (c d : Corr) : Corr :=
  ⟨fun z p => d.fwd z (c.fwd z p), fun z p => c.bwd z (d.bwd z p)⟩

/-- Supply an inverse by choice. -/
def ofMap (f : V 4 → V 3 → V 3) : Corr :=
  ⟨f, fun z q => Classical.epsilon (fun p => f z p = q)⟩

structure Fiber (c : Corr) (z : V 4) : Prop where
  left : Function.LeftInverse (c.bwd z) (c.fwd z)
  right : Function.LeftInverse (c.fwd z) (c.bwd z)
  smul {r : ℝ} : 0 ≤ r → ∀ p : V 3, c.fwd z (r • p) = r • c.fwd z p

/-- A fiberwise homogeneous diffeomorphism near a base point.
Regularity is joint off the zero momentum. -/
def Regular (c : Corr) (k : ℕ∞ω) (z : V 4) : Prop :=
  ∀ᶠ y in 𝓝 z, c.Fiber y ∧ ∀ p : V 3, p ≠ 0 →
    ContDiffAt ℝ k (fun a => c.fwd a.1 a.2) (y, p) ∧
    ContDiffAt ℝ k (fun a => c.bwd a.1 a.2) (y, p)

/-- Correct a phase-space point. -/
def dress (c : Corr) (s : ℝ) (e : Phase) : Phase :=
  (e.1, c.fwd (tx s e.1) e.2)

def undress (c : Corr) (s : ℝ) (e : Phase) : Phase :=
  c.symm.dress s e

end Corr

/-- The corrected ray exists (with correction valid throughout). -/
def CLives (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  Through g {z | c.Regular 1 z} s (c.undress s e) t

def cRay (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Phase :=
  c.dress t (ray g s (c.undress s e) t)

def pcRay (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Phase :=
  normed (cRay g c s e t)

/-- Generator of the corrected ray flow, at a corrected phase. -/
def cField (g : Met) (c : Corr) (q : ℝ × Phase) : Phase :=
  let e := c.undress q.1 q.2
  fderiv ℝ (fun a => c.dress a.1 a.2) (q.1, e) (1, field g (q.1, e))

def pcField (g : Met) (c : Corr) (q : ℝ × Phase) : Phase :=
  fderiv ℝ normed q.2 (cField g c q)

/-! ## Weak ray comparison -/

variable {ι : Type*}

/-- Local convergence of corrections, including vertical derivative only.
(The inverse maps then converge in the same sense.) -/
structure TendsCorr (l : Filter ι) (ci : ι → Corr) (c : Corr) (U : Set (V 4)) : Prop where
  regular : ∀ z ∈ U, c.Regular 1 z
  eventually_regular : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Regular 1 y.2
  value : ∀ z ∈ U, ∀ p : V 3, p ≠ 0 →
    Tendsto (fun y => (ci y.1).fwd y.2.1 y.2.2) (l ×ˢ 𝓝 (z, p)) (𝓝 (c.fwd z p))
  vert : ∀ z ∈ U, ∀ p : V 3, p ≠ 0 →
    Tendsto (fun y => fderiv ℝ ((ci y.1).fwd y.2.1) y.2.2)
      (l ×ˢ 𝓝 (z, p)) (𝓝 (fderiv ℝ (c.fwd z) p))

structure BaseLimit (l : Filter ι) (gi : ι → Met) (g : Met) (U : Set (V 4)) : Prop where
  op : IsOpen U
  regular : ∀ z ∈ U, Regular g z
  eventually_regular : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, Regular (gi y.1) y.2
  metric : TendsCOn 0 l gi g U

/-- C⁰ convergence of metrics and rays (including the full momentum). -/
structure Lite (l : Filter ι) (gi : ι → Met) (g : Met) (U : Set (V 4)) : Prop
    extends BaseLimit l gi g U where
  lives : ∀ a ∈ throughSet g U, ∀ᶠ y in l ×ˢ 𝓝 a, y.2 ∈ (rays (gi y.1)).flowSet
  flow : TendsCOn 0 l (fun i => inputs (ray (gi i))) (inputs (ray g)) (throughSet g U)

/-- Corrected comparison: projective flows converge in C¹ (all inputs). -/
structure Weak (l : Filter ι) (gi : ι → Met) (ci : ι → Corr) (g : Met)
    (U : Set (V 4)) : Prop extends Lite l gi g U where
  corr : TendsCorr l ci Corr.unit U
  proj : TendsCOn 1 l (fun i => inputs (pcRay (gi i) (ci i)))
    (inputs (pRay g)) (throughSet g U)

/-- Stronger comparison: also the full corrected flows in C¹. -/
structure Plus (l : Filter ι) (gi : ι → Met) (ci : ι → Corr) (g : Met)
    (U : Set (V 4)) : Prop extends Weak l gi ci g U where
  full : TendsCOn 1 l (fun i => inputs (cRay (gi i) (ci i)))
    (inputs (ray g)) (throughSet g U)

/-- Time translation. Local time `s` corresponds to the original `s + a`. -/
def shift {E : Sort*} (a : ℝ) (f : V 4 → E) (z : V 4) : E :=
  f (z + tx a 0)

def Corr.shift (c : Corr) (a : ℝ) : Corr :=
  ⟨Bichar.shift a c.fwd, Bichar.shift a c.bwd⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
