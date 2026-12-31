module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Side


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

/-! ## The data of a story

Tuple types (for easy algebraic/topological structures), with accessors,
constructors and functorial actions `via`.
-/

section Data

variable {A B L : Type}

/-- Cylindrical vector components in r, z, angle order. -/
abbrev Trip (A : Type) := A × A × A

namespace Trip

variable (p0 : Trip A)

abbrev r := p0.1
abbrev z := p0.2.1
abbrev a := p0.2.2

abbrev mk (r z a : A) : Trip A := (r, z, a)

abbrev via (f : A → B) : Trip B :=
  (f p0.r, f p0.z, f p0.a)

end Trip

/-- Reference meridian `(R,Z)`, and transversal `(nr,nz)`, independent of angle.
Here we can also allow them to depend on time (useful on the early overlap). -/
abbrev Wall (A : Type) := (A × A) × A × A

namespace Wall

variable (p0 : Wall A)

abbrev R := p0.1.1
abbrev Z := p0.1.2
abbrev nr := p0.2.1
abbrev nz := p0.2.2

abbrev mk (R Z nr nz : A) : Wall A := ((R, Z), nr, nz)

abbrev via (f : A → B) : Wall B :=
  ((f p0.R, f p0.Z), f p0.nr, f p0.nz)

end Wall

/-- Coordinate velocity `(u,v,w)` (meridian, angle, local q); density `m`,
displacement `h` along the transversal, and pressure `p`. -/
abbrev Film (A : Type) := (A × A × A) × A × A × A

namespace Film

variable (p0 : Film A)

abbrev u := p0.1.1
abbrev v := p0.1.2.1
abbrev w := p0.1.2.2
abbrev m := p0.2.1
abbrev h := p0.2.2.1
abbrev p := p0.2.2.2

abbrev mk (u v w m h p : A) : Film A := ((u, v, w), m, h, p)

abbrev via (f : A → B) : Film B :=
  ((f p0.u, f p0.v, f p0.w), f p0.m, f p0.h, f p0.p)

end Film

/-- Components of the string direction field in the coordinates of the film,
and `k` the inverse length of its pushforward. -/
abbrev Thread (A : Type) := (A × A) × A × A

namespace Thread

variable (p0 : Thread A)

abbrev wx := p0.1.1
abbrev wa := p0.1.2
abbrev wq := p0.2.1
abbrev k := p0.2.2

abbrev mk (wx wa wq k : A) : Thread A := ((wx, wa), wq, k)

abbrev via (f : A → B) : Thread B :=
  ((f p0.wx, f p0.wa), f p0.wq, f p0.k)

end Thread

/-- Displacement and pressure at one edge of the layer. -/
abbrev Rim (A : Type) := A × A

namespace Rim

variable (p0 : Rim A)

abbrev h := p0.1
abbrev p := p0.2

abbrev mk (h p : A) : Rim A := (h, p)

abbrev via (f : A → B) : Rim B :=
  (f p0.h, f p0.p)

end Rim

/-- Layer data including both rims and the thread. -/
abbrev Story (B L : Type) := (Film L × Thread L) × Rim B × Rim B

namespace Story

variable (s : Story B L)

abbrev film := s.1.1
abbrev thread := s.1.2
abbrev inner := s.2.1
abbrev outer := s.2.2

def rim : Side → Rim B
  | .inner => s.inner
  | .outer => s.outer

abbrev mk (film : Film L) (thread : Thread L) (inner outer : Rim B) : Story B L :=
  ((film, thread), inner, outer)

abbrev via {B' L' : Type} (f : B → B') (g : L → L') : Story B' L' :=
  .mk (s.film.via g) (s.thread.via g) (s.inner.via f) (s.outer.via f)

end Story

def Trip.square [CommRing A] (p : Trip A) : A := p.r ^ 2 + p.z ^ 2 + p.a ^ 2

end Data

/-! ## Componentwise relations

Used for comparing stories, walls and their parts, e.g., requiring
componentwise agreement, or that fields correspond via a pullback.
-/

namespace Story

inductive CellVar | u | v | w | m | h | p | wx | wa | wq | k

inductive BaseVar | h (i : Side) | p (i : Side)

variable {B L T U : Type} (s : Story B L)

/-- Read a field on the layer by name. -/
def cell : CellVar → L
  | .u => s.film.u
  | .v => s.film.v
  | .w => s.film.w
  | .m => s.film.m
  | .h => s.film.h
  | .p => s.film.p
  | .wx => s.thread.wx
  | .wa => s.thread.wa
  | .wq => s.thread.wq
  | .k => s.thread.k

/-- Read a field on the base by name. -/
def base : BaseVar → B
  | .h i => (s.rim i).h
  | .p i => (s.rim i).p

def ofParts (b : BaseVar → B) (f : CellVar → L) : Story B L :=
  .mk (.mk (f .u) (f .v) (f .w) (f .m) (f .h) (f .p))
    (.mk (f .wx) (f .wa) (f .wq) (f .k))
    (.mk (b (.h .inner)) (b (.p .inner)))
    (.mk (b (.h .outer)) (b (.p .outer)))

@[simp] theorem cell_ofParts (b : BaseVar → B) (f : CellVar → L) :
    (ofParts b f).cell = f := by funext j; cases j <;> rfl

@[simp] theorem base_ofParts (b : BaseVar → B) (f : CellVar → L) :
    (ofParts b f).base = b := by
  funext j
  cases j with | h i | p i => cases i <;> rfl

theorem cell_via (f : B → T) (g : L → U) (j) :
    (s.via f g).cell j = g (s.cell j) := by cases j <;> rfl

theorem base_via (f : B → T) (g : L → U) (j) :
    (s.via f g).base j = f (s.base j) := by
  cases j with | h i | p i => cases i <;> rfl

theorem CellVar.all {p : CellVar → Prop} :
    (∀ j, p j) ↔
      (((p .u ∧ p .v ∧ p .w) ∧ p .m ∧ p .h ∧ p .p) ∧
       (p .wx ∧ p .wa) ∧ p .wq ∧ p .k) := by
  constructor
  · exact fun h => ⟨⟨⟨h _, h _, h _⟩, h _, h _, h _⟩, ⟨h _, h _⟩, h _, h _⟩
  · rintro ⟨⟨⟨_, _, _⟩, _, _, _⟩, ⟨_, _⟩, _, _⟩ j
    cases j <;> assumption

theorem BaseVar.all {p : BaseVar → Prop} :
    (∀ j, p j) ↔
      (p (.h .inner) ∧ p (.p .inner)) ∧ p (.h .outer) ∧ p (.p .outer) := by
  constructor
  · exact fun h => ⟨⟨h _, h _⟩, h _, h _⟩
  · rintro ⟨⟨_, _⟩, _, _⟩ j
    cases j with | h i | p i => cases i <;> assumption

theorem norm_le_iff [Norm B] [Norm L] {s : Story B L} {M : ℝ} :
    ‖s‖ ≤ M ↔ (∀ j, ‖s.cell j‖ ≤ M) ∧ (∀ j, ‖s.base j‖ ≤ M) := by
  rw [CellVar.all, BaseVar.all]
  simp only [Prod.norm_def, max_le_iff]
  rfl

theorem norm_cell [Norm B] [Norm L] (j) : ‖s.cell j‖ ≤ ‖s‖ := (norm_le_iff.mp le_rfl).1 j

theorem norm_base [Norm B] [Norm L] (j) : ‖s.base j‖ ≤ ‖s‖ := (norm_le_iff.mp le_rfl).2 j

end Story

section

variable {A A' : Type}

structure Trip.Rel (p₀ : A → A' → Prop) (f : Trip A) (g : Trip A') : Prop where
  r : p₀ f.r g.r
  z : p₀ f.z g.z
  a : p₀ f.a g.a

structure Wall.Rel (p₀ : A → A' → Prop) (f : Wall A) (g : Wall A') : Prop where
  R : p₀ f.R g.R
  Z : p₀ f.Z g.Z
  nr : p₀ f.nr g.nr
  nz : p₀ f.nz g.nz

structure Film.Rel (p₀ : A → A' → Prop) (f : Film A) (g : Film A') : Prop where
  u : p₀ f.u g.u
  v : p₀ f.v g.v
  w : p₀ f.w g.w
  m : p₀ f.m g.m
  h : p₀ f.h g.h
  p : p₀ f.p g.p

structure Thread.Rel (p₀ : A → A' → Prop) (f : Thread A) (g : Thread A') : Prop where
  wx : p₀ f.wx g.wx
  wa : p₀ f.wa g.wa
  wq : p₀ f.wq g.wq
  k : p₀ f.k g.k

structure Rim.Rel (p₀ : A → A' → Prop) (f : Rim A) (g : Rim A') : Prop where
  h : p₀ f.h g.h
  p : p₀ f.p g.p

variable {B B' L L' : Type}

namespace Story

structure Rel (P : B → B' → Prop) (Q : L → L' → Prop)
    (f : Story B L) (g : Story B' L') : Prop where
  film : Film.Rel Q f.film g.film
  thread : Thread.Rel Q f.thread g.thread
  inner : Rim.Rel P f.inner g.inner
  outer : Rim.Rel P f.outer g.outer

variable {P : B → B' → Prop} {Q : L → L' → Prop} {s : Story B L} {t : Story B' L'}

theorem Rel.rim (h : Rel P Q s t) (i : Side) : Rim.Rel P (s.rim i) (t.rim i) := by
  cases i
  · exact h.inner
  · exact h.outer

theorem Rel.cell (h : Rel P Q s t) : ∀ j, Q (s.cell j) (t.cell j) :=
  CellVar.all.mpr
    ⟨⟨⟨h.film.u, h.film.v, h.film.w⟩, h.film.m, h.film.h, h.film.p⟩,
      ⟨h.thread.wx, h.thread.wa⟩, h.thread.wq, h.thread.k⟩

theorem Rel.base (h : Rel P Q s t) : ∀ j, P (s.base j) (t.base j) :=
  BaseVar.all.mpr ⟨⟨h.inner.h, h.inner.p⟩, h.outer.h, h.outer.p⟩

theorem Rel.of_all (hc : ∀ j, Q (s.cell j) (t.cell j))
    (hb : ∀ j, P (s.base j) (t.base j)) : Rel P Q s t :=
  ⟨⟨hc .u, hc .v, hc .w, hc .m, hc .h, hc .p⟩, ⟨hc .wx, hc .wa, hc .wq, hc .k⟩,
    ⟨hb (.h .inner), hb (.p .inner)⟩, ⟨hb (.h .outer), hb (.p .outer)⟩⟩

end Story

end

/-! ## Geometry -/

namespace Wall

variable {A : Type} [CommRing A] (w : Wall A)

/-- Radius at displacement h. -/
def r (h : A) : A := w.R + h * w.nr

/-- Axial position at displacement h. -/
def z (h : A) : A := w.Z + h * w.nz

/-- Dot with transversal. -/
def normal (u : Trip A) : A := w.nr * u.r + w.nz * u.z

variable (dx : A → A)

/-- Radial component of meridian tangent at fixed displacement. -/
def er (h : A) : A := dx w.R + h * dx w.nr

def ez (h : A) : A := dx w.Z + h * dx w.nz

/-- Meridian Jacobian. -/
def g (h : A) : A := w.nr * w.ez dx h - w.nz * w.er dx h

def gSlope : A := w.nr * dx w.nz - w.nz * dx w.nr

/-- Volume Jacobian. -/
def jac (h : A) : A := w.r h * w.g dx h

/-- Volume coordinate. -/
def area [Scale] [Algebra 𝓒 A] (h : A) : A :=
  w.R * w.g dx 0 * h + (2⁻¹ : 𝓒) • ((w.nr * w.g dx 0 + w.R * w.gSlope dx) * h ^ 2)
    + (3⁻¹ : 𝓒) • (w.nr * w.gSlope dx * h ^ 3)

/-- Jacobian times x-contravariant velocity. -/
def fluxX (h : A) (u : Trip A) : A :=
  w.r h * (w.nr * u.z - w.nz * u.r)

def fluxA (h : A) (u : Trip A) : A := w.g dx h * u.a

def fluxH (h : A) (u : Trip A) : A :=
  w.r h * (w.ez dx h * u.r - w.er dx h * u.z)

/-- Flux across graph h (geometric reading assumes round wall data). -/
def flux (da : A → A) (h : A) (u : Trip A) : A :=
  w.fluxH dx h u - w.fluxX h u * dx h - w.fluxA dx h u * da h

end Wall

/-! ## Matching across strips -/

section Join

variable [Scale]

/-- Exact contact of traces along the entire y-extension through
all cells and blocks. In a one-cell (edge) block, only y=0 at the
outgoing edge is used to match the next block. -/
structure Join {A : Type} (low : A) (f : Block → Strip → 𝓡 → 𝓡 → A) (high : A) :
    Prop where
  inner : f .inner .lf 0 Strip.lf.start = low
  outer : f .outer .rf 0 Strip.rf.stop = high
  kiss {p p' : LayerCharging.Face} : LayerCharging.Kiss p p' →
    f p.block p.strip p.y p.q = f p'.block p'.strip p'.y p'.q

end Join

/-! ## Layer equations -/

variable [Scale]

/-- The two algebras for expressing the layer equations. `B` is for fields
on the base, `L` on the layer (all blocks / strips). The derivative q is
the local one; `pitch` is the q derivative of the wide label, η with a sign.
We also keep room for the primitive operators (not needed in writing
the equations). -/
structure Page (X B L E : Type) [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] where
  dom : Set X
  ev : X → (B →+* E)
  lev : X → Block → Strip → 𝓡 → 𝓡 → (L →+* E)
  dt : B →L[𝓒] B
  dx : B →L[𝓒] B
  da : B →L[𝓒] B
  dtL : L →L[𝓒] L
  dxL : L →L[𝓒] L
  daL : L →L[𝓒] L
  dq : L →L[𝓒] L
  lift : B →L[𝓒] L
  pitch : L
  mount : L →L[𝓒] L
  total : L →L[𝓒] B

namespace Page

variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]

variable (p : Page X B L E) (s : Set X)

/-- Agreement over s on the base. -/
def Base (f g : B) : Prop := ∀ x ∈ s, p.ev x f = p.ev x g

/-- Agreement over s on the layer. -/
def Layer (f g : L) : Prop :=
  ∀ x ∈ s, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    p.lev x b i y q f = p.lev x b i y q g

def Joins (low : B) (f : L) (high : B) : Prop :=
  ∀ x ∈ s, Join (p.ev x low) (fun b i y q => p.lev x b i y q f) (p.ev x high)

structure Round (w : Wall B) : Prop where
  R : p.Base s (p.da w.R) 0
  Z : p.Base s (p.da w.Z) 0
  nr : p.Base s (p.da w.nr) 0
  nz : p.Base s (p.da w.nz) 0

structure Static (w : Wall B) : Prop where
  R : p.Base s (p.dt w.R) 0
  Z : p.Base s (p.dt w.Z) 0
  nr : p.Base s (p.dt w.nr) 0
  nz : p.Base s (p.dt w.nz) 0

variable (w : Wall B)

/-- Kinematic discrepancy at a rim with velocity v. Total flux minus
the flux of a velocity following the graph. -/
def kin (h : B) (v : Trip B) : B :=
  w.flux p.dx p.da h v - w.flux p.dx p.da h (p.dt (w.r h), p.dt (w.z h), 0)

/-- Bernoulli pressure using potential and velocity traces *on* a graph.
The Eulerian (fixed spatial point) derivative is computed from the graph
time derivative minus the change-of-evaluation-point terms. -/
def bern (h φ : B) (v : Trip B) : B :=
  -p.dt φ + v.r * p.dt (w.r h) + v.z * p.dt (w.z h) - (2⁻¹ : 𝓒) • v.square

/-- Meeting a vacuum at a rim, in terms of the traces. -/
structure Meets (r : Rim B) (φ : B) (v : Trip B) : Prop where
  pressure : p.Base s r.p (p.bern w r.h φ v)
  kin : p.Base s (p.kin w r.h v) 0

def wall : Wall L := w.via p.lift

def r (h : L) := (p.wall w).r h

def z (h : L) := (p.wall w).z h

variable (l : Film L)

/-- Particle derivative. -/
def D (f : L) := p.dtL f + l.u * p.dxL f + l.v * p.daL f + l.w * p.dq f

def velocity : Trip L := (p.D l (p.r w l.h), p.D l (p.z w l.h), p.r w l.h * l.v)

/-- Material acceleration. -/
def accel : Trip L :=
  let u := p.velocity w l
  (p.D l u.r - u.a * l.v, p.D l u.z, p.D l u.a + u.r * l.v)

def continuity : L :=
  p.dtL l.m + p.dxL (l.m * l.u) + p.daL (l.m * l.v) + p.dq (l.m * l.w)

/-- The pressure law on strips with its right hand side specified by a vector.
For Euler this vector is acceleration minus force. -/
structure Pressure (h : L) (a : Trip L) (f : L) : Prop where
  axial : p.Layer s (p.dxL f + p.dxL (p.r w h) * a.r + p.dxL (p.z w h) * a.z) 0
  angular : p.Layer s
    (p.daL f + p.daL (p.r w h) * a.r + p.daL (p.z w h) * a.z + p.r w h * a.a) 0
  strip : p.Layer s (p.dq f + p.dq (p.r w h) * a.r + p.dq (p.z w h) * a.z) 0

/-- Forced Euler on the layer including volume compatibility. -/
structure Mechanics (force : Trip L) (i o : Rim B) : Prop where
  round : p.Round s w
  height : p.Joins s i.h l.h o.h
  pressure : p.Joins s i.p l.p o.p
  vol : p.Layer s ((p.wall w).jac p.dxL l.h * p.dq l.h) (p.pitch * l.m)
  mass : p.Layer s (p.continuity l) 0
  momentum : p.Pressure s w l.h (p.accel w l - force) l.p

/-- Zero in the collars on every q-strip. Often imposed on q drift. -/
def Quiet (f : L) : Prop :=
  ∀ x ∈ s, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    q ∈ qBand.rims → p.lev x b i y q f = 0

/-- Derivative in strand direction W on coordinate labels. -/
def along (t : Thread L) (f : L) :=
  t.wx * p.dxL f + t.wa * p.daL f + t.wq * p.dq f

/-- Pushforward of W to physical space (cylindrical components). -/
def tangent (h : L) (t : Thread L) : Trip L :=
  (p.along t (p.r w h), p.along t (p.z w h), p.r w h * t.wa)

def direction (h : L) (t : Thread L) : Trip L := (p.tangent w h t).via (t.k * ·)

/-- The string force (with weight `a` incorporating all spatial and
time multipliers). -/
def tension (a h : L) (t : Thread L) : Trip L :=
  let d := p.direction w h t
  (a * (p.along t d.r - d.a * t.wa), a * p.along t d.z,
    a * (p.along t d.a + d.r * t.wa))

/-- Transport of W, i.e., commutation with D. The last property
is algebraic; positivity of k lives in the real physical verification. -/
structure Strung (t : Thread L) : Prop where
  wx : p.Layer s (p.D l t.wx) (p.along t l.u)
  wa : p.Layer s (p.D l t.wa) (p.along t l.v)
  wq : p.Layer s (p.D l t.wq) (p.along t l.w)
  norm : p.Layer s ((p.tangent w l.h t).square * t.k ^ 2) 1

/-- Euler layer laws with string force. This expresses exact nonlinear
equations in layer coordinates. It doesn't include edge kinematics,
non-degeneracy (of geometry, density etc.), or data on collars.
These are useful additional conditions in many applications. -/
structure Laws (a : L) (S : Story B L) : Prop where
  mech : p.Mechanics s w S.film
    (p.tension w a S.film.h S.thread) S.inner S.outer
  strung : p.Strung s w S.film S.thread

end Page

/-! ## Rules of the calculus -/

inductive Axis
  | time
  | space
  | angle

namespace Page

variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  (p : Page X B L E)

/-- Horizontal derivative on the base. -/
abbrev dh : Axis → B →L[𝓒] B
  | .time => p.dt
  | .space => p.dx
  | .angle => p.da

/-- Horizontal derivative on the layer. -/
abbrev dhL : Axis → L →L[𝓒] L
  | .time => p.dtL
  | .space => p.dxL
  | .angle => p.daL

/-- Admissible base regions for local calculations. -/
structure Patch [TopologicalSpace X] (s : Set X) : Prop where
  isOpen : IsOpen s
  sub : s ⊆ p.dom

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E]

/-- Rules for evaluation and differentiation. In particular:
extended equality on the domain implies equality of fields;
agreement is preserved by horizontal derivatives (on open patches)
and vertical derivatives (requiring no openness in the base);
horizontal derivatives preserve joins. -/
class Sound : Prop where
  open_dom : IsOpen p.dom
  extB {f g : B} : p.Base p.dom f g → f = g
  extL {f g : L} : p.Layer p.dom f g → f = g
  norm_ev_le (x) (f) : ‖p.ev x f‖ ≤ ‖f‖
  norm_lev_le (x b i y q f) : ‖p.lev x b i y q f‖ ≤ ‖f‖
  ev_alg (x) (z : 𝓒) : p.ev x (algebraMap _ _ z) = algebraMap _ _ z
  lev_alg (x b i y q) (z : 𝓒) : p.lev x b i y q (algebraMap _ _ z) = algebraMap _ _ z
  lev_lift (f b i) {x y q} :
    x ∈ p.dom → y ∈ yBand.dom → q ∈ qBand.dom → p.lev x b i y q (p.lift f) = p.ev x f
  lev_pitch (x b i y q) :
    p.lev x b i y q p.pitch = algebraMap 𝓒 E ((eta * (i.sgn : 𝓡) : 𝓡) : 𝓒)

  dh_mul (a f g) : p.dh a (f * g) = p.dh a f * g + f * p.dh a g
  dhL_mul (a f g) : p.dhL a (f * g) = p.dhL a f * g + f * p.dhL a g
  dq_mul (f g) : p.dq (f * g) = p.dq f * g + f * p.dq g
  dh_comm (a b f) : p.dh a (p.dh b f) = p.dh b (p.dh a f)
  dhL_comm (a b f) : p.dhL a (p.dhL b f) = p.dhL b (p.dhL a f)
  dq_dhL (a f) : p.dq (p.dhL a f) = p.dhL a (p.dq f)
  dhL_lift (a f) : p.dhL a (p.lift f) = p.lift (p.dh a f)
  dq_lift (f) : p.dq (p.lift f) = 0
  dhL_pitch (a) : p.dhL a p.pitch = 0
  dq_pitch : p.dq p.pitch = 0

  base_dh (a) {s f g} : p.Patch s → p.Base s f g → p.Base s (p.dh a f) (p.dh a g)
  layer_dh (a) {s f g} : p.Patch s → p.Layer s f g → p.Layer s (p.dhL a f) (p.dhL a g)
  layer_dq {s f g} : s ⊆ p.dom → p.Layer s f g → p.Layer s (p.dq f) (p.dq g)
  joins_dh (a) {s i f o} : p.Patch s → p.Joins s i f o →
    p.Joins s (p.dh a i) (p.dhL a f) (p.dh a o)

/-- The additional rules for the layer primitive. -/
class Stack : Prop extends p.Sound where
  joins_mount (f) : p.Joins p.dom 0 (p.mount f) (p.total f)
  dq_mount (f) : p.dq (p.mount f) = p.pitch * f
  join_unique {s f o} : s ⊆ p.dom → p.Joins s 0 f o →
    p.Layer s (p.dq f) 0 → p.Layer s f 0 ∧ p.Base s o 0

export Sound (open_dom extB extL norm_ev_le norm_lev_le ev_alg lev_alg lev_lift lev_pitch
  dh_mul dhL_mul dq_mul dh_comm dhL_comm dq_dhL dhL_lift dq_lift dhL_pitch dq_pitch
  base_dh layer_dh layer_dq joins_dh)
export Stack (joins_mount dq_mount join_unique)

end Page

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
