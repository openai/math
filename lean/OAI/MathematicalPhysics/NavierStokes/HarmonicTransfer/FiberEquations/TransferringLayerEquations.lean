module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Basic

/-!
# Transferring layer equations

We often read layer fields on a second base. For example the caps or the
coordinates can change between time spans, or we can synthesize packets.
For equation transfer we can just relate *some* of the fields by pullback;
we needn't actually have a pullback operator sending the entire first
algebra into the second.

Here `Pull` sets up those relations; see `Flat` for the simple case of
preserving derivatives. For retiming and meridian relabel (especially to
pass between cylindrical and loop coordinates, or the overlap from the
earlier, quiet geometry of A6), we also record changes of units `UnitsOf`
and the compatibility they require.

This file develops the calculus with these units, through geometry
and rim conditions; Transfer treats the remaining laws.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.FiberEquations

open Analysis.AsymptoticField

section Change

variable [Scale]

/-! ## Units and pullback -/

/-- Describing the **source** quantities in terms of the **target** ones.
With primed variables for target:

* t = time · t' + constant;
* x a function of x', with derivative `J`; `Ji` its reciprocal;
* angle unchanged;
* (r,z) = len · (r',z');
* h = len · h' + shift.

Transversal unchanged. Density, pressures, etc. scale accordingly.
The variable coefficients are base fields on the target. -/
structure UnitsOf (A : Type) where
  len : 𝓒
  time : 𝓒
  J : A
  Ji : A
  shift : A

namespace UnitsOf

variable {A A' : Type} (u : UnitsOf A)

/-- Velocity unit. -/
def speed : 𝓒 := u.len * u.time⁻¹

/-- Acceleration unit. -/
def accel : 𝓒 := u.speed * u.time⁻¹

def via (f : A → A') : UnitsOf A' := ⟨u.len, u.time, f u.J, f u.Ji, f u.shift⟩

variable [CommRing A] [Algebra 𝓒 A]

def trivial : UnitsOf A := ⟨1, 1, 1, 1, 0⟩

def wall (w : Wall A) : Wall A :=
  Wall.mk (u.len • w.R - u.shift * w.nr) (u.len • w.Z - u.shift * w.nz) w.nr w.nz

def height (h : A) := u.len • h + u.shift

def film (l : Film A) : Film A :=
  Film.mk
    (u.time⁻¹ • (u.J * l.u)) (u.time⁻¹ • l.v) (u.time⁻¹ • l.w)
    (u.len ^ 3 • (u.Ji * l.m))
    (u.height l.h)
    (u.speed ^ 2 • l.p)

def thread (t : Thread A) : Thread A :=
  Thread.mk (u.J * t.wx) t.wa t.wq (u.len⁻¹ • t.k)

def rim (r : Rim A) : Rim A := Rim.mk (u.height r.h) (u.speed ^ 2 • r.p)

end UnitsOf

variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]

def UnitsOf.story (u : UnitsOf B) (p : Page X B L E) (S : Story B L) : Story B L :=
  Story.mk ((u.via p.lift).film S.film) ((u.via p.lift).thread S.thread)
    (u.rim S.inner) (u.rim S.outer)

variable {X' B' L' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing L'] [NormedAlgebra 𝓒 L'] [NormedCommRing E']
  [NormedAlgebra 𝓒 E] [NormedAlgebra 𝓒 E']

/-- Local evaluation of source fields on a target region. -/
structure Pull (p : Page X B L E) (p' : Page X' B' L' E') where
  region : Set X'
  map : X' → X
  read : X' → (E →ₐ[𝓒] E')

namespace Pull

variable {p : Page X B L E} {p' : Page X' B' L' E'} (c : Pull p p')

/-- A base field `f` reading as `f'`. -/
def Base (f : B) (f' : B') : Prop :=
  ∀ x ∈ c.region, c.read x (p.ev (c.map x) f) = p'.ev x f'

/-- A layer field `f` reading as `f'`. -/
def Layer (f : L) (f' : L') : Prop :=
  ∀ x ∈ c.region, ∀ b i, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    c.read x (p.lev (c.map x) b i y q f) = p'.lev x b i y q f'

/-- Expressions used for relating whole bundles, componentwise. -/
abbrev WallRel := Wall.Rel c.Base
abbrev FilmRel := Film.Rel c.Layer
abbrev ThreadRel := Thread.Rel c.Layer
abbrev RimRel := Rim.Rel c.Base
abbrev StoryRel := Story.Rel c.Base c.Layer

abbrev TripB := Trip.Rel c.Base
abbrev TripL := Trip.Rel c.Layer

variable [TopologicalSpace X']

/-- No change of units. -/
structure Flat : Prop where
  patch : p'.Patch c.region
  valid : Set.MapsTo c.map c.region p.dom
  dh (d) {f f'} : c.Base f f' → c.Base (p.dh d f) (p'.dh d f')
  dhL (d) {f f'} : c.Layer f f' → c.Layer (p.dhL d f) (p'.dhL d f')
  dq {f f'} : c.Layer f f' → c.Layer (p.dq f) (p'.dq f')

/-- Compatibility in presence of rescaling and meridian relabel. -/
structure Scales (u : UnitsOf B') : Prop where
  patch : p'.Patch c.region
  valid : Set.MapsTo c.map c.region p.dom
  len : u.len ≠ 0
  time : u.time ≠ 0
  inv : p'.Base c.region (u.J * u.Ji) 1
  dt_J : p'.Base c.region (p'.dt u.J) 0
  da_J : p'.Base c.region (p'.da u.J) 0
  da_shift : p'.Base c.region (p'.da u.shift) 0
  dt {f f'} : c.Base f f' → c.Base (p.dt f) (u.time⁻¹ • p'.dt f')
  dx {f f'} : c.Base f f' → c.Base (p.dx f) (u.Ji * p'.dx f')
  da {f f'} : c.Base f f' → c.Base (p.da f) (p'.da f')
  dtL {f f'} : c.Layer f f' → c.Layer (p.dtL f) (u.time⁻¹ • p'.dtL f')
  dxL {f f'} : c.Layer f f' → c.Layer (p.dxL f) (p'.lift u.Ji * p'.dxL f')
  daL {f f'} : c.Layer f f' → c.Layer (p.daL f) (p'.daL f')
  dq {f f'} : c.Layer f f' → c.Layer (p.dq f) (p'.dq f')

end Pull

end Change

/-!
## Local relations for equation transfer

Calculus with `Pull.Base` and `Pull.Layer`. We include rules for combining
terms while keeping track of scale factors; for example, a weighted product
can combine

    f ~ α • (w * f')    g ~ β • g'

to get

    f * g ~ (α*β) • (w * (f'*g')).

The scalars track length and time; the weight can represent meridian
coordinate change.
-/

namespace Pull

variable [Scale]

/-! ### Rules with weights

For both relations we derive the same rules for keeping track of
weights, just using stability under the ring operations.
-/

section

variable {A A' : Type} [CommRing A] [CommRing A']

class Stable (rel : A → A' → Prop) : Prop where
  add {f g f' g'} : rel f f' → rel g g' → rel (f + g) (f' + g')
  sub {f g f' g'} : rel f f' → rel g g' → rel (f - g) (f' - g')
  mul {f g f' g'} : rel f f' → rel g g' → rel (f * g) (f' * g')

variable [Algebra 𝓒 A'] {rel : A → A' → Prop} [Stable rel] {f g : A} {f' g' : A'}

-- Combine: unweighted (U), scaled by α (S), or scaled with weight w (W).

variable {α β : 𝓒} {w : A'}

lemma addS (hf : rel f (α • f')) (hg : rel g (α • g')) :
    rel (f + g) (α • (f' + g')) := by rw [smul_add]; exact Stable.add hf hg

lemma addW (hf : rel f (α • (w * f'))) (hg : rel g (α • (w * g'))) :
    rel (f + g) (α • (w * (f' + g'))) := by rw [mul_add]; exact addS hf hg

lemma subS (hf : rel f (α • f')) (hg : rel g (α • g')) :
    rel (f - g) (α • (f' - g')) := by rw [smul_sub]; exact Stable.sub hf hg

lemma subW (hf : rel f (α • (w * f'))) (hg : rel g (α • (w * g'))) :
    rel (f - g) (α • (w * (f' - g'))) := by rw [mul_sub]; exact subS hf hg

lemma mulSS (hf : rel f (α • f')) (hg : rel g (β • g')) :
    rel (f * g) ((α * β) • (f' * g')) := by
  rw [← smul_mul_smul_comm]
  exact Stable.mul hf hg

lemma mulSW (hf : rel f (α • f')) (hg : rel g (β • (w * g'))) :
    rel (f * g) ((α * β) • (w * (f' * g'))) := by rw [mul_left_comm w]; exact mulSS hf hg

lemma mulWS (hf : rel f (α • (w * f'))) (hg : rel g (β • g')) :
    rel (f * g) ((α * β) • (w * (f' * g'))) := by rw [← mul_assoc w]; exact mulSS hf hg

lemma mulSU (hf : rel f (α • f')) (hg : rel g g') :
    rel (f * g) (α • (f' * g')) := by rw [← smul_mul_assoc]; exact Stable.mul hf hg

lemma mulUW (hf : rel f f') (hg : rel g (β • (w * g'))) :
    rel (f * g) (β • (w * (f' * g'))) := by
  rw [mul_left_comm w, ← mul_smul_comm]; exact Stable.mul hf hg

lemma normSq {v v'} (h : Trip.Rel rel v (α • v')) :
    rel v.square ((α * α) • v'.square) := by
  simp only [Trip.square, sq]
  exact addS (addS (mulSS h.r h.r) (mulSS h.z h.z)) (mulSS h.a h.a)

end

variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
variable {X' B' L' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing L'] [NormedAlgebra 𝓒 L'] [NormedCommRing E'] [NormedAlgebra 𝓒 E']
variable {p : Page X B L E} {p' : Page X' B' L' E'} {s : Set X}
  {c : Pull p p'}

private abbrev origin (c : Pull p p') (x : X') : B →+* E' :=
  (c.read x).toRingHom.comp (p.ev (c.map x))

private abbrev originL (c : Pull p p') (x : X') (b : Block) (i : Strip) (y q : 𝓡) : L →+* E' :=
  (c.read x).toRingHom.comp (p.lev (c.map x) b i y q)

namespace Base

variable {f g : B} {f' g' : B'}

lemma trans (h : c.Base f f') (k : p'.Base c.region f' g') : c.Base f g' :=
  fun x hx => (h x hx).trans (k x hx)

lemma right (h : c.Base f f') (e : f' = g') : c.Base f g' := e ▸ h

lemma pass (hf : c.Base f f') (hg : c.Base g g') (hm : Set.MapsTo c.map c.region s)
    (h : p.Base s f g) : p'.Base c.region f' g' :=
  fun x hx => by
    rw [← hf x hx, ← hg x hx, h _ (hm hx)]

lemma zero : c.Base 0 0 :=
  fun x _ => ReadPair.zero (r := c.origin x)

lemma add (hf : c.Base f f') (hg : c.Base g g') : c.Base (f + g) (f' + g') :=
  fun x hx =>
    ReadPair.add (r := c.origin x) (hf x hx) (hg x hx)

lemma sub (hf : c.Base f f') (hg : c.Base g g') : c.Base (f - g) (f' - g') :=
  fun x hx =>
    ReadPair.sub (r := c.origin x) (hf x hx) (hg x hx)

lemma mul (hf : c.Base f f') (hg : c.Base g g') : c.Base (f * g) (f' * g') :=
  fun x hx =>
    ReadPair.mul (r := c.origin x) (hf x hx) (hg x hx)

lemma neg (hf : c.Base f f') : c.Base (-f) (-f') :=
  fun x hx =>
    ReadPair.neg (r := c.origin x) (hf x hx)

lemma smul [TopologicalSpace X] [TopologicalSpace X'] [p.Sound] [p'.Sound]
    (hf : c.Base f f') (z : 𝓒) : c.Base (z • f) (z • f') :=
  fun x hx => by rw [p.ev_smul, map_smul, p'.ev_smul, hf x hx]

end Base

namespace Layer

variable {f g : L} {f' g' : L'}

lemma trans (h : c.Layer f f') (k : p'.Layer c.region f' g') : c.Layer f g' :=
  fun x hx b i y hy q hq => (h x hx b i y hy q hq).trans (k x hx b i y hy q hq)

lemma right (h : c.Layer f f') (e : f' = g') : c.Layer f g' := e ▸ h

lemma pass (hf : c.Layer f f') (hg : c.Layer g g') (hm : Set.MapsTo c.map c.region s)
    (h : p.Layer s f g) : p'.Layer c.region f' g' :=
  fun x hx b i y hy q hq => by
    rw [← hf x hx b i y hy q hq, ← hg x hx b i y hy q hq, h _ (hm hx) b i y hy q hq]

lemma zero : c.Layer 0 0 :=
  fun x _ b i y _ q _ => ReadPair.zero (r := c.originL x b i y q)

lemma one : c.Layer 1 1 :=
  fun x _ b i y _ q _ => ReadPair.one (r := c.originL x b i y q)

lemma add (hf : c.Layer f f') (hg : c.Layer g g') : c.Layer (f + g) (f' + g') :=
  fun x hx b i y hy q hq =>
    ReadPair.add (r := c.originL x b i y q) (hf x hx b i y hy q hq) (hg x hx b i y hy q hq)

lemma sub (hf : c.Layer f f') (hg : c.Layer g g') : c.Layer (f - g) (f' - g') :=
  fun x hx b i y hy q hq =>
    ReadPair.sub (r := c.originL x b i y q) (hf x hx b i y hy q hq) (hg x hx b i y hy q hq)

lemma mul (hf : c.Layer f f') (hg : c.Layer g g') : c.Layer (f * g) (f' * g') :=
  fun x hx b i y hy q hq =>
    ReadPair.mul (r := c.originL x b i y q) (hf x hx b i y hy q hq) (hg x hx b i y hy q hq)

end Layer

instance : Stable c.Base := ⟨Base.add, Base.sub, Base.mul⟩

instance : Stable c.Layer := ⟨Layer.add, Layer.sub, Layer.mul⟩

variable {i o : B} {f : L} {i' o' : B'} {f' : L'}

lemma site (hi : c.Base i i') (hf : c.Layer f f') (ho : c.Base o o')
    {x} (hx : x ∈ c.region) (a) :
    c.read x (p.site (c.map x) a (i, f, o)) = p'.site x a (i', f', o') := by
  cases a with
  | inner => exact hi x hx
  | outer => exact ho x hx
  | layer b j y hy q hq => exact hf x hx b j y hy q hq

lemma joins (hm : Set.MapsTo c.map c.region s)
    (hi : c.Base i i') (hf : c.Layer f f') (ho : c.Base o o')
    (h : p.Joins s i f o) : p'.Joins c.region i' f' o' :=
  Page.joins_of_link fun _ hx a b l => by
    rw [← site hi hf ho hx a, ← site hi hf ho hx b, h.link (hm hx) l]

variable [TopologicalSpace X] [TopologicalSpace X'] [p.Sound] [p'.Sound]

lemma Base.lift (h : c.Base i i') (hm : Set.MapsTo c.map c.region p.dom)
    (hs : c.region ⊆ p'.dom) : c.Layer (p.lift i) (p'.lift i') :=
  fun _ hx _ _ _ hy _ hq => by
    rw [p.lev_lift _ _ _ (hm hx) hy hq, p'.lev_lift _ _ _ (hs hx) hy hq, h _ hx]

lemma pitch : c.Layer p.pitch p'.pitch :=
  fun _ _ _ _ _ _ _ _ => by rw [p.lev_pitch, p'.lev_pitch, AlgHom.commutes]

end Pull

/-! ## Local cancellation -/

namespace Page

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
  {p : Page X B L E} {s t : Set X}

lemma Base.cancel_smul {f g : B} {α : 𝓒} (ha : α ≠ 0)
    (h : p.Base s (α • f) (α • g)) : p.Base s f g := by
  simpa only [inv_smul_smul₀ ha] using h.smul α⁻¹

lemma Base.cancel_mul {a b f g : B} (hi : p.Base s (b * a) 1)
    (h : p.Base s (a * f) (a * g)) : p.Base s f g := by
  have e (x : B) : p.Base s (b * (a * x)) x :=
    ((hi.mul .refl).left (mul_assoc b a x)).right (one_mul _)
  exact (e f).symm.trans ((.mul .refl h : p.Base s (b * _) _).trans (e g))

lemma Layer.cancel_smul {f g : L} {α : 𝓒} (ha : α ≠ 0)
    (h : p.Layer s (α • f) (α • g)) : p.Layer s f g := by
  simpa only [inv_smul_smul₀ ha] using h.smul α⁻¹

lemma Layer.cancel_mul {a b f g : L} (hi : p.Layer s (b * a) 1)
    (h : p.Layer s (a * f) (a * g)) : p.Layer s f g := by
  have e (x : L) : p.Layer s (b * (a * x)) x :=
    ((hi.mul .refl).left (mul_assoc b a x)).right (one_mul _)
  exact (e f).symm.trans ((.mul .refl h : p.Layer s (b * _) _).trans (e g))

variable [TopologicalSpace X] [NormedAlgebra 𝓒 E] [p.Sound]

lemma Joins.cancel_smul {i o : B} {f : L} {α : 𝓒} (ha : α ≠ 0)
    (h : p.Joins s (α • i) (α • f) (α • o)) : p.Joins s i f o := by
  simpa only [inv_smul_smul₀ ha] using h.smul α⁻¹

end Page

/-!
## Geometry

We compare positions by pure length scaling; the volume Jacobian is
most easily compared in terms of meridian derivatives of positions,
so we never have to track separately all the terms from differentiating
the change in reference height. Flux across a graph similarly.
-/

open ContinuousLinearMap renaming map_add → c_add, map_sub → c_sub, map_smul → c_smul

namespace Wall

variable [Scale] {A : Type} [NormedCommRing A] [NormedAlgebra 𝓒 A]
  (w : Wall A) (dx : A →L[𝓒] A) (hd : ∀ f g, dx (f * g) = dx f * g + f * dx g)
include hd

lemma dx_r (h : A) : dx (w.r h) = w.er dx h + dx h * w.nr := by
  rw [r, er, c_add, hd, add_comm (dx h * _), ← add_assoc]

lemma dx_z (h : A) : dx (w.z h) = w.ez dx h + dx h * w.nz := by
  rw [z, ez, c_add, hd, add_comm (dx h * _), ← add_assoc]

lemma g_det (h : A) : w.g dx h = w.nr * dx (w.z h) - w.nz * dx (w.r h) := by
  rw [dx_r _ _ hd, dx_z _ _ hd, g]; ring

lemma flux_graph (da : A → A) (h : A) (v : Trip A) :
    w.flux dx da h v =
      w.r h * (dx (w.z h) * v.r - dx (w.r h) * v.z) - w.g dx h * v.a * da h := by
  rw [flux, fluxH, fluxX, fluxA, dx_r _ _ hd, dx_z _ _ hd]
  ring

end Wall

namespace Pull

variable [Scale]
variable {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E] [NormedAlgebra 𝓒 E]
variable {X' B' L' E' : Type} [NormedCommRing B'] [NormedAlgebra 𝓒 B']
  [NormedCommRing L'] [NormedAlgebra 𝓒 L'] [NormedCommRing E'] [NormedAlgebra 𝓒 E']
variable {p : Page X B L E} {p' : Page X' B' L' E'} {s : Set X}
  {c : Pull p p'}

variable {w : Wall B} {w' : Wall B'} {u : UnitsOf B'}

private lemma pos_aux {A : Type} [CommRing A] [Algebra 𝓒 A] (z : 𝓒) (d r n h : A) :
    z • r - d * n + (z • h + d) * n = z • (r + h * n) := by
  rw [add_mul, smul_add, smul_mul_assoc, add_comm _ (d * n), ← add_assoc, sub_add_cancel]

lemma WallRel.r (hw : c.WallRel w (u.wall w')) {h h'} (hh : c.Base h (u.height h')) :
    c.Base (w.r h) (u.len • w'.r h') :=
  (hw.R.add (hh.mul hw.nr)).right (pos_aux u.len u.shift w'.R w'.nr h')

lemma WallRel.z (hw : c.WallRel w (u.wall w')) {h h'} (hh : c.Base h (u.height h')) :
    c.Base (w.z h) (u.len • w'.z h') :=
  (hw.Z.add (hh.mul hw.nz)).right (pos_aux u.len u.shift w'.Z w'.nz h')

namespace Scales

variable [TopologicalSpace X'] (hc : c.Scales u)
include hc

lemma speed : u.speed ≠ 0 := mul_ne_zero hc.len (inv_ne_zero hc.time)

variable {α : 𝓒}

lemma dtS {f f'} (hf : c.Base f (α • f')) :
    c.Base (p.dt f) ((α * u.time⁻¹) • p'.dt f') :=
  (hc.dt hf).right (by rw [c_smul, smul_smul, mul_comm u.time⁻¹])

lemma dxS {f f'} (hf : c.Base f (α • f')) :
    c.Base (p.dx f) (α • (u.Ji * p'.dx f')) :=
  (hc.dx hf).right (by rw [c_smul, mul_smul_comm])

lemma dtLS {f f'} (hf : c.Layer f (α • f')) :
    c.Layer (p.dtL f) ((α * u.time⁻¹) • p'.dtL f') :=
  (hc.dtL hf).right (by rw [c_smul, smul_smul, mul_comm u.time⁻¹])

lemma dxLS {f f'} (hf : c.Layer f (α • f')) :
    c.Layer (p.dxL f) (α • (p'.lift u.Ji * p'.dxL f')) :=
  (hc.dxL hf).right (by rw [c_smul, mul_smul_comm])

lemma daLS {f f'} (hf : c.Layer f (α • f')) :
    c.Layer (p.daL f) (α • p'.daL f') :=
  (hc.daL hf).right (by rw [c_smul])

lemma dqS {f f'} (hf : c.Layer f (α • f')) :
    c.Layer (p.dq f) (α • p'.dq f') :=
  (hc.dq hf).right (by rw [c_smul])

lemma da_height {h h'} (hh : c.Base h (u.height h')) :
    c.Base (p.da h) (u.len • p'.da h') := by
  refine (hc.da hh).trans ?_
  rw [UnitsOf.height, c_add, c_smul]
  exact ((Page.Base.add .refl hc.da_shift).right (add_zero _))

/-! ## Rims -/

variable [TopologicalSpace X] [p.Sound] [p'.Sound]

section

variable (hw : c.WallRel w (u.wall w')) {h : B} {h' : B'}
  (hh : c.Base h (u.height h')) {v : Trip B} {v' : Trip B'}
include hw hh

lemma g : c.Base (w.g p.dx h) (u.len • (u.Ji * w'.g p'.dx h')) := by
  rw [Wall.g_det _ _ p.dx_mul, Wall.g_det _ _ p'.dx_mul]
  exact subW (mulUW hw.nr (hc.dxS (hw.z hh))) (mulUW hw.nz (hc.dxS (hw.r hh)))

lemma flux (hv : c.TripB v (u.speed • v')) :
    c.Base (w.flux p.dx p.da h v)
      ((u.len * (u.len * u.speed)) • (u.Ji * w'.flux p'.dx p'.da h' v')) := by
  rw [Wall.flux_graph _ _ p.dx_mul, Wall.flux_graph _ _ p'.dx_mul]
  have r := hw.r hh
  refine subW (mulSW r (subW (mulWS (hc.dxS (hw.z hh)) hv.r)
    (mulWS (hc.dxS r) hv.z))) ?_
  rw [mul_comm u.len (_ * _)]
  exact mulWS (mulWS (hc.g hw hh) hv.a) (hc.da_height hh)

lemma kin (hv : c.TripB v (u.speed • v')) :
    c.Base (p.kin w h v)
      ((u.len * (u.len * u.speed)) • (u.Ji * p'.kin w' h' v')) := by
  apply subW (hc.flux hw hh hv)
  apply hc.flux hw hh
  exact ⟨hc.dtS (hw.r hh), hc.dtS (hw.z hh), Base.zero.right (smul_zero _).symm⟩

lemma bern (hv : c.TripB v (u.speed • v'))
    {φ φ'} (hp : c.Base φ ((u.len * u.speed) • φ')) :
    c.Base (p.bern w h φ v) (u.speed ^ 2 • p'.bern w' h' φ' v') := by
  have hdt : c.Base (-p.dt φ) ((u.speed * u.speed) • (-p'.dt φ')) :=
    (hc.dtS hp).neg.right (by rw [mul_right_comm, smul_neg]; rfl)
  rw [sq]
  have hR := mulSS hv.r (hc.dtS (hw.r hh))
  have hZ := mulSS hv.z (hc.dtS (hw.z hh))
  exact subS (addS (addS hdt hR) hZ) (((normSq hv).smul _).right (smul_comm _ _ _))

end

/-- Kinematic and Bernoulli conditions in new units and coordinates. -/
theorem meets (hm : Set.MapsTo c.map c.region s)
    (hw : c.WallRel w (u.wall w')) {r r'} (hr : c.RimRel r (u.rim r'))
    {φ φ'} (hp : c.Base φ ((u.len * u.speed) • φ'))
    {v v'} (hv : c.TripB v (u.speed • v'))
    (h : p.Meets s w r φ v) : p'.Meets c.region w' r' φ' v' where
  pressure := .cancel_smul (pow_ne_zero 2 hc.speed)
    (hr.p.pass (hc.bern hw hr.h hv hp) hm h.pressure)
  kin := .cancel_mul hc.inv <| .cancel_smul (mul_ne_zero hc.len (mul_ne_zero hc.len hc.speed))
    ((hc.kin hw hr.h hv).pass (.right .zero (by rw [mul_zero, smul_zero])) hm h.kin)

/-! ## Geometry in layer -/

lemma lift {f f'} (hf : c.Base f f') : c.Layer (p.lift f) (p'.lift f') :=
  hf.lift hc.valid hc.patch.sub

omit [TopologicalSpace X] [p.Sound] in
lemma invL : p'.Layer c.region (p'.lift u.J * p'.lift u.Ji) 1 := by
  simpa only [p'.lift_mul, p'.lift_one] using hc.inv.lift hc.patch.sub

omit [TopologicalSpace X] [p.Sound] in
lemma dq_height {h h'} (hh : c.Layer h ((u.via p'.lift).height h')) :
    c.Layer (p.dq h) (u.len • p'.dq h') := by
  change c.Layer _ (u.len • _ + p'.lift u.shift) at hh
  exact (hc.dq hh).right (by rw [c_add, c_smul, p'.dq_lift, add_zero])

variable (hw : c.WallRel w (u.wall w')) {h : L} {h' : L'}
  (hh : c.Layer h ((u.via p'.lift).height h'))
include hh

private lemma pos {r r' n n'} (hr : c.Base r (u.len • r' - u.shift * n')) (hn : c.Base n n') :
    c.Layer (p.lift r + h * p.lift n) (u.len • (p'.lift r' + h' * p'.lift n')) := by
  have ht := hc.lift hr
  rw [c_sub, c_smul, p'.lift_mul] at ht
  exact (ht.add (hh.mul (hc.lift hn))).right
    (pos_aux u.len (p'.lift u.shift) (p'.lift r') (p'.lift n') h')

include hw

lemma r : c.Layer (p.r w h) (u.len • p'.r w' h') :=
  hc.pos hh hw.R hw.nr

lemma z : c.Layer (p.z w h) (u.len • p'.z w' h') :=
  hc.pos hh hw.Z hw.nz

lemma gL : c.Layer ((p.wall w).g p.dxL h)
    (u.len • (p'.lift u.Ji * (p'.wall w').g p'.dxL h')) := by
  rw [Wall.g_det _ _ p.dxL_mul, Wall.g_det _ _ p'.dxL_mul]
  exact subW (mulUW (hc.lift hw.nr) (hc.dxLS (hc.z hw hh)))
    (mulUW (hc.lift hw.nz) (hc.dxLS (hc.r hw hh)))

lemma jac : c.Layer ((p.wall w).jac p.dxL h)
    ((u.len * u.len) • (p'.lift u.Ji * (p'.wall w').jac p'.dxL h')) :=
  mulSW (hc.r hw hh) (hc.gL hw hh)

end Scales
end Pull

end HarmonicTransfer.FiberEquations

end

end OAI.MathematicalPhysics.NavierStokes
