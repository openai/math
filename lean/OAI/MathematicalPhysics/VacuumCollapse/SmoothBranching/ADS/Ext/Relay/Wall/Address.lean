module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Trench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Looking up the wall label

A wall strip chart is projected to spacetime, with a left inverse (up to the
longitude deck action). To actually use inverse labels we need some control
on them. This includes analyticity radii; here a subtlety is that the strip has
a very small transverse dimension. We'll also need renderings on the real
side to produce zoom quantities at arbitrary scales. We formulate these results
for a tapered wall lookup function (`seal`).

At the joins to the pole layer we also read the wall direction, the depth in
the wall, and a depth normal. We choose the normal carefully for second-order
control, using the mixed second derivative estimates available. This avoids
requiring one more derivative of curvature.

These constructions are based solely on a trajectory chart estimated as in
`Course.Ready`; see also ADS rgeo (wall pencils and communication under
polar relays).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open Set

namespace Address

/-! ## Quantities to read -/

/-- Lookup (signal, aperture, angular time). -/
abbrev Seal (A : Type) := A × A × A

/-- Data for the conduit: depth, normal, heading. -/
abbrev Sparks (A : Type) := A × Pt A × Pole.V2 A

structure Printer where
  «seal» [Zoom] (p s : K) (e : Bool) (c : Course K) : Pt K → Seal K
  sealRaw (τ p s : ℝ) (e : Bool) (c : Course ℝ) : Pt ℝ → Seal ℝ
  sparks [Zoom] (p : K) (w : Copy) (c : Course K) : Pt K → Sparks K
  sparksRaw (τ p : ℝ) (w : Copy) (c : Course ℝ) : Pt ℝ → Sparks ℝ

def copy (m : Bool) : Copy := if m then .minus else .plus

def toCable {A : Type} (g : Copy → Pt A → Sparks A) : Pole.Conduit A where
  w m b := (g (copy m) b).1
  F m b := (g (copy m) b).2.1
  H m b := (g (copy m) b).2.2

def Printer.cable [Zoom] (f : Printer) (p : K) (c : Copy → Course K) : Pole.Conduit K :=
  toCable fun w => f.sparks p w (c w)

def Printer.cableRaw (f : Printer) (τ p : ℝ) (c : Copy → Course ℝ) : Pole.Conduit ℝ :=
  toCable fun w => f.sparksRaw τ p w (c w)

variable [Zoom]

/-! ## Lookup predicates -/

/-- Through zoom assertions, errors are very small in terms of the fixed
grain. The second accuracy tier is also compared with photon width. -/
def Fit (p s : K) (w : Copy) (c : Course K) : Prop :=
  0 < s ∧ s ≤ 1 ∧ ∃ err tiny, c.Ready p w err tiny ∧
    err ∈ Icc 0 (p ^ 1000) ∧ tiny ∈ Icc 0 (p ^ 1000 * s ^ 10)

/-- Physical to state coordinates. -/
def frame (s : K) (e : Bool) (x : Pt K) : State K :=
  (flip e x 0, (AxK.srad x)⁻¹ • ksp (flip e x), (AxK.srad x - 3) / s)

/-- Useful inset with exact parameters. -/
def inset (p : K) : Set (Param K) :=
  {z | z.1 1 ∈ Icc (0.10 * p) (1.10 * p) ∧ |z.2| ≤ 1.153}

def core (p : K) : Set (Param K) :=
  {z | z.1 1 ∈ Icc (0.085 * p) (1.115 * p) ∧ |z.2| ≤ 1.155}

open Ops in
/-- Explicit taper for the lookup data in the rim. Although we keep
the labels exact on the whole support of the signal, they must also
taper, a little further out. -/
def formula {A : Type} [Field A] [Ops A] (p a t : A) : Seal A :=
  let wave (l u r : A) :=
    rise (1000 * (a / p - l)) * rise (1000 * (u - a / p)) *
      rise (10000 * (r + t)) * rise (10000 * (r - t))
  let q := wave 0.085 1.115 1.155
  (wave 0.090 1.110 1.154, q * a, q * t)

/-- Chart fee through one parameter. Spectator scalar `v` and
parameter `z` can change on the disc. -/
def Fee (c : K → Course K) (T : ℝ) (v : K) (z : Param K) : Prop :=
  Hol (Function.uncurry c) (disc T (v, z)) ∧
    MapsTo (Function.uncurry c) (disc T (v, z)) (disc T (c v z))

/-- Pace in normalized coordinates. -/
def pace (s : K) (e : Bool) (T : ℝ) (x : K × Pt K) : Set (K × Pt K) :=
  {y | High T (y.1 - x.1) ∧ High T (frame s e y.2 - frame s e x.2)}

/-- Local analytic inverse. -/
structure Decoder (p s : K) (e : Bool) (c : K → Course K) (T : ℝ)
    (v : K) (z : Param K) (g : K × Pt K → Param K) : Prop where
  pose {y} : y ∈ pace s e T (v, (c v).place s e z) →
    g y ∈ Course.sheet p ∧ (c y.1).place s e (g y) = y.2
  center : g (v, (c v).place s e z) = z
  hol : Hol g (pace s e T (v, (c v).place s e z))
  into : MapsTo g (pace s e T (v, (c v).place s e z)) (disc T z)

/-! ## Physical laws -/

/-- Physical queries near a pose; convenient frame facts. -/
structure Lens (s : K) (e : Bool) (x : Pt K) : Prop where
  rad : AxK.srad x ∈ Icc 2 4
  hol : Hol (frame s e) (disc 0 x)
  left : flip e (cart s (frame s e x)) = x
  dif (u) :
    let dr := AxK.sdir x ⬝ᵥ ksp u
    difZ (frame s e) x u =
      (flip e u 0,
        (AxK.srad x)⁻¹ • (ksp (flip e u) - dr • (frame s e x).2.1),
        dr / s)
  motion {y : Pt K} :
    |(AxK.srad y - 3) / s - (AxK.srad x - 3) / s| ≤ 1 →
    size (frame s e y - frame s e x) ≤ 10 * (size (y - x) +
      |(AxK.srad y - 3) / s - (AxK.srad x - 3) / s|)
  finer {T a : ℝ} : 0 ≤ T → 0 ≤ a → Low a s →
    MapsTo (frame s e) (disc (T + a) x) (disc T (frame s e x))
  coarser {T : ℝ} {y : Pt K} :
    0 ≤ T → High T (frame s e y - frame s e x) → High T (y - x)

/-- Laws at a pose and its chart coordinates. -/
structure Pose (f : Printer) (p s : K) (e : Bool) (c : Course K) (z : Param K) : Prop where
  lens : Lens s e (c.place s e z)
  frame_eq : frame s e (c.place s e z) = c z
  hol : HolAt (c.place s e) z
  dif (u) : difZ (frame s e) (c.place s e z) (difZ (c.place s e) z u) =
    difZ c z u
  moving (v) : ∃ u, difZ (c.place s e) z u = v ∧
    difZ c z u = difZ (frame s e) (c.place s e z) v
  motion {y : Pt K} : size (frame s e y - c z) ≤ p ^ 25 →
    ∃ z', c.place s e z' = y ∧ size (z' - z) ≤ size (frame s e y - c z) / p ^ 6
  lookup : f.seal p s e c (c.place s e z) = formula p (z.1 1) z.2
  signal : (f.seal p s e c (c.place s e z)).1 ≠ 0 →
    (f.seal p s e c (c.place s e z)).2 = (z.1 1, z.2)
  full : z ∈ inset p → f.seal p s e c (c.place s e z) = (1, z.1 1, z.2)
  dif_full : z ∈ inset p → ∀ u,
    difZ (f.seal p s e c) (c.place s e z) (difZ (c.place s e) z u) = (0, u.1 1, u.2)

/-- Fixed-course law and rendering. The scale `τ` in the lookup
renderer costs only a positive price, even without a width. -/
structure Span (f : Printer) (p s : K) (e : Bool) (c : Course K) : Prop where
  pose {z} : z ∈ Course.sheet p → Pose f p s e c z
  bound (x) : (f.seal p s e c x).1 ∈ Icc 0 1
  find {x} : f.seal p s e c x ≠ 0 → ∃ z ∈ core p, c.place s e z = x
  lifts : Lifts (f.seal p s e c)
  hol (x) : HolAt (f.seal p s e c) x
  width {T a : ℝ} : 0 ≤ T → 0 ≤ a → Low a s →
    (∀ z ∈ Course.sheet p, Hol c (disc T z)) →
    ∀ x, Hol (f.seal p s e c) (disc (T + a) x)
  link {r : Hy (Course ℝ)} {τ P S : Hy ℝ} {ξ : K} {d : ℝ} :
    c.Link p r → Reads p P → Reads s S → Reads ξ τ → ExactPrice d ξ → 0 < d →
    Models (f.seal p s e c) (f.sealRaw τ P S e r)

/-- Joint spectator laws; in particular, there is no extra price of
inversion on the normalized disc. -/
structure Sweep (f : Printer) (p s : K) (e : Bool) (c : K → Course K) : Prop where
  decoder {v z T} : z ∈ core p → 0 ≤ T → Fee c T v z →
    ∃ g, Decoder p s e c T v z g
  wet {v z T} : z ∈ core p → 0 ≤ T → Fee c T v z →
    Hol (fun x => f.seal p s e (c x.1) x.2) (pace s e T (v, (c v).place s e z))
  lifts : LiftsOn (Function.uncurry c) {q | q.2 ∈ band p} →
    Lifts (fun x : K × Pt K => f.seal p s e (c x.1) x.2)
  width {T a : ℝ} : 0 ≤ T → 0 ≤ a → Low a s →
    (∀ v, ∀ z ∈ Course.sheet p, Fee c T v z) →
    ∀ x, Hol (fun y : K × Pt K => f.seal p s e (c y.1) y.2) (disc (T + a) x)

/-! ## Trench -/

def cape (p s : K) (e : Bool) : Pole.Bay K := ⟨s, p, K.sqrt p, e⟩

def inlet (p s : K) (e : Bool) (c : Course K) (b : Pt K) (z : Param K) : Prop :=
  c.place s e z = (cape p s e).cart Pole.gloss b

section
variable {A : Type} [Field A] [Ops A]
open Ops

/-- Secant factor. -/
def sec (p : A) (y : Pole.V2 A) : A :=
  sqrt (1 + (p • y) ⬝ᵥ (p • y))

def level (p : A) (b : Pt A) : State A :=
  (b 0, (sec p (Pole.y b))⁻¹ • ![p * b 2, p * b 3, 1],
    Pole.rp + sqrt p * p * b 1)

/-- Push forward a variation of the chart to a change
in normalized trench coordinates. -/
def express (p : A) (y : Pole.V2 A) (k : State A) : Pt A :=
  Pole.put k.1 (k.2.2 / (sqrt p * p))
    ((sec p y / p) • (![k.2.1 0, k.2.1 1] - (k.2.1 2 * p) • y))

def minor (i j k : Fin 4) (t x u : Pt A) : A :=
  t i * (x j * u k - x k * u j) +
    t j * (x k * u i - x i * u k) +
    t k * (x i * u j - x j * u i)

def cofactor (t x u : Pt A) : Pt A :=
  ![minor 1 2 3 t x u, -minor 0 2 3 t x u, minor 0 1 3 t x u, -minor 0 1 2 t x u]

def across (p : A) (y : Pole.V2 A) (k : State A) : Pt A :=
  (10000 * (sqrt p * p)) • express p y k

/-- Depth normal: dual to three controlled columns. -/
def normal (p : A) (y : Pole.V2 A)
    (speed yaw time : State A) : Pt A :=
  cofactor (express p y time) (across p y speed) (express p y yaw)

/-- Heading in projection to pole-base coordinates. -/
def heading (p : A) (y : Pole.V2 A) (speed : State A) : Pole.V2 A :=
  let v := p • Pole.y (express p y speed)
  (sqrt (v ⬝ᵥ v))⁻¹ • v

end

/-- Trench formulas through a wall label. These are normalized
cap coordinates (`b`), not physical coordinates. -/
structure Through (f : Printer) (p s : K) (e : Bool) (w : Copy)
    (c : Course K) (b : Pt K) (z : Param K) : Prop where
  state : c z = level p b
  inset : z ∈ Address.inset p
  close : |z.1 1 / p - Pole.a b| ≤ 0.00001
  depth : (f.sparks p w c b).1 = (z.1 1 - low p w) / p
  F : (f.sparks p w c b).2.1 =
    normal p (Pole.y b) (c.speed z) (difZ c z (axis 0)) (difZ c z (axis 2))
  H : (f.sparks p w c b).2.2 = heading p (Pole.y b) (c.speed z)
  date : (c.speed z).1 ∈ Icc 4 6
  R : (c.speed z).2.2 ∈ Icc 0.000001 0.01
  cap (u) :
    let B := cape p s e
    difZ (B.cap Pole.gloss) (B.cart Pole.gloss b) (difZ (c.place s e) z u) =
      express p (Pole.y b) (difZ c z u)
  aim : ∃ m ∈ Icc (0.9 : K) 1.1,
    p • Pole.y (express p (Pole.y b) (c.speed z)) =
      m • (f.sparks p w c b).2.2 ∧
    difZ (c.place s e) z (0, 1) =
      (cape p s e).velocity Pole.gloss b
        (Pole.put (c.speed z).1 (s * (c.speed z).2.2)
          (m • (f.sparks p w c b).2.2))

/-- Fixed-course conduit laws. -/
structure Transmission (f : Printer) (p s : K) (e : Bool) (w : Copy)
    (c : Course K) : Prop where
  enter {b} : b ∈ Pole.trench → ∃ z ∈ inset p, inlet p s e c b z
  through {b z} : b ∈ Pole.trench → z ∈ Course.sheet p →
    inlet p s e c b z → Through f p s e w c b z
  render {d} {r : Hy (Course ℝ)} {τ P : Hy ℝ} {ξ : K} :
    0 < d → (∀ z ∈ Course.sheet p, Hol c (disc d z)) →
    c.Link p r → Reads p P → Reads ξ τ → ExactPrice d ξ →
    ModelsOn (f.sparks p w c) (f.sparksRaw τ P w r) Pole.trench

/-- Spectator pose for the conduit. -/
structure Current (f : Printer) (p s : K) (e : Bool) (w : Copy)
    (c : K → Course K) : Prop where
  lifts {T : ℝ} :
    (∀ v, ∀ z ∈ Course.sheet p, Hol (c v) (disc T z)) →
    LiftsOn (Function.uncurry c) {q | q.2 ∈ band p} →
    LiftsOn (fun y : K × Pt K => f.sparks p w (c y.1) y.2)
      {y | y.2 ∈ Pole.trench}
  wet {b v z T} :
    b ∈ Pole.trench → z ∈ Course.sheet p → inlet p s e (c v) b z →
    0 ≤ T → Fee c T v z →
    Hol (fun y => f.sparks p w (c y.1) y.2) (disc T (v, b))
  motion {b v z T} :
    b ∈ Pole.trench → z ∈ Course.sheet p → inlet p s e (c v) b z → 0 ≤ T →
    ∀ {v' b'}, High T (b' - b) → High T (c v' z - c v z) →
    (∀ u, size u ≤ 1 → High T (difZ (c v') z u - difZ (c v) z u)) →
    High T (f.sparks p w (c v') b' - f.sparks p w (c v) b)

/-- Comparisons at two times or for two nominations. -/
structure Drift (f : Printer) (p s : K) (e : Bool) (w : Copy)
    (c c' : Course K) : Prop where
  via {b b' z z' δ} :
    b ∈ Pole.trench → b' ∈ Pole.trench →
    z ∈ Course.sheet p → z' ∈ Course.sheet p →
    inlet p s e c b z →
    δ ≤ p ^ 30 → size (Pole.y b - Pole.y b') ≤ δ →
    |z.1 1 - z'.1 1| ≤ δ →
    size (c' z' - level p b') ≤ δ →
    (∀ u, size u ≤ 1 → size (difZ c z u - difZ c' z' u) ≤ δ) →
    size (f.sparks p w c b - f.sparks p w c' b') ≤ δ / p ^ 30
  dist {b δ} : b ∈ Pole.trench → δ ≤ p ^ 30 →
    c.Dist p c' δ → size (f.sparks p w c b - f.sparks p w c' b) ≤ δ / p ^ 30
  close {b rate} : b ∈ Pole.trench → c.Close p c' rate →
    Price rate (f.sparks p w c b - f.sparks p w c' b)

/-! ## Handbook -/

/-- Laws at acceptable grains. -/
structure Page (f : Printer) (p : K) : Prop where
  core_sheet : core p ⊆ Course.sheet p
  inset_core : inset p ⊆ core p
  span {s w c} : Fit p s w c → ∀ e, Span f p s e c
  sweep {s w c} : (∀ v, Fit p s w (c v)) → ∀ e, Sweep f p s e c
  cable {s c} : (∀ w, Fit p s w (c w)) →
    ∀ e, (f.cable p c).Good (cape p s e)
  transmit {s w c} : Fit p s w c → ∀ e, Transmission f p s e w c
  current {s w c} : (∀ v, Fit p s w (c v)) → ∀ e, Current f p s e w c
  drift {s w c c'} : Fit p s w c → Fit p s w c' → ∀ e, Drift f p s e w c c'
  level_frame {s : K} {b} :
    0 < s → s ≤ 1 → b ∈ Pole.trench →
    ∀ e, frame s e ((cape p s e).cart Pole.gloss b) = level p b

abbrev Book (f : Printer) (p : ℝ) : Prop := Page f (K.real p)

theorem Page.cableLink {f : Printer} {p s : K} {c : Copy → Course K}
    (h : Page f p) {d : ℝ} {r : Hy (Copy → Course ℝ)}
    {τ P : Hy ℝ} {ξ : K}
    (fit : ∀ w, Fit p s w (c w))
    (hd : 0 < d) (hw : ∀ w, ∀ z ∈ Course.sheet p, Hol (c w) (disc d z))
    (hr : ∀ w, (c w).Link p (r w)) (hp : Reads p P) (ht : Reads ξ τ)
    (he : ExactPrice d ξ) :
    (f.cable p c).Link (f.cableRaw τ P r) :=
  have t := fun w => (h.transmit (fit w) false).render hd (hw w) (hr w) hp ht he
  ⟨fun _ _ hb _ h => (t _ hb h).fst, fun _ _ hb _ h => (t _ hb h).snd.fst⟩

end Address

/-- What we can read off from Ready charts, uniformly in the zoom for
all sufficiently small grains. -/
class AddressBook where
  print : Address.Printer
  uniform : ∃ u : ℝ, 0 < u ∧ ∀ [Zoom] (p : ℝ), 0 < p → p ≤ u → Address.Book print p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
