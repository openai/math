module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic

/-!
# Geometry-factor probes for the exterior WKB engine

Vocabulary and criteria. Single-pen and against-earlier-pen
checks for geometry coefficients in the terminal grammar.
See `Stave.Law` (and for palettes `K.DSL.Rule`).
Here we organize admission into tests which each follow
**one** probe in spacetime-parameter space. One test family
can include:

* isotropic width probes;
* the sharper, possibly anisotropic, arcs needed to preserve
  estimates through passages near sources or vacuum overlaps;
* spikes instead of arcs in certain coordinates (to test exact
  independence in symmetric regions).

The scalar test itself can also vary: usually it's analyticity
on the positive-price disk (`arc` test). More flexibility lets
us test membership in slow-envelope classes as well.

Main definitions:

* `Weather`: family of tests; `Cue`: passes (also requiring lifts).
* `Solo`, `Cross`: single-stave and pair tests, respectively,
  **in addition to** stave and mast quality. These follow a
  single probe at a time (`Seen`, `Beat`) except for the need
  to supply a riding criterion and twist factors consistently
  across probes.

We don't ask the sector to assemble chart pushes or prove
Deck-independence of derived fields. No movability / child
clearance conditions here; those enter separately in a
terminal grammar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open DSL ZoomCalc Stave Wing
variable [Zoom]

/-! ## Tests -/

/-- Scalar test on a disk of states; usually the arc test.
`block` specifies any uniformity required of high-price
variation estimates. -/
structure Scale where
  I : Type
  dom : Set I
  o : I
  ok : (I → K) → Prop
  block : Set (Set I) := ∅

abbrev arc : Scale where
  I := K
  dom := delta
  o := 0
  ok := Arc

namespace Scale
variable (s : Scale)

def blue (f : s.I → KC) : Prop :=
  s.ok (fun i => (f i).re) ∧ s.ok (fun i => (f i).im)

/-- Variation higher than price p; uniform on blocks. -/
def Little {E : Type} [Prices E] [Sub E] (p : ℝ) (f : s.I → E) : Prop :=
  (∀ i ∈ s.dom, High p (f i - f s.o)) ∧
  ∀ B ∈ s.block, ∃ q > p, ∀ i ∈ B ∩ s.dom, Price q (f i - f s.o)

/-- Variation high relative to center value (with a fee margin). -/
def Firm (fee : ℝ) (f : s.I → K) : Prop :=
  ∃ p, ExactPrice p (f s.o) ∧ s.Little (p + fee) f

def Quiet (w : ℝ) (f : s.I → K) : Prop :=
  s.ok f ∧ s.Little w f

structure Legal : Prop where
  root : s.o ∈ s.dom
  congr {f g} : s.ok f → Set.EqOn f g s.dom → s.ok g
  const (c) : s.ok (fun _ => c)
  add {f g} : s.ok f → s.ok g → s.ok (fun i => f i + g i)
  mul {f g} : s.ok f → s.ok g → s.ok (fun i => f i * g i)
  post {w : ℝ} {u : K → KC} {f} :
    Hol u (disc w (f s.o)) → s.Quiet w f → s.blue (fun i => u (f i))

/-- Pad at a resolution accessible to standard flares.
Either too dark throughout, or passes the test with reserve. -/
def Gate (p : s.I → K) : Prop :=
  (∀ i ∈ s.dom, ¬Bright (p i)) ∨ s.Quiet 0 p

end Scale

abbrev State (ρ : Type) := (ρ → K) × K4

structure Probe (ρ : Type) where
  scale : Scale
  visit : scale.I → State ρ

abbrev Weather (ρ : Type) := Set (Probe ρ)

variable {ρ : Type}
local notation "V" => (ρ → K)

def Weather.Valid (P : Weather ρ) : Prop := ∀ a ∈ P, a.scale.Legal

abbrev ray (a : K → State ρ) : Probe ρ := ⟨arc, a⟩

def iso (r : ℝ) : Weather ρ :=
  ray '' {a | Arc a ∧ Set.MapsTo a delta (disc r (a 0))}

/-- Eligibility as a geometry coefficient. -/
structure Cue (P : Weather ρ) (f : State ρ → KC) : Prop where
  lifts : Lifts f
  passes : ∀ a ∈ P, a.scale.blue (fun i => f (a.visit i))

/-! ## Solo -/

variable (s : Scale)

/-- At a wing chart lift of each probe visit, bright throughout. -/
def Lit (x : s.I → K4) (w : s.I → Chart K) (a : s.I → Coord K) : Prop :=
  ∀ i ∈ s.dom, Bright ((w i).light (a i)) ∧ (w i).pos (a i) = x i

structure Solid (g : s.I → M4) : Prop where
  shape (j k) : s.ok (fun i => g i j k)
  det : s.Firm 0 (fun i => (g i).det)

/-- Testing pose ingredients at a portal offset; includes control
of the orthonormal frame relative to a fixed one, for arbitrary
screen divisor probes. -/
structure Focus (w : s.I → Wing K) (a : s.I → Coord K) (z : K) : Prop where
  jac : Solid s (fun i => (w i).jac z (a i))
  root : s.Firm 0 (fun i => (w i).opt z (a i) 0)
  w_ (j k) : s.ok (fun i => (w i).w z (a i) j k)
  pol (j k) : s.ok (fun i => (w i).pol z (a i) j k)
  relative : s.Little 0 (fun i => ((w s.o).pol z (a s.o))⁻¹ * (w i).pol z (a i))
  cq : s.Firm 0 (fun i =>
    let P := (w i).pol z (a i)
    pair (P * P.transpose) ((w i).q (a i).1))

/-- Left inverse coordinates of the position differential. One
can use the averaged inverse or give inverse coordinates locally
at each lift. -/
def Inverts (w : s.I → Ruling) (a : s.I → Coord K) : Prop :=
  ∃ b : s.I → K4 → Coord K,
    (∀ i ∈ s.dom, ∀ h, b i (difZ (w i).chart.pos (a i) h) = h) ∧
    (∀ h j, s.ok (fun i => (b i h).1 j)) ∧
    ∀ h, s.ok (fun i => (b i h).2)

/-- Ingredients for chart and chirp palette. -/
structure Range (W : ℝ) (w : s.I → Ruling) (a : s.I → Coord K) : Prop where
  pos (h j) : s.ok (fun i => difZ (w i).chart.pos (a i) h j)
  inv : Inverts s w a
  stretch : s.ok (fun i =>
    let p := (w i).warp
    difZ p.aff (p.bend (a i)) (0, 1))
  slope : s.Quiet W (fun i => (w i).warp.slope (a i))
  g : s.ok (fun i =>
    let p := (w i).warp
    p.g (p.bend (a i)))
  gSlope : s.Quiet W (fun i =>
    let p := (w i).warp
    difZ p.g (p.bend (a i)) (0, 1))
  plus : s.Gate (fun i =>
    let p := (w i).warp
    p.plus (p.bend (a i)))
  minus : s.Gate (fun i =>
    let p := (w i).warp
    p.minus (p.bend (a i)))

/-- Forget pose data. -/
abbrev ruling (w : Wing K) : Ruling := ⟨w.chart, w.warp⟩

structure Snap (r : Gear) (W : ℝ) (w : s.I → Wing K) (a : s.I → Coord K) : Prop where
  palette : Range s W (fun i => ruling (w i)) a
  leg : s.ok (fun i => (w i).leg ((w i).warp.bend (a i)))
  shine : s.Quiet 0 (fun i => (w i).shine (a i).1)
  canvas : s.Quiet 0 (fun i => (w i).canvas (a i))
  hinge : s.ok (fun i => (w i).hinge (a i))
  q (j k) : s.ok (fun i => (w i).q (a i).1 j k)
  p (j k) : s.ok (fun i => (w i).p (a i).1 j k)
  theta (h) : s.ok (fun i => difZ (w i).theta (a i).1 h)
  mesh (j k) : s.ok (fun i => (w i).mesh (a i).1 j k)
  mesh_det : s.Firm 0 (fun i => ((w i).mesh (a i).1).det)
  fine (h) : s.ok (fun i => difZ (w i).fine (a i).1 h)
  u (z h) : s.ok (fun i => difZ (Function.uncurry (w i).u) (z, (a i).1) h)
  skew_fst (z j) : s.ok (fun i => ((w i).skew z (a i)).1 j)
  skew_snd (z) : s.ok (fun i => ((w i).skew z (a i)).2)
  unskew_fst (z j) : s.ok (fun i => ((w i).unskew z (a i)).1 j)
  unskew_snd (z) : s.ok (fun i => ((w i).unskew z (a i)).2)
  drift (z) : s.Quiet r.cap (fun i => (w i).drift z (a i))
  pose {z} : z ∈ r.portal → Focus s w a z

/-- Conditions for a solo probe; one choice of chart
branches on a bright probe suffices. -/
structure Seen (r : Gear) (W : ℝ) (x : s.I → K4) (g : s.I → K4 → M4)
    (f : s.I → Stave K) (m : s.I → Mast) : Prop where
  nominal : Solid s (fun i => g i (x i))
  mark : s.Quiet 0 (fun i => (m i).mark (x i))
  freq : Bright ((m s.o).mark (x s.o)) →
    ∀ j, s.ok (fun i => (f i).sail.freq (x i) j)
  symbol : Bright ((m s.o).mark (x s.o)) →
    s.Firm 0 (fun i => (f i).sail.symbol (g i) (x i))
  pad (e) : s.Gate (fun i => ((f i).wing e).chart.pad (x i))
  see (e) : Bright (((f s.o).wing e).chart.pad (x s.o)) →
    ∃ a, Lit s x (fun i => ((f i).wing e).chart) a ∧ Snap s r W (fun i => (f i).wing e) a

def Solo (P : Weather ρ) (r : Gear) (W : ℝ) (g : V → K4 → M4)
    (f : V → Stave K) (m : V → Mast) : Prop :=
  ∀ a ∈ P, Seen a.scale r W (fun i => (a.visit i).2)
    (fun i => g (a.visit i).1) (fun i => f (a.visit i).1) (fun i => m (a.visit i).1)

/-- Palette-only version (for standalone palettes). -/
structure Daylight (W : ℝ) (x : s.I → K4) (r : s.I → Ruling) : Prop where
  pad : s.Gate (fun i => (r i).chart.pad (x i))
  see : Bright ((r s.o).chart.pad (x s.o)) →
    ∃ a, Lit s x (fun i => (r i).chart) a ∧ Range s W r a

def Ready (P : Weather ρ) (W : ℝ) (r : V → Ruling) : Prop :=
  ∀ a ∈ P, Daylight a.scale W (fun i => (a.visit i).2) (fun i => r (a.visit i).1)

/-! ## Pairs -/

def Clear (H : ℝ) (p : s.I → K) : Prop :=
  s.ok p ∧ s.Firm H p

/-- Test the speed only near appreciable pad. For one-probe
clearance one can entirely forget any fields away from that pad. -/
def Check (H : ℝ) (p speed : s.I → K) : Prop :=
  s.Gate p ∧ (Bright (p s.o) → Clear s H speed)

/-- Pair probe criterion; on mysteriously-changing chart
branches it is enough to pick one lift over each parameter. -/
structure Beat (r : Gear) (H : ℝ) (x : s.I → K4) (g : s.I → K4 → M4)
    (f : s.I → Stave K) (m : s.I → Mast)
    (c : s.I → Chart K) (u : s.I → K4 → K4) (ride : s.I → K4 → K) : Prop where
  wing (e) {z} : z ∈ r.band (1 / 10) (9 / 10) →
    Bright (((f s.o).wing e).chart.pad (x s.o)) →
    ∃ a, Lit s x (fun i => ((f i).wing e).chart) a ∧
      Check s H
        (fun i => (c i).pad (((f i).wing e).hit z (a i)))
        (fun i => ((f i).wing e).speed (u i) (g i) z (a i))
  sail : Bright ((m s.o).mark (x s.o)) →
    (∀ i ∈ s.dom, Bright ((c i).pad (x i)) → ride i (x i) = 1) ∨
      Check s H (fun i => (c i).pad (x i))
        (fun i => (f i).sail.speed (u i) (x i))

/-- Clearance and relative stability of a scalar speed at an
encounter. If using the first alternative one needn't check
at any offset except zero. In the second alternative it's
enough to check one period (but still check offset variations
against all nearby offsets). -/
def Gap (r : Gear) (H : ℝ) (σ : V → Coord K → K → K) (v : V) (a : Coord K) : Prop :=
  Low (300 * r.b) (σ v a 0) ∨
  ∀ z ∈ Set.Icc ((1/10) * r.port) ((9/10) * r.port),
    ∃ p ≤ 4 * r.pitch, ExactPrice p (σ v a z) ∧
      (∀ t ∈ disc r.offset z, High p (σ v a t - σ v a z)) ∧
      (∀ v' ∈ disc (998 * r.b) v, ∀ a' ∈ disc (998 * r.b) a,
        High (p + H) (σ v' a' z - σ v a z))

/-- Pair clearance against one earlier palette. In addition to
solo clearance on these probes. -/
structure Match (P : Weather ρ) (r : Gear) (H : ℝ)
    (g : V → K4 → M4) (f : V → Stave K) (m : V → Mast)
    (c : V → Chart K) (u : V → K4 → K4) (ride : V → K4 → K) : Prop where
  coeff : Cue P (fun z => ride z.1 z.2)
  decide {v x} : Bright ((c v).pad x) → Bright ((m v).mark x) →
    ride v x = 0 ∨ ride v x = 1
  holds {v x y} : (m v).Haul (c v) (ride v) x y → (m v).Afloat x ∧ ride v x = 1
  twist {k} : r.Freq k → ∃ F G, Cue P F ∧ Cue P G ∧
    ∀ ⦃v x y⦄, (m v).Haul (c v) (ride v) x y →
      (m v).tile k y = F (v, y) * G (v, x) * (m v).tile k x
  sail {v x} : Bright ((c v).pad x) → Bright ((m v).mark x) →
    ride v x = 0 → Low (r.b - r.pitch) ((f v).sail.speed (u v) x)
  gap (e) {v a} : Bright (((f v).wing e).chart.light a) →
    Bright ((c v).pad (((f v).wing e).chart.pos a)) →
    Gap r H (fun s b z => ((f s).wing e).speed (u s) (g s) z b) v a
  checks : ∀ a ∈ P \ iso (1000 * r.b), Beat a.scale r H (fun i => (a.visit i).2)
    (fun i => g (a.visit i).1) (fun i => f (a.visit i).1)
    (fun i => m (a.visit i).1) (fun i => c (a.visit i).1)
    (fun i => u (a.visit i).1) (fun i => ride (a.visit i).1)

def Cross (P : Weather ρ) (r : Gear) (H : ℝ)
    (g : V → K4 → M4) (f : V → Stave K) (m : V → Mast)
    (c : V → Chart K) (u : V → K4 → K4) : Prop :=
  ∃ ride, Match P r H g f m c u ride

/-! ## API -/

/-- Using one weather and one family (scenarios = Unit). -/
def Air (P : Weather ρ) (f : Ground Unit ρ) : Prop := Cue P (f ())

abbrev palette (r : V → Ruling) (band : ℝ) : Palette Unit ρ := ⟨band, fun _ => r⟩

/-- Quality abbreviated to rule families. -/
structure Standard (b : ℝ) (r : V → Ruling) : Prop where
  nonneg : 0 ≤ b
  chart : Chart.Quality b b (fun v => (r v).chart)
  warp : Warp.Quality b b (fun v => (r v).chart) (fun v => (r v).warp)

end

open DSL ZoomCalc Stave

class Theory : Prop where
  stocked : ∀ [Zoom] {ρ : Type} [Finite ρ] {P : Weather ρ}
    {r W g f m}, Solo P r W g f m → Stave.Quality r g f → Mast.Quality r f m →
    Weather.Valid P → Stave.Stocked (Air P) r (fun _ => g) (fun _ => f) (fun _ => m)
  installed : ∀ [Zoom] {ρ : Type} [Finite ρ] {P : Weather ρ}
    {W r b}, Ready P W r → Standard b r → Weather.Valid P →
    ∀ band, (palette r band).Installed W (Air P)
  against : ∀ [Zoom] {ρ : Type} [Finite ρ] {P : Weather ρ}
    {r H W g f m} {c : (ρ → K) → Ruling},
    Cross P r H g f m (fun v => (c v).chart) (fun v => (c v).velocity) →
    Solo P r W g f m → Stave.Quality r g f → Mast.Quality r f m →
    Weather.Valid P → Standard r.b c → 0 ≤ H → H ≤ r.b →
    Stave.Against (Air P) r (fun _ => g) (fun _ => f) (fun _ => m) H
      (fun _ v => (c v).chart) (fun _ v => (c v).velocity)

  ready_iso : ∀ [Zoom] {ρ : Type} [Finite ρ] {r : (ρ → K) → Ruling} {b W},
    Standard b r → W ≤ b → Ready (iso (1000 * b)) W r
  solo_iso : ∀ [Zoom] {ρ : Type} [Finite ρ] {r g} {f : (ρ → K) → Stave K} {m W},
    Stave.Quality r g f → Mast.Quality r f m → W ≤ r.b →
    Solo (iso (1000 * r.b)) r W g f m

namespace Solo
export Tabs.Theory (stocked)
end Solo
namespace Ready
export Tabs.Theory (installed)
end Ready
namespace Cross
export Tabs.Theory (against)
end Cross
export Tabs.Theory (ready_iso solo_iso)

variable [Zoom]

theorem arc_legal : arc.Legal where
  root := zero_mem_delta
  congr h e := Arc.congr h e
  const := Arc.const
  add := Arc.add
  mul := Arc.mul
  post hu hf := hu hf.1 (fun _ hi => hf.2.1 _ hi)

theorem arc_little {E : Type} [Prices E] [Sub E] {p : ℝ} {f : K → E} :
    arc.Little p f ↔ ∀ i ∈ delta, High p (f i - f 0) :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hin => hin.elim⟩⟩

theorem arc_quiet {w f} :
    arc.Quiet w f ↔ Arc f ∧ ∀ i ∈ delta, High w (f i - f 0) := by
  rw [Scale.Quiet, arc_little]

theorem arc_firm {w f} :
    arc.Firm w f ↔ ∃ p, ExactPrice p (f 0) ∧ ∀ i ∈ delta, High (p+w) (f i - f 0) := by
  simp only [Scale.Firm, arc_little]

variable {ρ : Type} {P Q : Weather ρ}

theorem Weather.Valid.sub (h : Weather.Valid P) (s : Q ⊆ P) : Weather.Valid Q :=
  fun _ ha => h _ (s ha)

theorem rays_valid (A : Set (K → State ρ)) : Weather.Valid (ray '' A) := by
  rintro _ ⟨_, _, rfl⟩
  exact arc_legal

theorem iso_valid (r : ℝ) : Weather.Valid (iso (ρ := ρ) r) := rays_valid _

theorem Weather.Valid.union (h : Weather.Valid P) (k : Weather.Valid Q) :
    Weather.Valid (P ∪ Q) :=
  fun _ ha => ha.elim (h _) (k _)

theorem Cue.sub {f} (h : Cue P f) (s : Q ⊆ P) : Cue Q f :=
  ⟨h.lifts, fun _ ha => h.passes _ (s ha)⟩

theorem cue_union {f} : Cue (P ∪ Q) f ↔ Cue P f ∧ Cue Q f :=
  ⟨fun h => ⟨h.sub Set.subset_union_left, h.sub Set.subset_union_right⟩, fun ⟨h, k⟩ =>
    ⟨h.lifts, fun _ ha => ha.elim (h.passes _) (k.passes _)⟩⟩

theorem Cue.ray {f} (h : Cue P f) {a} (ha : ray a ∈ P) : Arc (fun i => f (a i)) :=
  h.passes _ ha

theorem cue_iso {r} {f : State ρ → KC} : Cue (iso r) f ↔ UniformZ r f := by
  constructor
  · intro h
    refine ⟨h.lifts, fun x a h₁ h₂ => h.ray ⟨a, ⟨h₁, ?_⟩, rfl⟩⟩
    rw [disc_eq (h₂ zero_mem_delta)]
    exact h₂
  · intro h
    refine ⟨h.lifts, ?_⟩
    rintro _ ⟨a, ⟨h₁,h₂⟩, rfl⟩
    exact h.hol _ h₁ h₂

theorem Cue.uniform {f r} (h : Cue P f) (s : iso r ⊆ P) : UniformZ r f :=
  cue_iso.mp (h.sub s)

namespace Scale.Legal
variable {s : Scale}

theorem neg (h : s.Legal) {f} (hf : s.ok f) : s.ok (fun i => -f i) := by
  simpa only [neg_one_mul] using h.mul (h.const (-1)) hf

theorem sub (h : s.Legal) {f g} (hf : s.ok f) (hg : s.ok g) : s.ok (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact h.add hf (h.neg hg)

theorem add_blue (h : s.Legal) {f g} (hf : s.blue f) (hg : s.blue g) :
    s.blue (fun i => f i + g i) := by
  simp only [blue, KC.add_re, KC.add_im]
  exact ⟨h.add hf.1 hg.1, h.add hf.2 hg.2⟩

theorem mul_blue (h : s.Legal) {f g} (hf : s.blue f) (hg : s.blue g) :
    s.blue (fun i => f i * g i) := by
  simp only [blue, KC.mul_re, KC.mul_im]
  exact ⟨h.sub (h.mul hf.1 hg.1) (h.mul hf.2 hg.2),
    h.add (h.mul hf.1 hg.2) (h.mul hf.2 hg.1)⟩

theorem blueK (h : s.Legal) {f} (hf : s.ok f) : s.blue (fun i => f i) := by
  simp only [blue, KC.ofK_re, KC.ofK_im]
  exact ⟨hf,h.const _⟩

end Scale.Legal

theorem Weather.Valid.const (h : Weather.Valid P) (c) : Cue P (fun _ => c) :=
  ⟨.const _, fun _ ha => ⟨(h _ ha).const _, (h _ ha).const _⟩⟩

theorem Weather.Valid.add (h : Weather.Valid P) {f g} (hf : Cue P f) (hg : Cue P g) :
    Cue P (fun z => f z + g z) :=
  ⟨hf.lifts.add hg.lifts, fun _ ha => (h _ ha).add_blue (hf.passes _ ha) (hg.passes _ ha)⟩

theorem Weather.Valid.mul (h : Weather.Valid P) {f g} (hf : Cue P f) (hg : Cue P g) :
    Cue P (fun z => f z * g z) :=
  ⟨hf.lifts.mul hg.lifts, fun _ ha => (h _ ha).mul_blue (hf.passes _ ha) (hg.passes _ ha)⟩

/-! ## ISO addition and restrictions -/

theorem Ready.sub {W r} (h : Ready P W r) (s : Q ⊆ P) : Ready Q W r :=
  fun _ ha => h _ (s ha)

theorem Ready.union {W r} (h : Ready P W r) (k : Ready Q W r) : Ready (P ∪ Q) W r :=
  fun _ ha => ha.elim (h _) (k _)

theorem Solo.sub {r W g f m} (h : Solo P r W g f m) (s : Q ⊆ P) : Solo Q r W g f m :=
  fun _ ha => h _ (s ha)

theorem Solo.union {r W g f m} (h : Solo P r W g f m) (k : Solo Q r W g f m) :
    Solo (P ∪ Q) r W g f m :=
  fun _ ha => ha.elim (h _) (k _)

theorem Solo.ready {r W g f m} (h : Solo P r W g f m) (e) :
    Ready P W (fun v => ruling ((f v).wing e)) := by
  intro a ha
  refine ⟨(h a ha).pad e, fun hb => ?_⟩
  obtain ⟨b, hl, hs⟩ := (h a ha).see e hb
  exact ⟨b, hl, hs.palette⟩

theorem Match.sub {r W g f m c u ride} (h : Match P r W g f m c u ride)
    (s : Q ⊆ P) : Match Q r W g f m c u ride where
  coeff := h.coeff.sub s
  twist hk := by
    obtain ⟨F,G,hF,hG,hFG⟩ := h.twist hk
    exact ⟨F,G,hF.sub s,hG.sub s,hFG⟩
  checks a ha := h.checks a ⟨s ha.1, ha.2⟩
  __ := h

theorem Cross.sub {r W g f m c u} (h : Cross P r W g f m c u)
    (s : Q ⊆ P) : Cross Q r W g f m c u :=
  h.imp fun _ h => h.sub s

/-- Building a cross when no points need to ride. -/
theorem cross_of_no_ride
    (hP : Weather.Valid P)
    {r : Gear} {H : ℝ} {g : (ρ → K) → K4 → Wing.M4} {f : (ρ → K) → Stave K}
    {m : (ρ → K) → Mast} {c : (ρ → K) → Chart K} {u : (ρ → K) → K4 → K4}
    (hwing : ∀ e v a, Bright (((f v).wing e).chart.light a) →
      Bright ((c v).pad (((f v).wing e).chart.pos a)) →
      Gap r H (fun t b z => ((f t).wing e).speed (u t) (g t) z b) v a)
    (hsail : ∀ v x, Bright ((c v).pad x) → Bright ((m v).mark x) →
      Low (r.b - r.pitch) ((f v).sail.speed (u v) x))
    (checks : ∀ a ∈ P \ iso (1000 * r.b), Beat a.scale r H (fun i => (a.visit i).2)
      (fun i => g (a.visit i).1) (fun i => f (a.visit i).1)
      (fun i => m (a.visit i).1) (fun i => c (a.visit i).1)
      (fun i => u (a.visit i).1) (fun _ _ => 0)) :
    Cross P r H g f m c u := by
  exact ⟨fun _ _ => 0, {
    coeff := hP.const _
    decide _ _ := Or.inl rfl
    holds h := (zero_ne_one' K h.2.1).elim
    twist _ := ⟨_, _, hP.const 0, hP.const 0, fun _ _ _ h => (zero_ne_one' K h.2.1).elim⟩
    sail h b _ := hsail _ _ h b
    gap e := hwing e _ _
    checks := checks
  }⟩

/-! ## Extracting a ruling -/

variable {r : Gear} {f : (ρ → K) → Stave K}
  {g : (ρ → K) → K4 → Wing.M4} {m : (ρ → K) → Mast}

theorem standard (hf : Stave.Quality r g f) (e) :
    Standard r.b (fun v => ruling ((f v).wing e)) where
  nonneg :=
    (hf.legal 0).valid.cost_nonneg.trans (hf.legal 0).valid.cost_le
  chart := (hf.wing e).chart
  warp := {
    (hf.wing e).warp with
    sec_g_inv := fun v l y z =>
      ((hf.wing e).warp.sec_g_inv v l y z).mono (neg_le_neg (hf.legal v).valid.cost_le) }

theorem Solo.installed [Theory] [Finite ρ] {W} (h : Solo P r W g f m)
    (hf : Stave.Quality r g f) (hP : Weather.Valid P) (e band) :
    (palette (fun v => ruling ((f v).wing e)) band).Installed W (Air P) :=
  (h.ready e).installed (standard hf e) hP band

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs
