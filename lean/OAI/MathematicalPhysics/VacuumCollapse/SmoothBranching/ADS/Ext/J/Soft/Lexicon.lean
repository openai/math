module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSkin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# Soft fields and reduced traces

Vocabulary for the axially invariant (`q = 0`) field of ADS
`jbelt`, `janchor`. Coordinates `Y,U,x,s` unless otherwise noted,
in particular `x`, not pitch, is our Gaussian normal coordinate.

* `track`: linearized canonical trace (metric and conjugate momentum),
  Fourier analyzed in a **real** basis after removing the angular twist.
  `Mark` indexes the coordinates.
* `pins`, `keep`: a Darboux implementation of the reduced trace,
  to avoid moving orthogonal spaces. See `Pin` for the choices. The
  **free** coordinates will carry the symplectic pairing once
  displacement has been normalized by setting pin coordinates to
  zero. This implements the reduction in F (E2b), including the
  toric exception in the ADS junction.
* `Calm`: our working pilot condition. `Tick`: a soft tone.
* `Band`, `Fine`: pitch bands. `Shell` for the anisotropic
  version on short sleeves about the edge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

/-! ## Circular harmonics -/

/-- Circuit mean. -/
def mean {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) : A :=
  ∫ᶻ u, f (2 * K.pi * u) ∂unitZ

/-- Negative indices stand for sines. -/
def harmonic (k : Zed) (u : K) : K :=
  if k.val = 0 then 1
  else if k.val < 0 then K.sqrt 2 * K.sin (-k.val * u)
  else K.sqrt 2 * K.cos (k.val * u)

/-- Twisted real Fourier coefficients of (possibly complex) data. -/
def coeff (m : K) (f : K → KC) (k : Zed) : KC :=
  mean fun u => harmonic k u • (KC.phase (-m * u) * f u)

/-- Regular with twist. -/
structure Round (m : K) (f : K → KC) : Prop where
  reg : Reg f
  twist (u i : K) : IntK i →
    f (u + 2 * K.pi * i) = KC.wave (m * i) * f u

def play (m : K) (v : Zed → KC) : K → KC :=
  Classical.epsilon fun f => Round m f ∧ coeff m f = v

/-! ## Ribbons -/

/-- Tangential pairs `YY,YU,UU,sU,ss,sY` in this order. -/
abbrev Pair := Fin 6

def Pair.i : Pair → Fin 4 := ![0, 0, 1, 3, 3, 3]
def Pair.j : Pair → Fin 4 := ![0, 1, 1, 1, 3, 0]

def Pair.weight (a : Pair) : KC := if a.i = a.j then 1 else 2

/-- Darboux slot: angular index, tangential pair, polarity (false for
metric, true for momentum). -/
abbrev Mark := Zed × Pair × Bool

namespace Mark

abbrev key (a : Mark) := a.1
abbrev pair (a : Mark) := a.2.1
abbrev pol (a : Mark) := a.2.2

def flip (a : Mark) : Mark := (a.key, a.pair, !a.pol)
def box (z : Zed) : Set Mark := {a | a.key ∈ z.set}

instance (z : Zed) : Tabular (box z) := by
  refine Tabular.of_surjective (f := fun a : z.set × Pair × Bool =>
    (⟨(a.1.val, a.2), a.1.property⟩ : box z)) ?_ ?_
  · exact (LiftsOn.id.fst.val.pair LiftsOn.id.snd).subtype_mk _
  · rintro ⟨⟨k, c⟩, h⟩
    exact ⟨(⟨k, h⟩, c), rfl⟩

end Mark

abbrev Ribbon := Mark → KC

structure Pad (w : ℝ) (v : Ribbon) : Prop where
  lifts : Lifts v
  freq (a : Mark) : v a ≠ 0 → Price (-w) a.key.val

open Classical in
def mask (P : Mark → Prop) (v : Ribbon) : Ribbon :=
  fun a => if P a then v a else 0

def conjR (v : Ribbon) : Ribbon := fun a => conj (v a)

def revR (v : Ribbon) : Ribbon := fun a =>
  if a.key.val < 0 then -v a else v a

def spin (v : Ribbon) : Ribbon := fun a =>
  if a.pol then -v a.flip else v a.flip

/-- Pairing of padded ribbons, bilinear. -/
def dot (v w : Ribbon) : KC :=
  ∑ a : Pair, ∑ b : Bool, mean fun u =>
    play 0 (fun k => v (k,a,b)) u * play 0 (fun k => w (k,a,b)) u

def omega (v w : Ribbon) : KC := dot v (spin w)

/-! ## Linear Darboux coordinates

The `g` in `track` is a background and `h` a perturbation. The
trace/jump readings, including in the nonlinear problem, can be
taken linear about this pilot.
-/

def radial : K4 → Fin 4 → KC := fun _ i => if i = 2 then 1 else 0

def dmom (G : Rest) (h : MF) : MF :=
  WAction.Skin.dMom G.mu G.gc radial h

/-- Darboux coordinate. -/
def slot (G : Rest) (h : MF) (X : K4) (a : Pair) (pol : Bool) : KC :=
  if pol then a.weight * dmom G h X a.i a.j
  else h X a.i a.j

def track (l : Label) (G : Rest) (x : K) (h : MF) : Ribbon := fun a =>
  coeff l.ell (fun u => slot G h (section4 x u) a.pair a.pol) a.key

/-! ## Pilot, labels, prices -/

variable [Request] [Design] [Forecast]

/-- Our working pilot (unscaled, global extension). The width `w`
is an extra hypothesis in `Thin` when working at very low rates. -/
structure Calm (s : Stage) (G : Rest) : Prop where
  timber : s.Timber G
  reversible : G.Reversible
  trans : G.Transverse
  vacuum (X : K4) : High (s.fy (2*s.b')) (X 2) → G.Vacuum X

def Thin (s : Stage) (G : Rest) (w : ℝ) : Prop :=
  UniformZ w G.g ∧ s.toPlane.Valid w

/-- A usable tone. This window is deliberately generous. -/
abbrev Tick (s : Stage) (i : Beat) := s.Allows (s.fy (20*s.b')) i

def lab (s : Stage) (i : Beat) : Label :=
  s.frame.lab (s.sound i, 0)

/-- Penrose-scaled pilot. -/
abbrev pen (s : Stage) (G : Rest) := G.pen s.α

abbrev freqLow (s : Stage) : ℝ := s.fy s.s₀

def spool (s : Stage) : Zed :=
  Classical.epsilon fun z => 0 < z.val ∧ ExactPrice (-freqLow s) z.val

/-- Low coordinates, before free or reversal restriction. -/
abbrev LowMark (s : Stage) := Mark.box (spool s)

/-- A fixed loss (F units), taken generously. -/
abbrev toll (s : Stage) : ℝ := s.fy (s.v 35)

/-- A cheap belt loss in Penrose units. -/
abbrev fee (s : Stage) : ℝ := s.ny (s.v 230.36)

/-- Use price width `bandR` for the soft belt. -/
def core (s : Stage) : Set K4 := {X | Price (-s.bandR) (X 2)}

/-! ## Pins for reduced traces -/

/-- Pay attention to motion along the glider angle even at DC. Detect
it on one sine coordinate. This choice is frozen (independent of
changing pilots). -/
def pivot (s : Stage) : Zed :=
  Classical.epsilon fun k =>
    k.val < 0 ∧ Price 0 k.val ∧
    ExactPrice 0
      (mean fun u => difZ (fun r => s.A r ^ 2) u 1 * harmonic k u)

/-- The pins. As displacement gauges at the plane:
* `UU` momentum detects lapse via the transverse oscillator.
* `sU` detects angular relabeling.
* `ss` and `sY` detect toric shifts.

In the DC sector (here including slowly varying data), omit the last
two at the zero harmonic, and replace `sU` at the zero harmonic by
`YY` at the pivot. -/
def Pin (s : Stage) (i : Beat) (a : Mark) : Prop :=
  if a.pol then a.pair = 2
  else
    ((a.pair = 3 ∨ a.pair = 4 ∨ a.pair = 5) ∧ (i.1 ≠ 0 ∨ a.key ≠ 0)) ∨
    (a.pair = 0 ∧ i.1 = 0 ∧ a.key = pivot s)

def Free (s : Stage) (i : Beat) (a : Mark) : Prop :=
  ¬ Pin s i a ∧ ¬ Pin s i a.flip

def pins (s : Stage) (i : Beat) := mask (Pin s i)

def keep (s : Stage) (i : Beat) := mask (Free s i)

def sight (s : Stage) (i : Beat) (v : Ribbon) :=
  pins s i v + keep s i v

/-- Full linear trace at MID. -/
abbrev mid (s : Stage) (G : Rest) (i : Beat) :=
  track (lab s i) (pen s G) 0

/-! ## Pitch bands -/

def lane (s : Stage) (X : K4) : K := X 2 / s.ξ (X 3)

def pitched {A : Type} (s : Stage) (f : K4 → A) (tu : K × K) : A :=
  onSlice f (tu.1 * s.ξ tu.2, tu.2)

section Bands

variable {A B : Type} [Arcs A]

/-- Fine near pitch `t`: angular rate `bandN`, radial rate `v`. -/
def Fine (s : Stage) (f : K4 → A) (t : K) (v : ℝ) : Prop :=
  ∀ u, Hol (pitched s f) (disc v t ×ˢ disc s.bandN u)

/-- Soft band. -/
structure Band [Reps A B] [Zero A] [SMul KC A]
    (s : Stage) (i : Beat) (f : K4 → A) : Prop extends Profile (lab s i) f where
  fine (t : K) : Fine s f t s.bandN

/-- Shell widths `(w,z)` on the slice: `w` angular, `z` normal.
No pitch change here. -/
def Shell (w z : ℝ) (f : K4 → A) : Prop :=
  ∀ x u, Hol (onSlice f) (disc z x ×ˢ disc w u)

end Bands

/-! ## Reset terminology -/

/-- Real reversible stationary field in unscaled coordinates, with
the shell widths. -/
structure Awake (w z : ℝ) (h : MF) : Prop where
  reg : Reg h
  sym : SymF h
  still : Still h
  reality : bar h = h
  reversible : revF h = h
  shell : Shell w z h

/-- Read pins and free coordinates for a stationary field. -/
def badge (s : Stage) (G : Rest) (h : MF) : Ribbon :=
  sight s 0 (mid s G 0 (penF s.α h))

structure AwakeData (s : Stage) (w : ℝ) (v : Ribbon) : Prop where
  pad : Pad w v
  reality : conjR v = v
  reversible : revR v = v
  sighted : sight s 0 v = v

/-- Liftability of a family of fields or coefficient rows. -/
abbrev Rows {A B C R S T : Type} [Reps A R] [Reps B S] [Reps C T]
    (f : A → B → C) (U : Set A) : Prop :=
  LiftsOn (Function.uncurry f) (U ×ˢ Set.univ)

/-! ## Tests -/

/-- Polynomial on normal lines through the zero section. -/
def Poly (h : MF) : Prop :=
  ∀ u, ∃ c : ℕ → Matrix (Fin 4) (Fin 4) KC,
    ∀ x, h (section4 x u) = ∑ i ∈ Finset.range (8 + 1), x ^ i • c i

/-- Label at the plane: keep only the twist. -/
def tint (s : Stage) (i : Beat) : Label := ((0, 0), (lab s i).ell)

abbrev pat (s : Stage) (i : Beat) := track (tint s i) s.rest 0

structure ShadeSpec (s : Stage) (i : Beat) (v : Ribbon) (h : MF) : Prop where
  uniform : UniformZ (freqLow s) h
  flo : Flo (tint s i) h
  normal : NormalF h
  poly : Poly h
  jacobi : s.rest.L h = 0
  trace : sight s i (pat s i h) = v

/-- Plane reduced Jacobi test; used for low, free `v`. -/
def shade (s : Stage) (i : Beat) (v : Ribbon) : MF :=
  Classical.epsilon (ShadeSpec s i v)

/-- Jacobi test before final cutoff; the auxiliary solution can be
quite arbitrary outside a broad belt. -/
structure Broad (s : Stage) (G : Rest) (i : Beat) (v : Ribbon)
    (h : MF) : Prop where
  profile : Profile (lab s i) h
  normal : NormalF h
  shell : Shell s.bandN (-s.fy 0.3) h
  jacobi : ∀ X, Price (-s.fy 0.2) (X 2) → (pen s G).L h X = 0
  trace : sight s i (mid s G i h) = v

abbrev collar (s : Stage) : ℝ := s.ny (s.v 230.35)

def hoop (s : Stage) (x : K) : K :=
  K.smoothTransition (2 - (mon (collar s) * x) ^ 2)

open Classical in
/-- The reduced Jacobi test. Used when:
* `i` is a `Tick` with `i.2 = 0` (no slow frequency);
* `v` is free and `Pad s.bandN`;
* `G` is a `Calm` pilot.

In Penrose coordinates, so the background is `pen s G`. Cut off
beyond the working core to give global fields. -/
def test (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : MF :=
  if v = 0 then 0 else fun X => hoop s (X 2) • Classical.epsilon (Broad s G i v) X

/-! ## Sleeves -/

/-- Sign of the outward normal for one side. -/
def Sign (o : K) : Prop := o = 1 ∨ o = -1

/-- Radial fees we promise to preserve by `Fine`. -/
def Admits (s : Stage) (t : K) (v : ℝ) : Prop :=
  s.fy (s.β - (1-s.β)/2) ≤ v ∧ Low v (1 + |t|)

def gap (s : Stage) (d : ℝ) : Set K4 :=
  {X | Price (s.fy d) (s.α * X 2)}

/-- Widening the sleeve from `gap s d` to `gap s d'`. -/
structure Ease (s : Stage) (d d' : ℝ) : Prop where
  outer : 0.02 * s.w ≤ d'
  widen : d' < d
  inner : d ≤ 10 * s.w

section
variable {A B : Type} [Arcs A]

def Filmy (s : Stage) (f : K4 → A) : Prop :=
  ∀ t v, Admits s t v → Fine s f t v

def NoRougher (s : Stage) (f h : K4 → A) : Prop :=
  ∀ t v, Admits s t v → Fine s f t v → Fine s h t v

variable [Reps A B] [Zero A] [SMul KC A]

structure Belt (s : Stage) (i : Beat) (f : K4 → A) : Prop extends Band s i f where
  support : Function.support f ⊆ core s

structure Sleeve (s : Stage) (d : ℝ) (i : Beat) (f : K4 → A) : Prop extends Band s i f where
  support : Function.support f ⊆ gap s d
end

/-- Gaussian row in a neighborhood of MID. -/
def EvenFall (s : Stage) (f : MF) : Prop :=
  ∀ X, (|lane s X| ≤ 2 ∨ 5 ≤ |lane s X|) → ∀ j, f X 2 j = 0

/-- The radial constraint row in the linearization (used at vacuum
backgrounds). -/
def row (G : Rest) (h : MF) (X : K4) (j : Fin 4) : KC :=
  2 * ((G.L h X * G.gc X) 2 j)

/-- High free data (for the script). -/
structure HighNote (s : Stage) (i : Beat) (v : Ribbon) : Prop where
  pad : Pad s.bandN v
  free : keep s i v = v
  high : ∀ a ∈ LowMark s, v a = 0

/-- Retarded primitive, cut off shortly after crossing MID. Uses
constant-angle normal lines for the integration. -/
def roll (s : Stage) (o : K) (f : K4 → KC) (X : K4) : KC :=
  K.smoothTransition (3 + o * lane s X) •
    ∫ᶻ x, f (Function.update X 2 x) ∂(boxZ (o * mon (-collar s)) (X 2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
