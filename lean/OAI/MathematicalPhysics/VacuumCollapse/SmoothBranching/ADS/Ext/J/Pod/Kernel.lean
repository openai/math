module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Trench

/-!
# Raw junction solve: kernel

Organization of the raw construction in ADS jbelt:

* `Drive`: station and row data. The formal derivatives `Drive.D` use
  phases matched to each cell's selected solver; a tiny remainder
  gets a shift token, not a change in the literal phase.
* `Engine`: with nonlinear operators (density etc.) and optionally
  loading operators.
* `Engine.run`, `Engine.solve`: solve the raw system once on each
  half and return also the measurements.

This file sets up the operations on all levels, so the same logic
will apply with or without loading, on a single layer or a range,
and for scaling and freezing identities as well as price estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open Classical

variable {σ : Type} {s : Stage} {b : Book}

/-- Width available to the solver inputs. Its outputs get the
width for the next level. The distinction is useful also for loading:
a dry solution has all its corrections near the reunion, far
from either testing edge. -/
def radius (s : Stage) (dry : Prop) (n : ℕ) :=
  if dry then (2.5 + 1 / (n + 1 : ℝ)) * s.w
  else (0.355 + 0.001 / (n + 1 : ℝ)) * s.w

def lens (s : Stage) [Finite σ] (d : Degree σ) : Lens :=
  ⟨d.Dry, radius s d.Dry d.size, radius s d.Dry (d.size + 1)⟩

/-! ## Notation for tables -/

abbrev Shelf (σ : Type) (b : Book) (F : Type) :=
  Degree σ → Ink b.Wave → Beat → F

abbrev Rack (σ : Type) (b : Book) (F : Type) :=
  ℤˣ → Shelf σ b F

abbrev Spool (σ : Type) (b : Book) := Rack σ b MF
abbrev Wick (σ : Type) (b : Book) := Shelf σ b (K4 → KC)

/-- Reverse the order of indexing to put the matrix outside. -/
def cord (f : Shelf σ b MF) : Matrix (Fin 4) (Fin 4) (Wick σ b) :=
  Matrix.of fun i j d m u X => f d m u X i j

/-- Empty cell test. -/
def Resting (b : Book) (d : Degree σ) (m : Ink b.Wave) (i : Beat) :=
  d = 0 ∧ m = 0 ∧ i = 0

def unit (b : Book) {F : Type} [Zero F] (x : F) : Shelf σ b F :=
  fun d m i => if Resting b d m i then x else 0

def tag {F : Type} [Zero F] (t : Token) (f : Degree σ → F) (d : Degree σ) : F :=
  if Degree.ofToken t ≤ d then f (d - Degree.ofToken t) else 0

/-! ## Phases and formal derivatives -/

structure Drive (s : Stage) (b : Book) extends Prism s b where
  row : Row b

def pulse (s : Stage) (i : Beat) (X : K4) : KC :=
  KC.phase (s.sound i * s.frame.t X)

def dt (s : Stage) (j : Fin 4) : K :=
  if j = 0 then s.α * s.ct else if j = 3 then s.τ else 0

namespace Drive

variable (R : Drive s b)

/-- Side's contribution to velocity besides the base.
Here side means team side (not necessarily the
half we are working on). -/
def velocity (e : ℤˣ) (m : Ink b.Wave) (i : Beat) : KC :=
  m.word.dot fun k => if b.side k = e then R.row.pace k i else 0

/-- Velocity convolution on one ink. -/
def propel (e : ℤˣ) (m : Ink b.Wave) (f : Beat → K4 → KC)
    (i : Beat) (X : K4) : KC :=
  ∫ᶻ k, (R.velocity e m k * pulse s k X) * f (i - k) X ∂s.beats

section

variable [Finite σ]

/-- Diagonal part. This one determines the effective frequency
at which an equation is solved. -/
def diagonal (j : Fin 4) (d : Degree σ) (m : Ink b.Wave) (i : Beat)
    (f : K4 → KC) (X : K4) : KC :=
  Cal.D j f X + dt s j * KC.I * (R.damp (lens s d) m i * f X)

/-- Off-diagonal part (to be multiplied by i dt).
All inputs from strictly lower degrees. -/
def fringe (f : Wick σ b) : Wick σ b :=
  tag .shift (fun d m i => (R.tail (lens s d) m i : KC) • f d m i) +
    ∑ e, tag (.pace e) (fun d m => R.propel e m (f d m))

/-- Formal derivative including the remaining shift and the velocity. -/
def D (j : Fin 4) (f : Wick σ b) : Wick σ b :=
  (fun d m i => R.diagonal j d m i (f d m i)) + (dt s j * KC.I) • R.fringe f

def DD (i j : Fin 4) (f : Wick σ b) : Wick σ b :=
  (EE.half : KC) • (R.D i (R.D j f) + R.D j (R.D i f))

def jet (g : Shelf σ b MF) : MJ (Wick σ b) where
  g := cord g
  dg i := (cord g).map (R.D i)
  ddg i j := (cord g).map (R.DD i j)

/-- Station metric data as formal series coefficients,
prior to encoding. -/
def slate (g : Shelf σ b MF) : Sheet (Wick σ b) where
  toMJ := R.jet g
  di := unit b (fun X => (R.pen.gc X).det⁻¹)
  base := unit b R.pen.mu
  lam := unit b (fun _ => R.pen.lam)

end

/-! ## Drive inputs -/

/-- Quiet reference at the empty cell (on both sides). -/
def constant : Spool σ b :=
  fun _ => unit b R.pen.gc

def active : Spool σ b :=
  fun e => if e = -1 then tag .reset (unit b R.row.reset) else 0

def exterior : Spool σ b :=
  fun e d m => if d = Degree.ofToken .thru ∧ m = 0 then R.row.thru e else 0

/-- Through terms. Their station density is subtracted. -/
def through : Spool σ b :=
  fun e d => R.constant e d + R.active e d + R.exterior e d

/-- Known top of the metric at each step.
Cut off the exterior inputs at MID. -/
def stub : Spool σ b :=
  fun e d => R.through e d - fun m i X => collar s X • R.exterior e d m i X

/-- Dry linear response to the input script. -/
def stitch : Spool σ b :=
  fun e d m i =>
    if d = Degree.ofToken .needle ∧ m = 0
    then R.needle e i (R.row.needle i)
    else 0

end Drive

abbrev toll (b : Book) (a : Atom b) : Degree σ :=
  Degree.ofToken (.wave (b.weight a.2))

/-- Atom prescribed as the amplitude input for this cell, if any. -/
def prescriber (b : Book) (e : ℤˣ) (d : Degree σ) (m : Ink b.Wave) : Option (Atom b) :=
  if h : ∃ a : Atom b, m = {a} ∧ d = toll b a ∧ e = b.side a.2 then
    some h.choose
  else none

/-- Reading side for the secular residual. -/
def reader (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) : ℤˣ :=
  match slot s b m i with
  | some (a, _) => b.side a.2
  | none => 1

namespace Drive

variable (R : Drive s b)

/-- Amplitude prescriptions: only at a single occurrence of the atom,
on its own side. -/
def goal : Rack σ b KC :=
  fun e d m =>
    match prescriber b e d m with
    | some a => R.row.strike a
    | none => 0

/-- Energy-current moment, with wing cutoff. -/
def moment (s : Stage) (i : Beat) (v : K4 → Fin 4 → KC) :=
  pave fun X => pulse s (-i) X * ((s.α * s.ct) • v X 0 + s.τ • v X 3)

/-- Read jump coordinates. -/
def jump (g : Spool σ b) : Shelf σ b Soft.Ribbon :=
  fun d m i =>
    if b.Clear m then R.mark m i (g 1 d m i - g (-1) d m i)
    else 0

/-- Read the secular payment, on slow beats. -/
def pay (sec : Shelf σ b KC) (a : Atom b) : Shelf σ b KC :=
  fun d m i =>
    if a ∈ m ∧ toll b a ≤ d ∧ b.Clear m ∧ (tone b m i).1 = 0 then
      ∫ᶻ j, R.row.strike a j *
        sec (d - toll b a) (m - {a}) (i - j) ∂s.beats
    else 0

/-- Read the Ward moment, on slow beats. -/
def ww (s : Stage) (θ : Rack σ b (K4 → Fin 4 → KC)) : Shelf σ b KC :=
  fun d m i =>
    if b.Clear m ∧ (tone b m i).1 = 0 then
      ∑ e, moment s (tone b m i) (fun X => wing s e (X 2) • θ e d m i X)
    else 0

/-- Assemble the outputs. -/
def present (g : Spool σ b) (sec : Shelf σ b KC)
    (θ : (b.Wave → K) → Rack σ b (K4 → Fin 4 → KC)) : Tree σ b where
  g := g
  sec := sec
  theta := θ
  read d m i
  | .pay a => R.pay sec a d m i
  | .jump a => R.jump g d m i a
  | .ww l => ww s (θ l) d m i

end Drive

/-! ## Solver kernel

One can run the recursion for any density and any loaders. The
density on the station is first computed with top-level corrections
omitted. After solving with this source, one more correction (only
on loaded terms on the quiet side) may use a constraint at a testing
edge. Finally we pin and step.

To generate the series there is no locality requirement on the
oracle. At a level where we draw conclusions, we'll have that the
loads do not see a change to the metric in that same level. -/

abbrev Flow (σ : Type) (b : Book) := (b.Wave → K) → Rack σ b (K4 → Fin 4 → KC)

structure Engine (σ : Type) (s : Stage) (b : Book) extends Drive s b where
  density : Shelf σ b MF → Shelf σ b MF
  bare : (ℤˣ → Shelf σ b MF) → Flow σ b
  load : Spool σ b → Spool σ b
  ward : Spool σ b → Flow σ b
  mop : Spool σ b → Degree σ → (Ink b.Wave → Beat → MF) → Ink b.Wave → Beat → MF

namespace Engine

variable (R : Engine σ s b)

/-- Station residual. This is used both as source (before adding
top-level corrections) and as resulting defect. -/
def defect (g : Spool σ b) : Spool σ b :=
  fun e d => R.density (g e) d - R.density (R.through e) d + R.load g e d

/-- Ward current on this metric. -/
def current (g : Spool σ b) : Flow σ b :=
  fun l e d => R.bare g l e d + R.ward g l e d

variable [Finite σ]

def response (g : Spool σ b) : Rack σ b (MF × KC) :=
  fun e d m i => R.cast (lens s d) e m i (R.defect g e d m i) (R.goal e d m i)

/-- Metric response possibly corrected (quiet edge settle). -/
def draft (g : Spool σ b) : Spool σ b :=
  fun e d =>
    let h := fun m i => (R.response g e d m i).1
    if e = 1 then h + R.mop g d h else h

/-- Add the metric corrections to the stub. -/
def fill (g : Spool σ b) : Spool σ b :=
  fun e d m i => R.stub e d m i +
    (R.bind (lens s d) m i (R.draft g e d m i) + R.stitch e d m i)

/-- Run through level n, returning the full metric (with stub
on higher levels). -/
def run : ℕ → Spool σ b
  | 0 => R.stub
  | n+1 => fun e d => if d.size = n+1 then R.fill (run n) e d else run n e d

def prior (d : Degree σ) := R.run (d.size - 1)

def source : Spool σ b :=
  fun e d => R.defect (R.prior d) e d

def casted : Rack σ b (MF × KC) :=
  fun e d => R.response (R.prior d) e d

def wardSlot : Shelf σ b KC :=
  fun d m i => (R.casted (reader s b m i) d m i).2

/-- Solve through level n. -/
def solve (n : ℕ) : Tree σ b :=
  R.present (R.run n) R.wardSlot (R.current (R.run n))

theorem run_step (n : ℕ) (e) (d : Degree σ) :
    R.run (n+1) e d = if d.size = n+1 then R.fill (R.run n) e d else R.run n e d := by
  rw [run]

theorem run_stable (e) {d : Degree σ} {n} (hd : d.size ≤ n) :
    R.run n e d = R.run d.size e d := by
  induction n, hd using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [run_step, ite_eq_right (Nat.lt_succ_of_le h).ne]
    exact ih

theorem run_above (e) {d : Degree σ} {n} (hd : n < d.size) :
    R.run n e d = R.stub e d := by
  induction n with
  | zero => rw [run]
  | succ n ih =>
    rw [run_step, ite_eq_right hd.ne']
    exact ih (Nat.lt_of_succ_lt hd)

theorem prior_top (e) (d : Degree σ) : R.prior d e d = R.stub e d := by
  unfold prior
  by_cases h : d.size = 0
  · rw [h, Nat.zero_sub, run]
  · exact run_above R e (Nat.pred_lt h)

theorem run_top (e) {d : Degree σ} (h : d ≠ 0) :
    R.run d.size e d = R.fill (R.prior d) e d := by
  have h0 : d.size ≠ 0 := by simpa
  unfold prior
  cases he : d.size with
  | zero => exact (h0 he).elim
  | succ n => rw [run_step, ite_eq_left he, Nat.succ_sub_one]

theorem solve_top (e) {d : Degree σ} {n} (hd : d.size ≤ n) (h : d ≠ 0) :
    (R.solve n).g e d = R.fill (R.prior d) e d :=
  (R.run_stable e hd).trans (R.run_top e h)

end Engine

/-! ## Basic specifications -/

namespace Row
variable (r : Row b)

/-- Legal raw data (at width w). -/
structure Valid (s : Stage) (w : ℝ) : Prop where
  width : Width s w
  lifts_strike : Lifts (Function.uncurry r.strike)
  lifts_pace : Lifts (Function.uncurry r.pace)
  lifts_thru (e) : Lifts (Function.uncurry (r.thru e))
  lifts_needle : Lifts (Function.uncurry r.needle)
  strike (a i) : r.strike a i ≠ 0 → s.Allows w i ∧ i.1 = 0
  pace (k i) : r.pace k i ≠ 0 → s.Allows w i ∧ i.1 = 0
  reset : Tine s b 0 0 r.reset
  normal : NormalF r.reset
  thru (e i) : r.thru e i ≠ 0 → s.Allows w i
  tine (e i) : Tine s b 0 i (r.thru e i)
  needle (i) : r.needle i ≠ 0 → s.Allows w i
  high (i) : Soft.HighNote s i (r.needle i)

/-- Exterior and script offsets slow as well. -/
structure Slow : Prop where
  thru (e i) : r.thru e i ≠ 0 → i.1 = 0
  needle (i) : r.needle i ≠ 0 → i.1 = 0

/-- Only DC offsets. -/
structure DC : Prop where
  strike (a i) : r.strike a i ≠ 0 → i = 0
  pace (k i) : r.pace k i ≠ 0 → i = 0
  thru (e i) : r.thru e i ≠ 0 → i = 0
  needle (i) : r.needle i ≠ 0 → i = 0

end Row

structure Drive.Valid (R : Drive s b) (w : ℝ) : Prop extends Prism.Valid R.toPrism where
  row : R.row.Valid s w

/-- Without exterior inputs or script. -/
def Slim (d : Degree σ) :=
  d.grade .thru = 0 ∧ d.grade .needle = 0

/-- Single-side support (on dry terms). -/
structure Private (b : Book) (e : ℤˣ) (d : Degree σ) (m : Ink b.Wave) : Prop where
  atom (a) : a ∈ m → b.side a.2 = e
  pace (f) : d.grade (.pace f) ≠ 0 → f = e ∧ m ≠ 0
  reset : d.grade .reset ≠ 0 → e = -1

/-- Basic support common to the fields and nonlinearities. -/
structure Stock (s : Stage) (r : Row b) (w : ℝ)
    (d : Degree σ) (m : Ink b.Wave) (i : Beat) : Prop where
  count : Count b d m
  allows : s.Allows w i
  slow : d.Dry → Slim d ∨ r.Slow → i.1 = 0
  dc : d.Dry → r.DC → i = 0
  venue : d.Dry → d.grade .venue = 0

structure Inventory (s : Stage) (r : Row b) (w : ℝ)
    (e : ℤˣ) (d : Degree σ) (m : Ink b.Wave) (i : Beat) : Prop
    extends Stock s r w d m i where
  side : d.Dry → Private b e d m

/-- Support of payments and jump readings. -/
structure Fruit (s : Stage) (r : Row b) (w : ℝ)
    (d : Degree σ) (m : Ink b.Wave) (i : Beat) : Prop
    extends Stock s r w d m i where
  private_side : d.Dry → ∃ e, Private b e d m
  ne : d ≠ 0
  clear : b.Clear m

/-- Readouts at one degree. -/
structure Tree.Harvest (s : Stage) (r : Row b) (w : ℝ)
    (T : Tree σ b) (d : Degree σ) : Prop where
  support (m i x) : x.Allowed s → T.read d m i x ≠ 0 → Fruit s r w d m i
  jump (m i) : Soft.Pad s.bandN (T.jump d m i)
  free (m i) : Soft.keep s (tone b m i) (T.jump d m i) = T.jump d m i
  pay (m i a) : T.pay d m i a ≠ 0 → a ∈ m ∧ (tone b m i).1 = 0
  ww (m i l) : Rot s b l → T.ww d m i l ≠ 0 → (tone b m i).1 = 0
  lifts_jump : Lifts (fun z : Ink b.Wave × Beat × Soft.Mark => T.jump d z.1 z.2.1 z.2.2)
  lifts_pay : Lifts (fun z : Ink b.Wave × Beat × Atom b => T.pay d z.1 z.2.1 z.2.2)
  lifts_ww (l) : Rot s b l →
    Lifts (fun z : Ink b.Wave × Beat => T.ww d z.1 z.2 l)
  lifts_wws (l : b.Wave → b.Wave → K) : Lifts (Function.uncurry l) →
    (∀ i, Rot s b (l i)) →
    Lifts (fun z : Ink b.Wave × Beat × b.Wave => T.ww d z.1 z.2.1 (l z.2.2))

/-- Regularity for one grade of a field. -/
structure Canvas (s : Stage) (r : Row b) (w : ℝ) (e : ℤˣ) (d : Degree σ)
    {A B : Type} [Zero A] [Arcs A] [Reps A B] [SMul KC A]
    (f : Ink b.Wave → Beat → K4 → A) : Prop where
  lifts : Lifts (fun z : Ink b.Wave × Beat × K4 => f z.1 z.2.1 z.2.2)
  stock (m i) : f m i ≠ 0 → Inventory s r w e d m i
  cane (m i) : b.Cane s m (s.sound i) (f m i)
  uniform (m i) : UniformZ (era s) (f m i)

/-- And symmetry. -/
structure Plate (s : Stage) (r : Row b) (w : ℝ) (e : ℤˣ) (d : Degree σ)
    (f : Ink b.Wave → Beat → MF) : Prop extends Canvas s r w e d f where
  sym (m i) : SymF (f m i)

namespace Engine
variable [Finite σ]

/-- The metric through a given level. -/
structure Cut (R : Engine σ s b) (w : ℝ) (g : Spool σ b) : Prop where
  fine (e d) : Plate s R.row w e d (g e d)
  base (e) : g e 0 = R.constant e (0 : Degree σ)
  short (e d m i) :
    ShortAt s b (lens s d) (lens s d).rim m (g e d m i - R.through e d m i)
  slim (e d) : d.Dry → Slim d → g e d 0 = R.through e d 0

/-- Information about a step. Exposes the actual source
as well as the response to it; used for sharper wavefront estimates. -/
structure Step (R : Engine σ s b) (w : ℝ) (d : Degree σ) : Prop where
  source (e) : Plate s R.row w e d (R.source e d)
  entry (e m i) : Entry s b (lens s d) m i (R.source e d m i) (R.goal e d m i)
  exit (e m i) : R.Exit (lens s d) e m i (R.source e d m i) (R.goal e d m i)
    (R.casted e d m i).1 (R.casted e d m i).2
  dry (e) : d.Dry →
    R.draft (R.prior d) e d = fun m i => (R.casted e d m i).1
  draft (e) : Plate s R.row w e d (R.draft (R.prior d) e d)
  residual (e m i) :
    (R.casted e d m i).2 ≠ 0 → Inventory s R.row w e d m i
  bound (e m i) :
    let h := R.draft (R.prior d) e d m i
    R.Bound (lens s d) m i h (R.bind (lens s d) m i h)

/-- Information about the solution at degree d. -/
structure Barrel (R : Engine σ s b) (w : ℝ) (n : ℕ) (d : Degree σ) : Prop
    extends Step R w d, Tree.Harvest s R.row w (R.solve n) d where
  defect (e) : Plate s R.row w e d (R.defect (R.run n) e d)
  equation (e m i) :
    R.defect (R.run n) e d m i = R.source e d m i +
      R.Ld (lens s d) m i (R.run n e d m i - R.stub e d m i)
  fall (e m i) : SoftInk b m → Soft.EvenFall s (R.run n e d m i - R.stub e d m i)
  theta (l e) : Rot s b l → Canvas s R.row w e d ((R.solve n).theta l e d)
  lifts_sec : Lifts (Function.uncurry (R.solve n |>.sec d))
  fill (e) : R.run n e d = R.fill (R.prior d) e d

/-- Summary of recurrence through a level. -/
structure Vault (R : Engine σ s b) (w : ℝ) (n : ℕ) : Prop where
  cut (k) : k ≤ n → R.Cut w (R.run k)
  barrel (d) : d.size ≤ n → R.Barrel w n d
  reset (d i) : d.size ≤ n → d.Dry → Slim d →
    (R.solve n).jump d 0 i =
      if d = Degree.ofToken .reset ∧ i = 0 then
        -Soft.keep s 0 (Soft.mid s R.G 0 R.row.reset)
      else 0
  needle (i) : 1 ≤ n → (R.solve n).jump (Degree.ofToken .needle) 0 i = R.row.needle i
  silent (l d m i) : Rot s b l → d.size ≤ n → d.Dry →
    (∀ a ∈ m, l a.2 = 0) → (R.solve n).ww d m i l = 0

end Engine

/-! ## Prices -/

namespace Tree

instance : Sub (Tree σ b) where
  sub x y :=
    { read := fun d => x.read d - y.read d
      g := fun e d => x.g e d - y.g e d
      sec := fun d => x.sec d - y.sec d
      theta := fun l e d => x.theta l e d - y.theta l e d }

/-- Output salaries. Only positive degrees for metric prices.
The restriction to U allows pricing an input (reset) just on the core.
For terms with waves, even in that case we have the metric price everywhere. -/
structure Paid (s : Stage) (T : Tree σ b) (U : Set K4) (d : Degree σ)
    (m : Ink b.Wave) (p : ℝ) : Prop where
  read (i x) : x.Allowed s → Price p (T.read d m i x)
  g (e i X) : d ≠ 0 → X ∈ U ∨ m ≠ 0 → Price p (T.g e d m i X)
  sec (i) : Price p (T.sec d m i)
  theta (l e i X) : Rot s b l → X ∈ U → Price p (T.theta l e d m i X)

end Tree

/-! ## Some direct manipulations of the kernel -/

section

variable {A : Type} [Zero A]

omit [Zoom] [Request] [Design] [Forecast]

theorem tag_cases (t : Token) (f : Degree σ → A) (d : Degree σ) :
    tag t f d = 0 ∨
      ∃ i, d = i + Degree.ofToken t ∧ tag t f d = f i := by
  unfold tag
  split
  · next h => exact .inr ⟨_, (tsub_add_cancel_of_le h).symm, rfl⟩
  · exact .inl rfl

@[simp] theorem tag_ofToken (t : Token) (f : Degree σ → A) (d : Degree σ) :
    tag t f (d + Degree.ofToken t) = f d := by
  unfold tag
  rw [ite_eq_left le_add_self, add_tsub_cancel_right]

@[simp] theorem tag_zero (t : Token) (f : Degree σ → A) :
    tag t f 0 = 0 := by simp [tag, Degree.ofToken]

@[simp] theorem dry_ofToken (t : Token) : (Degree.ofToken t : Degree σ).Dry :=
  fun _ => MI.basis_ne (by simp)

@[simp] theorem dry_zero : (0 : Degree σ).Dry := fun _ => rfl

theorem Degree.Dry.smaller {d i : Degree σ} (h : d.Dry) (hi : i ≤ d) :
    i.Dry :=
  fun a => Nat.eq_zero_of_le_zero ((hi _).trans_eq (h a))

@[simp] theorem slim_zero : Slim (0 : Degree σ) := ⟨rfl, rfl⟩

theorem Slim.smaller {d i : Degree σ} (h : Slim d) (hi : i ≤ d) :
    Slim i :=
  ⟨Nat.eq_zero_of_le_zero ((hi _).trans_eq h.1), Nat.eq_zero_of_le_zero ((hi _).trans_eq h.2)⟩

end

section

variable {e : ℤˣ} {a : Atom b}
variable {d : Degree σ} {m : Ink b.Wave}

omit [Request] [Design] [Forecast] in
theorem prescriber_some :
    prescriber b e d m = some a ↔ m = {a} ∧ d = toll b a ∧ e = b.side a.2 := by
  unfold prescriber
  split
  case isTrue h =>
    rw [Option.some.injEq]
    refine ⟨fun ha => ha ▸ h.choose_spec, ?_⟩
    rintro ⟨he, _⟩
    simpa using h.choose_spec.1.symm.trans he
  case isFalse h => exact iff_of_false (by simp) (fun g => h ⟨_, g⟩)

theorem Drive.goal_cases (R : Drive s b) (e) (d : Degree σ) (m) :
    R.goal e d m = 0 ∨
      ∃ a : Atom b, m = {a} ∧ d = toll b a ∧ e = b.side a.2 ∧
        R.goal e d m = R.row.strike a := by
  unfold goal
  cases h : prescriber b e d m with
  | none => exact .inl rfl
  | some a =>
    obtain ⟨x, y, z⟩ := prescriber_some.mp h
    exact .inr ⟨a, x, y, z, rfl⟩

@[simp] theorem Drive.goal_strike (R : Drive s b) (a : Atom b) :
    R.goal (b.side a.2) (toll b a : Degree σ) {a} = R.row.strike a := by
  unfold Drive.goal
  rw [prescriber_some.mpr ⟨rfl, rfl, rfl⟩]

end

namespace Drive

variable (R : Drive s b)

theorem pay_add (sec : Shelf σ b KC) (d) (m) (i) (a) :
    R.pay sec a (d + toll b a) (m + {a}) i =
      if b.Clear (m + {a}) ∧ (tone b (m + {a}) i).1 = 0 then
        ∫ᶻ j, R.row.strike a j * sec d m (i - j) ∂s.beats
      else 0 := by
  simp [pay]

theorem pay_level {sec : Shelf σ b KC} {d m i a}
    (h : R.pay sec a d m i ≠ 0) :
    ∃ d' m' j, d = d' + toll b a ∧ m = m' + {a} ∧
      b.Clear m ∧ (tone b m i).1 = 0 ∧
      R.row.strike a j ≠ 0 ∧ sec d' m' (i - j) ≠ 0 := by
  unfold pay at h
  split at h
  case isFalse => exact (h rfl).elim
  rename_i p
  obtain ⟨ha, hd, hc, hf⟩ := p
  obtain ⟨j, hj⟩ : ∃ j, R.row.strike a j *
      sec (d - toll b a) (m - {a}) (i - j) ≠ 0 := by
    by_contra! k
    exact h (by simp only [k, integralZ_zero])
  exact ⟨_, _, j, (tsub_add_cancel_of_le hd).symm,
    (tsub_add_cancel_of_le (by simpa using ha)).symm, hc, hf,
    mul_ne_zero_iff.mp hj⟩

variable (e : ℤˣ) (d : Degree σ) (m : Ink b.Wave) (i : Beat)

theorem constant_def :
    R.constant e d m i =
      if d = 0 ∧ m = 0 ∧ i = 0 then R.pen.gc else 0 := by
  by_cases h : d = 0 ∧ m = 0 ∧ i = 0 <;> simp [constant, unit, Resting, h]

theorem active_def :
    R.active e d m i =
      if e = -1 ∧ d = Degree.ofToken .reset ∧ m = 0 ∧ i = 0 then R.row.reset
      else 0 := by
  by_cases he : e = -1
  · simp only [active, he, true_and, ite_true, tag]
    split
    case isTrue h =>
      simp only [unit, Resting, tsub_eq_zero_iff_le]
      exact if_congr (and_congr_left' ⟨fun g => le_antisymm g h, Eq.le⟩) rfl rfl
    case isFalse h =>
      have h' : d ≠ Degree.ofToken .reset := fun g => h g.ge
      rw [ite_eq_right (fun g => h' g.1)]
      rfl
  · simp [he, active]

@[simp] theorem constant_zero :
    R.constant e (0 : Degree σ) 0 0 = R.pen.gc := by
  rw [constant_def, ite_eq_left]
  exact ⟨rfl, rfl, rfl⟩

@[simp] theorem through_zero :
    R.through e (0 : Degree σ) = R.constant e (0 : Degree σ) := by
  funext m i
  simp [through, active_def, exterior, Degree.ofToken, Ne.symm (MI.basis_ne_zero _)]

@[simp] theorem stub_zero :
    R.stub e (0 : Degree σ) = R.constant e (0 : Degree σ) := by
  funext m i X
  simp [stub, exterior, Degree.ofToken, Ne.symm (MI.basis_ne_zero _)]

variable [Finite σ]

theorem fringe_congr {f g : Wick σ b} (h : ∀ k < d, f k m = g k m) :
    R.fringe f d m = R.fringe g d m := by
  have aux (t : Token) {x y : Wick σ b}
      (k : ∀ i < d, x i m = y i m) : tag t x d m = tag t y d m := by
    unfold tag
    split
    case isTrue h => exact k _ (MI.sub_lt h (MI.basis_ne_zero _))
    case isFalse => rfl
  rw [fringe, fringe, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  refine congrArg₂ (· + ·) (aux _ ?_) ?_
  · intro i hi
    rw [h i hi]
  · simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => aux _ (fun i hi => by rw [h i hi])

@[simp] theorem fringe_zero (f : Wick σ b) :
    R.fringe f 0 = 0 := by
  simp [fringe]

theorem D_congr (j) {f g : Wick σ b}
    (h : ∀ k ≤ d, f k m = g k m) :
    R.D j f d m = R.D j g d m := by
  simp only [D, Pi.add_apply, Pi.smul_apply,
    R.fringe_congr d m (fun k hk => h k hk.le), h d le_rfl]

theorem DD_congr (j k) {f g : Wick σ b}
    (h : ∀ l ≤ d, f l m = g l m) :
    R.DD j k f d m = R.DD j k g d m := by
  simp only [DD, Pi.add_apply, Pi.smul_apply]
  have two (x y) := R.D_congr d m x fun l hl =>
    R.D_congr l m y fun i hi => h i (hi.trans hl)
  rw [two, two k]

end Drive

namespace Tree

variable (x y : Tree σ b)

omit [Request] [Design] [Forecast]

theorem read_sub (d m i a) :
    (x - y).read d m i a = x.read d m i a - y.read d m i a := rfl

theorem jump_sub (d m i) :
    (x - y).jump d m i = x.jump d m i - y.jump d m i := rfl

theorem pay_sub (d m i a) :
    (x - y).pay d m i a = x.pay d m i a - y.pay d m i a := rfl

theorem ww_sub (d m i l) :
    (x - y).ww d m i l = x.ww d m i l - y.ww d m i l := rfl

theorem g_sub (e d m i) :
    (x - y).g e d m i = x.g e d m i - y.g e d m i := rfl

theorem sec_sub (d m i) :
    (x - y).sec d m i = x.sec d m i - y.sec d m i := rfl

theorem theta_sub (l e d m i) :
    (x - y).theta l e d m i = x.theta l e d m i - y.theta l e d m i := rfl

end Tree

namespace Tree

variable {T : Tree σ b} {U : Set K4} {r : Row b} {w : ℝ}
variable {d : Degree σ} {m : Ink b.Wave} {i : Beat} {p : ℝ}

theorem Harvest.jump_fruit (h : T.Harvest s r w d) (hne : T.jump d m i ≠ 0) :
    Fruit s r w d m i := by
  by_contra g
  exact hne (funext fun a => of_not_not (mt (h.support m i (.jump a) trivial) g))

theorem Harvest.pay_fruit (h : T.Harvest s r w d) (hne : T.pay d m i ≠ 0) :
    Fruit s r w d m i := by
  by_contra g
  exact hne (funext fun a => of_not_not (mt (h.support m i (.pay a) trivial) g))

theorem Paid.jump (h : T.Paid s U d m p) (i) : Price p (T.jump d m i) :=
  fun a => h.read i (.jump a) trivial

theorem Paid.pay (h : T.Paid s U d m p) (i) : Price p (T.pay d m i) :=
  fun a => h.read i (.pay a) trivial

theorem Paid.ww (h : T.Paid s U d m p) (i) {l} (hl : Rot s b l) :
    Price p (T.ww d m i l) :=
  h.read i (.ww l) hl

theorem Paid.mono (h : T.Paid s U d m p) {q} (hq : q ≤ p) :
    T.Paid s U d m q where
  read i a ha := (h.read i a ha).mono hq
  g e i X hd hm := (h.g e i X hd hm).mono hq
  sec i := (h.sec i).mono hq
  theta l e i X hl hx := (h.theta l e i X hl hx).mono hq

end Tree

/-! ## Count induction and wage arithmetic -/

namespace Degree
omit [Zoom] [Request] [Design] [Forecast]

abbrev ofStamp (a : σ) : Degree σ := MI.basis (.inr a)

/-- Stamp part. -/
abbrev stamps (d : Degree σ) : MI σ := d ∘ Sum.inr

@[simp] theorem stamps_zero : stamps (0 : Degree σ) = 0 := rfl

@[simp] theorem stamps_add (d e : Degree σ) : (d + e).stamps = d.stamps + e.stamps := rfl

@[simp] theorem stamps_ofToken (t) :
    stamps (ofToken t : Degree σ) = 0 :=
  funext fun _ => MI.basis_ne (by simp)

@[simp] theorem stamps_ofStamp (a : σ) :
    stamps (ofStamp a) = MI.basis a := by
  funext
  simp [stamps, ofStamp, MI.basis]

@[simp] theorem grade_ofStamp (a : σ) : (ofStamp a).grade = 0 :=
  grade_basis_stamp _

end Degree

namespace Count
omit [Request] [Design] [Forecast]

theorem zero : Count b (0 : Degree σ) 0 := by
  simpa using count_waves (σ := σ) b 0

theorem strike (a : Atom b) : Count b (toll b a : Degree σ) {a} := by
  simpa using count_waves (σ := σ) b {a}

theorem token (t) (ht : ∀ w, t ≠ .wave w) :
    Count b (Degree.ofToken t : Degree σ) 0 := by
  intro w
  rw [Degree.grade_ofToken, waves_zero, Degree.grade_zero]
  exact MI.basis_ne (ht w).symm

theorem stamp (k : σ) : Count b (Degree.ofStamp k) 0 := by
  intro w
  rw [Degree.grade_ofStamp, waves_zero, Degree.grade_zero]
theorem add_stamp {d : Degree σ} {m} (h : Count b d m) (k : σ) :
    Count b (d + Degree.ofStamp k) m := by
  simpa only [add_zero] using h.add (.stamp k)

theorem add_token {d : Degree σ} {m} (h : Count b d m) (t) (ht : ∀ w, t ≠ .wave w) :
    Count b (d + Degree.ofToken t) m := by
  simpa only [add_zero] using h.add (.token t ht)

theorem cancel {d e : Degree σ} {m n}
    (h : Count b (d + e) (m + n)) (k : Count b e n) : Count b d m := by
  intro w
  specialize h w
  rw [Degree.grade_add, waves_add, Degree.grade_add, Pi.add_apply,
    Pi.add_apply, k w] at h
  exact add_right_cancel h

theorem empty_of_le {d e : Degree σ}
    (h : Count b d 0) (he : e ≤ d) : Count b e 0 := by
  intro w
  specialize h w
  rw [waves_zero] at h ⊢
  exact Nat.eq_zero_of_le_zero ((he _).trans_eq h)

/-- Count induction. Use as
`
induction d, m, h using Count.induction with
| zero => ...
| token d m h t ht ih => ...
| stamp d m h k ih => ...
| strike d m h a ih => ...
`
-/
theorem induction [Finite σ]
    {P : ∀ d : Degree σ, ∀ m, Count b d m → Prop}
    (zero : P 0 0 .zero)
    (token : ∀ d m h t ht, P d m h →
      P (d + Degree.ofToken t) m (h.add_token t ht))
    (stamp : ∀ d m h k, P d m h →
      P (d + Degree.ofStamp k) m (h.add_stamp k))
    (strike : ∀ d m h a, P d m h →
      P (d + toll b a) (m + {a}) (h.add (.strike a)))
    (d m h) : P d m h := by
  induction m using Multiset.induction generalizing d with
  | empty =>
    induction d using MI.induction with
    | zero => exact zero
    | step d i ih =>
      have hd := h.empty_of_le le_self_add
      cases i with
      | inl t =>
        have ht (w) : t ≠ .wave w := by
          rintro rfl
          have := h.empty_of_le le_add_self w
          simp [Degree.grade] at this
        exact token d 0 hd t ht (ih hd)
      | inr k => exact stamp d 0 hd k (ih hd)
  | cons a m ih =>
    revert h
    rw [← Multiset.singleton_add, add_comm]
    intro h
    have le := h.waves_le
    rw [waves_add, waves_singleton] at le
    have lt : toll b a ≤ d := le_add_self.trans le
    obtain ⟨e, he⟩ := exists_add_of_le lt
    rw [add_comm] at he
    subst d
    exact strike e m _ a (ih _ (h.cancel (.strike a)))

end Count

namespace Wage
variable (W : Wage b) (s : Stage)

theorem sum_zero : W.sum s (0 : Degree σ) 0 = 0 := by
  simp [Wage.sum]

theorem sum_add (d e : Degree σ) (m n) :
    W.sum s (d + e) (m + n) = W.sum s d m + W.sum s e n := by
  simp only [Wage.sum, Degree.grade_add, MI.weight_add,
    Multiset.map_add, Multiset.sum_add]
  exact add_add_add_comm ..

theorem sum_token (t) :
    W.sum s (Degree.ofToken t : Degree σ) 0 = W.token s t := by
  simp [Wage.sum]

theorem sum_stamp (k : σ) :
    W.sum s (Degree.ofStamp k) 0 = 0 := by
  simp [Wage.sum]

theorem sum_strike (a : Atom b) :
    W.sum s (toll b a : Degree σ) {a} = W.strike a := by
  simp [Wage.sum, toll, token]

theorem sum_add_token (d : Degree σ) (m t) :
    W.sum s (d + Degree.ofToken t) m = W.sum s d m + W.token s t := by
  simpa only [add_zero, sum_token] using W.sum_add s d (Degree.ofToken t) m 0

theorem sum_add_stamp (d : Degree σ) (m k) :
    W.sum s (d + Degree.ofStamp k) m = W.sum s d m := by
  simpa only [add_zero, sum_stamp] using W.sum_add s d (Degree.ofStamp k) m 0

end Wage

section
omit [Zoom] [Request] [Design] [Forecast]
variable [Finite σ] (τ T : ℝ) {A : Type}

theorem chargeFee_zero :
    chargeFee τ T (0 : Degree σ) (0 : Ink A) = 0 := by
  simp [chargeFee]

theorem chargeFee_add (d e : Degree σ) (m n : Ink A) :
    chargeFee τ T (d + e) (m + n) = chargeFee τ T d m + chargeFee τ T e n := by
  simp only [chargeFee, MI.size_add, Multiset.card_add, Nat.cast_add]
  ring

theorem chargeFee_token (t) :
    chargeFee τ T (Degree.ofToken t : Degree σ) (0 : Ink A) = T := by
  simp [chargeFee, Degree.ofToken]

theorem chargeFee_add_token (d : Degree σ) (m : Ink A) (t) :
    chargeFee τ T (d + Degree.ofToken t) m = chargeFee τ T d m + T := by
  simpa only [add_zero, chargeFee_token] using chargeFee_add τ T d (Degree.ofToken t) m 0

theorem chargeFee_stamp (k : σ) :
    chargeFee τ T (Degree.ofStamp k) (0 : Ink A) = T := by
  simp [chargeFee, Degree.ofStamp]

end

section
omit [Request] [Design] [Forecast]

theorem chargeFee_strike [Finite σ] (τ T : ℝ) (a : Atom b) :
    chargeFee τ T (toll b a : Degree σ) {a} = τ := by
  simp [chargeFee, toll, Degree.ofToken]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
