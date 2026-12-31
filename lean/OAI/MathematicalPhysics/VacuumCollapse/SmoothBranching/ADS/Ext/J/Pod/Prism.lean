module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Pod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadCane

/-!
# Prism: single-frequency solves for the raw junction

See the recursive solves and the stage budget specifications; this
file gives the slot-level vocabulary. We work throughout in **Penrose
scaling**. Pilot unscaled. Positive-degree forcing (both halves,
including the loads of the station equation) will be fed to these
operations to solve the hard equation with slot or the
soft tangential equation in gauge.

Throughout a varying pilot and pilot shift are permitted. The fields
are kept in literal beats even as pilot and velocity vary.
In particular the secondary `shift` derivative can mark
a tiny frequency change without redefining the Fourier convention.

ADS jbelt.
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

/-! ## Prism

Work at one `Stage`, `Book`, and pilot. `rho` is a DC velocity per
wave. `delta` is a much tinier frequency adjustment (not a velocity).

The soft split tests `q` (the **second** coordinate of literal
frequency). When soft, `tone` is the actual beat: offset plus cue
for the ink.

`damp` is the frequency shift chosen for solving, relative to
the literal frequency. It incorporates `rho` in the hard case
(in the soft case the contribution vanishes). On dry, soft terms
it also removes the slow part completely. This is slightly different
from a constant-frequency solve moved to the literal label: here
we solve exactly at the new label and **keep** the discrepancy
in the derivative, tagging it at the next order. See the drive.
-/

structure Prism (s : Stage) (b : Book) where
  G : Rest
  rho : b.Wave → K
  delta : b.Wave → K

def SoftInk (b : Book) (m : Ink b.Wave) : Prop :=
  (b.charge m.word).2 = 0

def tone (b : Book) (m : Ink b.Wave) (i : Beat) : Beat :=
  i + b.cue m

def still (i : Beat) : Beat := (i.1, 0)

/-- Warp taper for exterior inputs. -/
def collar (s : Stage) (X : K4) : K :=
  K.smoothTransition (9 - Soft.lane s X ^ 2)

/-- Wing cutoff for reading the current. -/
def wing (s : Stage) (e : ℤˣ) (x : K) : K :=
  K.smoothTransition (mon s.bandN * ((e : ℤ) * x) - 1) *
    K.smoothTransition (2 - mon s.pitchR * ((e : ℤ) * x))

abbrev slot (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) :=
  b.slot s (freq s b m i)

namespace Prism

variable {s : Stage} {b : Book} (π : Prism s b)

structure Valid : Prop where
  stage : s.Valid
  pilot : Soft.Calm s π.G
  book : b.Valid s
  lifts_rho : Lifts π.rho
  lifts_delta : Lifts π.delta
  ann : Annihilates b π.rho
  rho : Price (s.fy 1) π.rho
  delta : Price (s.fy (s.v 234.7)) π.delta

abbrev pen := Soft.pen s π.G

/-- Slot profile at literal frequency. -/
def pin (m : Ink b.Wave) (i : Beat) : MF :=
  match slot s b m i with
  | some (a,j) =>
      s.frame.modulate (s.sound j) ((s.keys π.G).pin (b.letterNote s a))
  | none => 0

end Prism

/-! ### Solving apertures -/

/-- Gap costs (input and output widths), in F exponents, unweighted.
`dry` means the solve belongs to the unloaded problem. -/
structure Lens where
  dry : Prop
  inner : ℝ
  rim : ℝ

namespace Lens
variable (s : Stage) (b : Book) (L : Lens)

/-- When the cheaper short-belt solver is used at soft frequencies. -/
def Brief (m : Ink b.Wave) : Prop :=
  L.dry ∧ m ≠ 0

open Classical in
/-- Effective beat on soft frequencies. -/
def change (k : Beat) : Beat := if L.dry then still k else k

end Lens

namespace Prism

variable {s : Stage} {b : Book} (π : Prism s b)
variable (L : Lens) (e : ℤˣ) (m : Ink b.Wave) (i : Beat)

open Classical in
def damp : K :=
  if SoftInk b m then
    s.sound (L.change (tone b m i)) - s.sound (tone b m i)
  else m.word.dot (π.rho + π.delta) + (s.sound (still i) - s.sound i)

/-- The remaining (tiny) shift, to be charged its own token. -/
def tail : K := m.word.dot π.rho - π.damp L m i

def dress := s.frame.modulate (π.damp L m i)
def undress := s.frame.modulate (-π.damp L m i)

/-- Linearization of one term **viewed at the literal frequency**. -/
def Ld (h : MF) : MF :=
  π.undress L m i (π.pen.L (π.dress L m i h))

/-! ### Solvers

Zero guard for hard frequencies, so that even on inappropriate data,
zero input gives zero output (regardless of choice). -/

open Classical in
def glass (f : MF) (a : KC) : MF × KC :=
  let y := π.dress L m i (π.pin m i)
  let h := π.dress L m i f
  let z := if h = 0 ∧ a = 0 then (0 : MF × KC) else π.pen.answer y h a
  (π.undress L m i z.1, z.2)

open Classical in
def balsa (f : MF) : MF :=
  let k := L.change (tone b m i)
  let op := if L.Brief b m then Soft.plume s (e : ℤ)
    else Soft.tug s (e : ℤ) L.inner L.rim
  π.undress L m i (op π.G k (-(π.dress L m i f)))

open Classical in
/-- The raw response (before pinning a soft solution). -/
def cast (f : MF) (a : KC) : MF × KC :=
  if SoftInk b m then (π.balsa L e m i f, 0)
  else π.glass L m i f a

/-- Read the jump coordinates (will be applied to a quiet-active difference). -/
def mark (h : MF) : Soft.Ribbon :=
  let k := tone b m i
  Soft.keep s k (Soft.mid s π.G k h)

open Classical in
/-- Pin to zero at MID (no-op on hard frequencies). -/
def bind (h : MF) : MF :=
  if SoftInk b m then
    let k := tone b m i
    let u := Soft.pins s k (Soft.mid s π.G k h)
    h - π.undress L m i (Soft.warp s π.G (L.change k) u)
  else h

/-- Script insertion (for dry terms with no Ink). -/
def needle (u : Soft.Ribbon) : MF :=
  s.frame.modulate (s.sound i - s.sound (still i))
    (Soft.needle s (e : ℤ) π.G (still i) u)

end Prism

/-! ## Specifications -/

/-- Frequency where the geometry applies (no requirement of admissibility
for the solvers on zero input at other frequencies). -/
structure Live (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) : Prop where
  ink : m.card ≤ s.shelves
  sector : b.Sector s m
  tick : Soft.Tick s i

/-- Wider gap at zero offset (unless a slot). -/
def Strong (s : Stage) (b : Book) (m : Ink b.Wave) : Prop :=
  ¬SoftInk b m → slot s b m 0 = none →
    s.Gap (s.frame.lab (b.charge m.word)) s.pairGap

/-- Wider gaps on the hard frequencies involved in computing at a
particular ink with slow offsets. -/
def Keen (s : Stage) (b : Book) (m : Ink b.Wave) : Prop :=
  ∀ n ≤ m, b.Sector s n → Strong s b n

/-- A common price width, leaving room for repeatedly taking
derivatives at that width. -/
abbrev era (s : Stage) := s.fy (s.v 1)

structure Tine (s : Stage) (b : Book) (m : Ink b.Wave) (i : Beat) (f : MF) : Prop
    extends b.Cane s m (s.sound i) f where
  sym : SymF f
  uniform : UniformZ (era s) f
  live : f ≠ 0 → Live s b m i

/-- Aperture validity. -/
structure Lens.Valid (s : Stage) (L : Lens) : Prop extends Soft.Ease s L.inner L.rim where
  width : 0.15 * s.w ≤ L.rim

/-- Support condition for a solver input or output. -/
structure ShortAt (s : Stage) (b : Book) (L : Lens) (r : ℝ)
    (m : Ink b.Wave) (f : MF) : Prop where
  gap : Function.support f ⊆ Soft.gap s r
  core : L.Brief b m → Function.support f ⊆ Soft.core s

/-- Qualification of input for the cast. -/
structure Entry (s : Stage) (b : Book) (L : Lens)
    (m : Ink b.Wave) (i : Beat) (f : MF) (a : KC) : Prop
    extends Tine s b m i f, ShortAt s b L L.inner m f where
  goal : a ≠ 0 → Live s b m i ∧ ¬SoftInk b m ∧ slot s b m i ≠ none

namespace Prism

variable {s : Stage} {b : Book} (π : Prism s b) (L : Lens)

/-- Label of dressed fields. -/
def label (m : Ink b.Wave) (i : Beat) : Label :=
  s.frame.lab (freq s b m i + (π.damp L m i, 0))

/-- Specification of the cast. -/
structure Exit (e : ℤˣ) (m : Ink b.Wave) (i : Beat)
    (f : MF) (a : KC) (h : MF) (t : KC) : Prop
    extends Tine s b m i h, ShortAt s b L L.rim m h where
  sec : t ≠ 0 → Live s b m i ∧ ¬SoftInk b m ∧ slot s b m i ≠ none
  balsa : SoftInk b m → NormalF h ∧
    Set.EqOn (keepOff 2 (π.Ld L m i h + f)) 0 (Soft.verge s (e : ℤ))
  glass : ¬SoftInk b m → Light h ∧
    keepOff 1 (π.Ld L m i h + f) = t • π.pin m i ∧ listen (π.pin m i) h = a
  clean : Live s b m i → ¬SoftInk b m →
    π.pen.Clean (π.label L m i) (π.dress L m i (π.pin m i)) (π.dress L m i f) a
      (π.dress L m i h) t

/-- Pinning of a field already straight near MID. -/
structure Bound (m : Ink b.Wave) (i : Beat) (h k : MF) : Prop where
  tine : Tine s b m i k
  eqn : π.Ld L m i k = π.Ld L m i h
  support (X) : h X ≠ k X → |Soft.lane s X| < 5
  fall : Soft.EvenFall s (k - h)
  pins : SoftInk b m →
    Soft.pins s (tone b m i) (Soft.mid s π.G (tone b m i) k) = 0

/-- Specification of the needle, at the zero ink. -/
structure Stitch (i : Beat) (u : Soft.Ribbon) (h : ℤˣ → MF) : Prop where
  tine (e) : Tine s b 0 i (h e)
  support (e) : Function.support (h e) ⊆ Soft.gap s (5 * s.w)
  fall (e) : Soft.EvenFall s (h e)
  pins (e) : Soft.pins s i (Soft.mid s π.G i (h e)) = 0
  verge (L : Lens) : L.dry → ∀ e, Set.EqOn (π.Ld L 0 i (h e)) 0 (Soft.verge s (e : ℤ))
  jump : π.mark 0 i (h 1 - h (-1)) = u

/-- Tariff for a cast. -/
def Pays (s : Stage) (b : Book) (L : Lens) (m : Ink b.Wave) (i : Beat) (τ : ℝ) :=
  overhead s ≤ τ ∨
    (L.Brief b m ∧ (rent s ≤ τ ∨
      (discount s ≤ τ ∧ (Live s b m i → i.1 = 0 ∧ Strong s b m))))

end Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
