module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical

namespace BSD.P2.Primary

open SharedCat

variable {ι : Type}

open Real Filter

/-! ## Showcases

The index `N` is a large integer; `dimAxes ι` the number of all axes.
`δ > 0` fixed. -/

def dimAxes (ι : Type) : ℕ := Nat.card ι + 1

namespace Showcase

/-- List size for positive axes. -/
def qty (ι : Type) (N : ℕ) := N ^ (200 * dimAxes ι + 1)

/-- Small relative error. -/
def rel (N : ℕ) (δ : ℝ) := (N : ℝ) ^ (-δ)

/-- Even smaller than the Gaussian tail probabilities. -/
def tiny (ι : Type) (N : ℕ) := exp (-((N : ℝ) ^ (300 * dimAxes ι)))

/-- Bounding the initial band centers. -/
def range (ι : Type) (N : ℕ) : ℝ := (N : ℝ) ^ (500 * dimAxes ι)

end Showcase


/-- Predicates intended as

* unit-cost bound: height ≤ trace × bound (on [0,1] flags)
* local similarity at duration `α`:
  specialization distance, between the images of `α • f` and `α • g`,
  is ≤ `α` times error (with **mass-one** normalization on X).
-/
structure Effects (X : Type*) [CompleteLattice X] (V : Type) where
  weight : V → ℝ
  weight_nonneg (v) : 0 ≤ weight v
  jump : V → ℝ
  cheap : Score X → ℝ → Prop
  cheap_mono {f : Score X} (hf : 0 ≤ f) : Monotone (cheap f)
  similar : Score X → Score X → V → (α err : ℝ) → Prop

variable {I : Ink ι}

/-- Lots of labels, with one replacement label per axis and a star tint.
`zone` is the target high band location. `M` are the step currencies. -/
structure Showcase (I : Ink ι) where
  low : ∀ i, Finset (I.Paint i)
  high : ∀ i, I.Paint i
  tests : ∀ i, Set (I.Paint i)
  star : Finset I.Color
  tints : Set (Finset I.Color)
  zone : ℝ
  bandM : ℝ
  M : ι → ℝ

namespace Blob

/-- At least wide enough. -/
structure Wide (W : ℝ) (N : ℕ) (a : Blob I) : Prop extends OK W a where
  height : 1 / (N : ℝ)^4 ≤ a.B.h
  length : 1 / (N : ℝ)^4 ≤ a.B.len


/-- Wide enough, but a small and shallow rectangle. -/
structure TinyBox (W : ℝ) (N : ℕ) (a : Blob I) : Prop extends a.Wide W N where
  short : a.B.len ≤ 1 / N
  thin : a.B.h ≤ a.B.len / √N
  steep : ∀ i, √N ≤ a.k i

end Blob

namespace Showcase

variable (s : Showcase I)

/-- An initial test to be recovered. -/
structure Test (a : Blob I) : Prop where
  tint : a.tint ∈ s.tints
  labels : ∀ i, a.paint i ∈ s.tests i

structure Low (a : Blob I) : Prop where
  tint : a.tint = s.star
  labels : ∀ i, a.paint i ∈ s.low i

structure Old [LT ι] (i : ι) (a : Blob I) : Prop where
  tint : a.tint = s.star
  labels : ∀ j, a.paint j ∈ s.low j ∨ a.paint j ∈ s.tests j ∨
    (j < i ∧ a.paint j = s.high j)

structure New [LE ι] (i : ι) (a : Blob I) : Prop where
  tint : a.tint = s.star
  labels : ∀ j, a.paint j ∈ s.low j ∨ (j ≤ i ∧ a.paint j = s.high j)

def swap [DecidableEq ι] (i : ι) (a : Blob I) : Blob I :=
  { a with paint := Function.update a.paint i (s.high i) }

def Launch (N : ℕ) (a : Blob I) := |a.B.x| ≤ range ι N

def AtZone (N : ℕ) (a : Blob I) := |a.B.x - s.zone| ≤ 1 / N


variable [Fintype ι] {X : Type*} [CompleteLattice X] {V : Type}

/-- Comparison list to some flags fulfilling `P`, total parameter
at the given target (up to relative error). Places are distinct. -/
def Echo (g : Layout I X) (e : Effects X V) (N : ℕ) (δ : ℝ) (a : Blob I)
    (target : ℝ) (P : V → Blob I → Prop) :=
  ∃ (S : Finset V) (α : V → ℝ),
    (∀ v ∈ S, 0 < α v ∧ ∃ b, P v b ∧
      e.similar (g.simplex a) (g.simplex b) v (α v) (tiny ι N)) ∧
    |∑ v ∈ S, e.weight v * α v - target| ≤ rel N δ * target

/-- Comparison lists through slightly varying translation windows.
`jump` records that lists for disjoint windows can be combined. -/
def BandEcho (g : Layout I X) (e : Effects X V) (W : ℝ) (N : ℕ) (δ : ℝ) (a : Blob I)
    (P : Blob I → Prop) :=
  ∀ l r : ℝ, -1 ≤ l → r ≤ 1 → 1 / (N : ℝ)^4 ≤ r - l →
    Echo g e N δ a
      (s.bandM * (a.B.h / W * I.frac a.tint * (exp r - exp l)))
      (fun v b ↦ b.B = a.B.trans (e.jump v) ∧ b.B.x - s.zone ∈ Set.Ioc l r ∧
        b.k = a.k ∧ P b)


/-- Input to the criterion at one scale. Also need `Layout.Good`. -/
structure Good [LinearOrder ι] (g : Layout I X) (e : Effects X V)
    (W : ℝ) (N : ℕ) (δ : ℝ) : Prop where
  zone : 3 ≤ s.zone
  bandM_pos : 0 < s.bandM
  M_pos (i) : 0 < s.M i
  tests (i) : (s.tests i).Nonempty
  all : univ ∈ s.tints
  star : 1 / log N ≤ I.frac s.star
  qty_lo (i) : qty ι N ≤ (s.low i).card
  qty_hi (i) : (s.low i).card ≤ 2 * qty ι N
  inj_low {c} (hc : c ∈ s.star) (i) :
    Set.InjOn (fun l ↦ l c) (s.low i : Set (I.Paint i))
  high_low {c} (hc : c ∈ s.star) (i) : ∀ l ∈ s.low i, s.high i c ≠ l c

  midnight {a : Blob I} (hw : a.TinyBox W N) (hb : a.B.x ≤ -(range ι N / 2)) (hl : s.Low a) :
    e.cheap (g.simplex a) (tiny ι N)
  launch {a : Blob I} (hw : a.Wide W N) (hx : Launch N a) (hl : s.Low a ∨ s.Test a) :
    e.cheap (g.simplex a) (s.bandM * tiny ι N)
  fresh {a : Blob I} (hw : a.TinyBox W N) (hx : s.AtZone N a) (hl : s.Low a) :
    e.cheap (g.simplex a) (s.bandM * (1 + rel N δ))
  echo_low {a : Blob I} (hw : a.Wide W N) (hx : Launch N a) (hl : s.Low a) :
    s.BandEcho g e W N δ a s.Low
  echo_test {a : Blob I} (hw : a.Wide W N) (hx : Launch N a) (hl : s.Test a) :
    s.BandEcho g e W N δ a (fun b ↦ b.paint = a.paint ∧ s.star ⊆ b.tint)

  old (i) {a : Blob I} (hw : a.Wide W N) (hx : s.AtZone N a) (hl : s.Old i a) :
    e.cheap (g.simplex a) (s.M i * tiny ι N)
  new (i) {a : Blob I} (hw : a.TinyBox W N) (hx : s.AtZone N a) (hl : s.New i a) :
    e.cheap (g.simplex a) (s.M i * (1 + rel N δ))
  echo_swap (i) {a : Blob I} (hw : a.Wide W N) (hx : s.AtZone N a) (hl : s.Old i a)
      (hk : 0 < a.k i) (hsmall : a.k i * a.B.h ≤ 1 / √N) :
    Echo g e N δ a (s.M i / a.k i) (fun _ b ↦ b = s.swap i a)

end Showcase


/-! ## The criterion -/

variable (X : ℕ → Type) [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
  [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]

/-- Additional conclusions about the transport, in the presence of
more structure. -/
abbrev Rider :=
  ∀ (u : Ultrafilter ℕ) (Y : Type) [CompleteLattice Y] [MetricSpace Y]
    [LengthLattice Y] [CompleteSpace Y], Transport u X Y → Prop

variable {X}

def Reaches {u : Ultrafilter ℕ}
    {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
    (tr : Transport u X Y) [Fintype ι]
    {I : ℕ → Ink ι} (g : ∀ n, Layout (I n) (X n)ᵒᵈ) (s : ∀ n, Showcase (I n))
    (W : ℝ) :=
  ∀ (a : ∀ n, Blob (I n)) (B : FreqBox) (k : ι → ℝ), (∀ i, 0 < k i) →
    ∀ (m : ℝ), 0 < m →
      (∀ᶠ n in atTop, (s n).Test (a n) ∧ (a n).OK W ∧ (a n).B = B ∧
        (a n).k = k ∧ (I n).frac (a n).tint = m) →
      tr.Rec (fun n ↦ ((g n).simplex (a n)).op)


/-- Criterion for recovery from rectangular layout and showcase
estimates. This is a property of a sequence of lattices with
additional structure, coming from a specific construction, not
expected to hold in general.

`X` is a sequence of mass-`W` lattices; the caller can choose **any**
rectangular layout and showcase data meeting the estimates. The
cofinal ultrafilter is on ℕ even though [H] uses an ultrafilter
over an additional, auxiliary index: transport acts on tests not
depending on that auxiliary index; the primary limit can just use
the image ultrafilter. -/
def Criterion (W : ℝ) {V : ℕ → Type} (e : ∀ n, Effects (X n)ᵒᵈ (V n)) (r : Rider X) :=
  ∀ {ι : Type} [Nonempty ι] [Fintype ι] [LinearOrder ι] {I : ℕ → Ink ι}
    (g : ∀ n, Layout (I n) (X n)ᵒᵈ) (s : ∀ n, Showcase (I n)) (δ : ℝ),
    0 < δ → (∀ n, size (⊤ : X n) = W) →
    (∀ᶠ n in atTop, (g n).Good W ∧ (s n).Good (g n) (e n) W n δ) →
    ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop ∧
      ∃ (Y : Type) (_ : CompleteLattice Y) (_ : MetricSpace Y) (_ : LengthLattice Y)
        (_ : CompleteSpace Y) (tr : Transport u X Y),
        r u Y tr ∧ Reaches tr g s W

end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
