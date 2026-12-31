module

public import OAI.NumberTheory.Langlands.BlochKato.Movie
public import OAI.NumberTheory.Langlands.BlochKato.SW.Calm
public import OAI.NumberTheory.Langlands.BlochKato.Shape

/-!
# The ordinary patches

Relative and axis patches. Real temperature, measure, and passage from
each beam over an exceptional phase pair. A wave of widths with scalar
picks (for rounding complex numbers as calibrated physical operations).
Ledger and totals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open TimeGroup _root_.MeasureTheory Filter
open scoped Topology

inductive Patch
  | rel
  | axis (low : Bool) (p : Nat.Primes)
deriving DecidableEq

abbrev patch (p : Nat.Primes) : Beam → Patch
| .h => .axis false p
| .v => .axis true p
| .leg _ => .rel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

namespace Patch

/-- The multiplier to one axis. `y` is the pitch. -/
def fee (a : Patch) (i : Bool) (y : ℝ) : ℝ :=
  match a with
  | .rel => if i then Real.exp y else 1
  | .axis j _ => if j = i then 1 else 0

/-- The multiplier to ray. -/
def contact (a : Patch) (y r : ℝ) : ℝ :=
  match a with
  | .rel => min 1 (r * Real.exp y)
  | .axis i _ => if i then r else 1

lemma fee_nonneg (a i y) : 0 ≤ fee a i y := by
  cases a <;> unfold fee <;> split <;> positivity

@[fun_prop] lemma continuous_fee (a i) : Continuous (fee a i) := by
  cases a
  · cases i
    · exact continuous_const
    · exact Real.continuous_exp
  · exact continuous_const

@[fun_prop] lemma continuous_contact (a r) : Continuous (contact a · r) := by
  cases a
  · exact continuous_const.min (continuous_const.mul Real.continuous_exp)
  · exact continuous_const

section
variable (C : Reel K) (k : ℕ)

structure Space where
  carrier : Type
  [meas : MeasurableSpace carrier]

attribute [instance] Space.meas

abbrev space : Patch → Space
| .rel => ⟨TimeGroup (C.G k)⟩
| .axis _ p => ⟨Phase (C.G k) p⟩

abbrev X (a : Patch) := (space C k a).carrier

def μ : (a : Patch) → Measure (a.X C k)
| .rel => kappa (C.G k)
| .axis _ p => phaseMeasure (C.G k) p

def pull (p : Nat.Primes) : (b : Beam) → PhasePair (C.G k) p → (patch p b).X C k
| .h => Prod.fst
| .v => Prod.snd
| .leg n => C.leg k n

@[fun_prop] lemma measurable_pull (p b) : Measurable (pull C k p b) := by
  cases b
  · exact measurable_fst
  · exact measurable_snd
  · exact (continuous_phaseLeg ..).measurable

variable {C k}

def y : (a : Patch) → a.X C k → ℝ
| .rel => fun z => z.1.toAdd
| .axis .. => fun _ => 0

def label : (a : Patch) → a.X C k → C.A k
| .rel => C.record k
| .axis .. => fun w => C.record k (C.flag k w)

def Mask : (a : Patch) → a.X C k → Prop
| .rel => fun z => C.paint (C.blur k z).2 = 1
| .axis .. => fun _ => True

@[fun_prop] lemma measurable_y (a : Patch) : Measurable (a.y (C:=C) (k:=k)) := by
  cases a
  · exact measurable_fst
  · exact measurable_const

lemma crisp_label (a : Patch) : Crisp (a.label (C:=C) (k:=k)) := by
  refine ⟨(Set.finite_univ.subset (Set.subset_univ _)).countable, fun l => ?_⟩
  cases a
  · exact ((isClosed_discrete {l}).preimage (C.continuous_record k)).measurableSet
  · exact ((isClosed_discrete {l}).preimage ((C.continuous_record k).comp
      (C.continuous_flag k))).measurableSet

lemma measurable_mask (a : Patch) : MeasurableSet {z : a.X C k | a.Mask z} := by
  cases a
  · exact ((isClosed_discrete {1}).preimage (C.paint.continuous.comp
      (continuous_snd.comp (C.blur k).continuous))).measurableSet
  · exact MeasurableSet.univ

end
end Patch

variable {n : ℕ} {B : Movie K n 1}

/-- A wave of widths and scalar picks for channel rounding. -/
structure Wave (B : Movie K n 1) where
  I : Type
  U : UFrame I
  k : I → ℕ
  pick : ∀ i, ℂ → B.D.W (k i)

namespace Wave

variable (W : Wave B)

abbrev X (a : Patch) (i : W.I) := a.X B.C (W.k i)
abbrev μ (a : Patch) (i : W.I) := a.μ B.C (W.k i)

/-- Ordinary fields. -/
abbrev Air (E : Type) := (a : Patch) → ∀ i, W.X a i → E

abbrev Ray (p : Nat.Primes) (i : W.I) := PhasePair (B.C.G (W.k i)) p
abbrev leg (p : Nat.Primes) (i : W.I) := legMeasure (B.C.G (W.k i)) p

abbrev Ω (p : Nat.Primes) := (i : W.I) × W.Ray p i
abbrev Dot (p : Nat.Primes) := W.U.Spot (W.leg p)

variable {p : Nat.Primes}

abbrev pull (b : Beam) (i : W.I) (z : W.Ray p i) := Patch.pull B.C (W.k i) p b z

def atBeam {E : Type} (f : W.Air E) (b : Beam) (i : W.I) (z : W.Ray p i) :=
  f (patch p b) i (W.pull b i z)

abbrev pitch (b : Beam) (i : W.I) (z : W.Ray p i) := (patch p b).y (W.pull b i z)
abbrev label (b : Beam) (i : W.I) (z : W.Ray p i) := (patch p b).label (W.pull b i z)

@[fun_prop]
lemma measurable_pull (b : Beam) (i : W.I) : Measurable (W.pull (p:=p) b i) :=
  Patch.measurable_pull ..

lemma calm_beam {E : Type} [TopologicalSpace E] (f : W.Air E) (h : ∀ a, Calm (f a))
    (b : Beam) : Calm (W.atBeam (p:=p) f b) :=
  (h _).pull (W.measurable_pull b)

end Wave

/-- Common deck of support. -/
structure Deck where
  span : ℝ
  span_nonneg : 0 ≤ span
  primes : Finset Nat.Primes

namespace Deck

variable (D : Deck)

def patches : Finset Patch :=
  insert .rel (Finset.univ.biUnion fun i => D.primes.image (.axis i))

@[simp] lemma rel_mem : Patch.rel ∈ D.patches := Finset.mem_insert_self ..

@[simp] lemma axis_mem {i p} : Patch.axis i p ∈ D.patches ↔ p ∈ D.primes := by
  cases i <;> simp [patches]

variable {W : Wave B}

def zone {C : Reel K} {k : ℕ} (a : Patch) : Set (a.X C k) :=
  {z | a ∈ D.patches ∧ |a.y z| ≤ D.span}

lemma measurable_zone {C : Reel K} {k : ℕ} (a : Patch) :
    MeasurableSet (D.zone (C:=C) (k:=k) a) := by
  unfold zone
  by_cases a ∈ D.patches
  · simpa [*] using measurableSet_le (a.measurable_y (C:=C) (k:=k)).norm
      (measurable_const (a:=D.span))
  · simp [*]

/-- Bounded measurable fields supported on the deck. -/
structure Tight {E : Type} [TopologicalSpace E] [Zero E] (f : W.Air E) : Prop where
  calm (a) : Calm (f a)
  off (a i z) : z ∉ D.zone a → f a i z = 0

/-- Total fees at one width. -/
def total {C : Reel K} {k : ℕ} (f : (a : Patch) → a.X C k → ℝ) :=
  ∑ a ∈ D.patches, ∫ z, f a z ∂a.μ C k

def due (f : W.Air ℝ) (i : W.I) :=
  D.total (fun a => f a i)

def value (f : W.Air ℝ) :=
  limUnder W.U.f (D.due f)

end Deck

/-- Multiply by the factor for billing a single axis. -/
def along {W : Wave B} (j : Bool) (f : W.Air ℝ) : W.Air ℝ :=
  fun a i z => a.fee j (a.y z) * f a i z

end OAI.NumberTheory.Langlands.BlochKato.SW
