module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Data
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Reed: the elementary moves we ask to recover

The jet kernel in either orientation is detected by single tests of
growing steepness. Frequency bands and the projections of interest on
the abstract window are specified directly by means of these kernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Topology

namespace BSDSpec.Timepiece.Reed

/-- A closed nonempty interval. Singletons allowed. -/
abbrev Band := NonemptyInterval ℝ

def In (L : ℝ) (J : Band) := 0 ≤ J.fst ∧ J.snd ≤ L

def clip (L x : ℝ) := max 0 (min L x)

def clipBand (L : ℝ) (J : Band) : Band :=
  ⟨(clip L J.fst, clip L J.snd),
    max_le_max le_rfl (min_le_min le_rfl J.fst_le_snd)⟩

def flipBand (L : ℝ) (J : Band) := NonemptyInterval.pure L - J

/-- From 0 up to x (clipped to the available width L). -/
def left (L x : ℝ) : Band := ⟨(0, clip L x), le_max_left ..⟩

/-- From x to L (clipped). -/
def right (L x : ℝ) : Band := flipBand L (left L (L - x))

/-- Two kinds of projection, each taking a frequency interval as
parameter; Taylor additionally takes a center. -/
inductive Move (K : Type)
  | freq (J : Band)
  | taylor (J : Band) (a : K)

variable {K : Type} [NormedField K]

/-- Valid Taylor data for J in the aperture.
If J is not initial then only unit centers are allowed. -/
def Taylor (L : ℝ) (J : Band) (a : K) :=
  In L J ∧ ‖a‖ ≤ 1 ∧ (J.fst = 0 ∨ ‖a‖ = 1)

/-- Convention outside valid Taylor data. -/
def sanitize (J : Band) (a : K) :=
  if J.fst = 0 then (if ‖a‖ ≤ 1 then a else 0)
  else (if ‖a‖ = 1 then a else 1)

/-- Convention on parameters so all formulas are total: clip the band,
then sanitize the center if necessary. -/
def Move.normalize (L : ℝ) : Move K → Move K
  | .freq J => .freq (clipBand L J)
  | .taylor J a => .taylor (clipBand L J) (sanitize (clipBand L J) a)

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C]
  {X Y : C} {len : C → ℝ} {L : Levels}

def Projects (f : End X) (onto away : Subobject X) :=
  f * f = f ∧ imageSubobject f = onto ∧ kernelSubobject f = away

def wire (f : X ⟶ Y) (e : End X) (d : End Y) :=
  e ≫ f = f ≫ d

/-- A candidate system of projection operators.
Boolean argument: false is ordinary orientation, true is reversed. -/
structure Keys (K : Type) (M : Type) (W : Windows p len L) where
  width : M → ℝ
  op (i : L.Index) : M → Bool → Move K → End (W.V i)

variable {M : Type} {W : Windows p len L}

def Keys.jet (k : Keys K M W) (i) (μ) (b) (a) (s) :=
  kernelSubobject (k.op i μ b (.taylor (left (k.width μ) s) a))

/-- Frequency band on a marker (J in aperture). -/
def Keys.H (k : Keys K M W) (i) (μ) (b) (J : Band) :=
  k.jet i μ b 0 J.fst ⊓ k.jet i μ (!b) 0 (k.width μ - J.snd)

/-- The elementary system for the given stack of test data. -/
structure Elementary (S : Stack K M W) (k : Keys K M W) : Prop where
  width : k.width = S.width
  normalize (i μ b t) : k.op i μ b t = k.op i μ b (t.normalize (k.width μ))
  /-- Jet at center a, through order s, detected by steep discs. -/
  limit (i μ) (a : Center K) (s) (hs : 0 ≤ s) (hs' : s ≤ k.width μ) :
    Tendsto (fun r : ℚ≥0 => gap len
        (S.cut i (oneTest μ ⟨a, (r : ℝ), by positivity⟩ ((r : ℝ) * s)))
        (k.jet i μ a.rev a.z s))
      atTop (𝓝 0)
  frequency (i μ b J) (h : In (k.width μ) J) :
    Projects (k.op i μ b (.freq J))
      (k.H i μ b J)
      (k.H i μ b (left (k.width μ) J.fst) ⊔ k.H i μ b (right (k.width μ) J.snd))
  taylor (i μ b J a) (h : Taylor (k.width μ) J a) :
    Projects (k.op i μ b (.taylor J a)) (k.H i μ b J) (k.jet i μ b a J.length)
  size (i μ b J) (h : In (k.width μ) J) :
    mass len (k.H i μ b J) = len (W.V i) * (J.length / k.width μ)
  add (i μ b I J) (h : In (k.width μ) I) (h' : In (k.width μ) J) (adj : I.snd = J.fst) :
    k.op i μ b (.freq I) + k.op i μ b (.freq J) = k.op i μ b (.freq (I ⊔ J))
  flip (i μ b J) (h : In (k.width μ) J) :
    k.H i μ (!b) (flipBand (k.width μ) J) = k.H i μ b J
  inverse (i μ b a s) (h : ‖a‖ = 1) :
    k.jet i μ (!b) a⁻¹ s = k.jet i μ b a s
  lower {i j} (h : j ≤ i) (μ b t) :
    wire (W.lower h) (k.op i μ b t) (k.op j μ b t)
  commute (i μ ν b b' t t') (h : μ ≠ ν) :
    Commute (k.op i μ b t) (k.op i ν b' t')
  /-- Test for commutation, even using only algebraic integer centers. -/
  criterion (i μ) (f : End (W.V i))
      (h : ∀ (b : Bool) (a : K), IsIntegral ℤ a →
        Set.Icc 0 (k.width μ) ⊆
          closure {s | push (k.jet i μ b a s) f ≤ k.jet i μ b a s})
      (b t) : Commute (k.op i μ b t) f

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
