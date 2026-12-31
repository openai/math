module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Scale
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Foot
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Form
public import OAI.NumberTheory.Langlands.FinLaw.Basic

/-!
# Bands and their matches

Finite data for two-band transfer. We keep matches *phasewise*, not
collapsed to pairs of cells; the bookkeeping allows using any exact
identities on the matches. A match has

* selected primes and phase pairs, and a common positive ray slope;
* a cell on each side (the one with nonzero footprint);
* marginal inequalities tested independently on gauge lengths on either side.

For a comparison via a third band we again specify a cell there and ask
only for an upper marginal inequality.

These are geometric / analytic-number-theoretic inputs, not conclusions
of pressure transfer. Apertures and bounds are always in **rescaled**
coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Analysis.Langlands

open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}

structure Band (B : Surface G) where
  i : Bool
  Cell : Type
  [finite : Fintype Cell]
  d : Cell → B.D
  p : FinLaw Cell

namespace Band

attribute [instance] finite

variable (b : Band B)

def D : B.D := ∑ c, b.d c

def T : ℝ := B.D.deg b.D b.i

def mass (c : b.Cell) : ℝ := B.D.deg (b.d c) b.i

def leak : ℝ := B.D.deg b.D (!b.i)

def energy : ℝ := ‖B.cls b.D‖ ^ 2 + ∑ c, ‖B.cls (b.d c)‖ ^ 2

structure Good : Prop where
  slot (c) : B.Slot (b.d c)
  apart {c c'} : c ≠ c' → b.d c ⊓ b.d c' = 0
  pos : 0 < b.T
  law (c) : b.p c = b.mass c / b.T

/-- Budgets for pressure. "Hot at scale s, side i". -/
structure Hot (s : Scale) (i : Bool) : Prop extends b.Good where
  side : b.i = i
  large : s 10000 ≤ b.T
  leak : b.leak ≤ s (-10000)
  energy : b.energy ≤ b.T * s (-10000)

theorem mass_sum : ∑ c, b.mass c = b.T := by simp [T, D, mass]

end Band

/-- A potential match location. -/
structure Sky (G : Type) where
  p : Nat.Primes
  z : PhasePair G p

/-- Test on a slot. Feed the slot an arbitrary "grey" reading, measurable
up to nulls, between 0 and full depth. Compare its fee (integrated mass)
and footprint signal. On the axes use the **full** phase space. -/
inductive Meter (B : Surface G) (i : Bool) (s : ℝ) (P : ℝ → (Sky G → ℝ) → Prop) :
    B.D → Prop where
  | rel {f} (h : 0 ≤ f) (hw : Surface.Short f)
      (test : ∀ g : TimeGroup G → ℝ, AEMeasurable g (TimeGroup.kappa G) →
        0 ≤ g → (∀ x, g x ≤ f x) →
        P (∫ x, (if i then Age.u x else 1) * g x ∂TimeGroup.kappa G)
          (fun k => B.rayPull k.z s 0 0 g)) : Meter B i s P (B.rel f)

  | axis {p} (hp : p ∈ B.good) {f : Mask (B.m p)} (h : 0 ≤ f)
      (test : ∀ g : Phase G p → ℝ, AEMeasurable g (phaseMeasure G p) →
        0 ≤ g → (∀ x, g x ≤ f x) →
        P (∫ x, g x ∂phaseMeasure G p)
          (fun k => if e : p = k.p then
            let z : PhasePair G p := e.symm ▸ k.z
            if i then s * g z.2 else g z.1 else 0)) :
      Meter B i s P (B.axis i (B.prime p f))

structure Matches (B : Surface G) where
  s : ℝ
  primes : Finset Nat.Primes
  sel (p : Nat.Primes) : Set (PhasePair G p)

namespace Matches

variable (w : Matches B)

structure Good : Prop where
  pos : 0 < w.s
  meas : ∀ p ∈ w.primes, MeasurableSet (w.sel p)
  good : ∀ p ∈ w.primes, p ∈ B.good

def Live (k : Sky G) : Prop := k.p ∈ w.primes ∧ k.z ∈ w.sel k.p

def total (g : Sky G → ℝ) : ℝ :=
  ∑ p ∈ w.primes, ∫ z in w.sel p, g ⟨p,z⟩ ∂legMeasure G p

def foot (d : B.D) (k : Sky G) : ℝ := B.foot k.z w.s d

structure Hits (b : Band B) (c : Sky G → b.Cell) : Prop where
  pos {k} : w.Live k → 0 < w.foot (b.d (c k)) k
  miss {k} : w.Live k → ∀ a, a ≠ c k → w.foot (b.d a) k = 0

def bill (d : B.D) (g : Sky G → ℝ) : ℝ :=
  w.total fun k => w.foot d k / w.s * g k

/-- Matches visit the cells with nearly the desired marginals. -/
def Marginal (s : Scale) (b a : Band B) : Prop :=
  ∀ c, Meter B b.i w.s (fun t g =>
    |w.bill a.D g - a.T * t| ≤ s (-10000) * (a.T * t)) (b.d c)

end Matches

structure Belt (b a : Band B) extends Matches B where
  l : Sky G → b.Cell
  r : Sky G → a.Cell
  /-- In low mode we're transporting a test **back** into the first window,
  not arguing with χ of a joint activation. -/
  low : Bool

namespace Belt

variable {b a : Band B} (w : Belt b a)

structure Valid (s : Scale) : Prop where
  left : b.Good
  right : a.Good
  ok : w.toMatches.Good
  l : w.Hits b w.l
  r : w.Hits a w.r
  apart : b.D ⊓ a.D = 0
  large : s 10000 ≤ b.T * a.T
  tight : B.cross b.D a.D ≤ (1 + s (-10000)) * (b.T * a.T)
  marg_l : w.Marginal s b a
  marg_r : w.Marginal s a b

structure Third (o : Band B) (c : Sky G → o.Cell) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  good : o.Good
  hits : w.Hits o c
  reaches {k} : w.Live k → w.foot b.D k + w.foot a.D k ≤ w.foot o.D k
  cost : ∀ j, Meter B o.i w.s (fun t g =>
    w.bill (b.D + a.D) g ≤ C^2 * (b.T * a.T) * (t / o.T)) (o.d j)

structure Reverse (s : Scale) : Prop where
  low : w.low = true
  mass : b.T ≤ s 100
  leak : b.leak ≤ s 100
  energy : b.energy ≤ s 100

end Belt
end OAI.NumberTheory.Langlands.BlochKato.Pump
