module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailBasic
public import Mathlib.Order.Filter.Cocardinal

/-!
# Corner and gain interfaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots
variable {ι : Type} {S : Space} (A : Slots G ι S)

abbrev whole (P : Chart G ι) : Cut S := (A.obj P).hi
abbrev cell (F : MP G ι) (P : Chart G ι) : Cut S := A.slot P F

/-- Corner subobject in the box. -/
def cspace (f : Profile G) (P Q : Chart G ι) (X Y : Cut S) : Cut S :=
  A.tri P Q f ⊓ (A.obj P).rect (A.obj Q) X Y

def csize (f : Profile G) (P Q : Chart G ι) (X Y : Cut S) : ℝ :=
  (A.box P Q).size (A.cspace f P Q X Y)

/-- Corner rank on invariant families; in a scene it can be computed in any
charts at given widths. -/
def corner (f : Profile G) (d e : ℝ) (W K : Chart G ι → Cut S) : ℝ :=
  sSup {r | ∃ P Q : Chart G ι, P.wire ≠ Q.wire ∧ P.width = d ∧ Q.width = e ∧
    A.csize f P Q (W P) (K Q) = r}

/-- The test X in the first packet gives a function of (Q,Y), by placing
P external to Q and Y. No one-wire support required for Y. -/
structure Sample (f : Profile G) (P : Chart G ι) (X : Cut S) (g : Chart G ι → Cut S → ℝ) :
    Prop where
  has : (A.obj P).Has X
  supports : Supports {P.wire} X
  read (s : Sym) {Q Y} (hy : (A.obj Q).Has Y)
      (hne : (s • P).wire ≠ Q.wire) (apart : Apart (s • P) Y) :
    g Q Y = A.csize f (s • P) Q (s • X) Y

def Probe (g : Chart G ι → Cut S → ℝ) : Prop :=
  ∃ f P X, A.Sample f P X g

/-- Special cases using an invariant on the first side. -/
def traceFn (f : Profile G) (d : ℝ) (W : Chart G ι → Cut S)
    (Q : Chart G ι) (Y : Cut S) : ℝ :=
  sSup {r | ∃ P : Chart G ι, P.wire ≠ Q.wire ∧ Apart P Y ∧ P.width = d ∧
    A.csize f P Q (W P) Y = r}

/-- Slot test. -/
abbrev gain (f : Profile G) (d : ℝ) (T : MP G ι) := A.traceFn f d (A.cell T)

structure High (g : Chart G ι → Cut S → ℝ) (l : ℝ)
    (Q : Chart G ι) (Y : Cut S) : Prop where
  has : (A.obj Q).Has Y
  bound {Z : Cut S} (hz : (A.obj Q).Has Z) (hle : Z ≤ Y) :
    l * (Y.rk - Z.rk) ≤ g Q Y - g Q Z

def seed (g : Chart G ι → Cut S → ℝ) (l : ℝ) (Q : Chart G ι) (K : Cut S) : Cut S :=
  Cut.span (Subtype.val (p := fun Y => Y ≤ K ∧ A.High g l Q Y))

/-- Lossless row property for fixed divisor on the second side. -/
def Lossless (f : Profile G) (b t : ℝ) : Prop :=
  ∀ (B : A.Divisor) (d e : ℝ), b < d → t + 2*B.deg < e →
    ∀ᶠ i in cocountable, ∀ g : Profile G, g.mass < d-b →
      A.corner f d e (A.cell (.single i g)) B = 0

/-- Interfaces separating rank-only arguments from tensor manipulation.
Expected on Scenes on uncountable epochs. -/
structure Corners : Prop where
  inv_whole (d : ℝ) : A.Invariant d A.whole
  inv_cell (d : ℝ) (T : MP G ι) : A.Invariant d (A.cell T)
  readout {d e W K} (hw : A.Invariant d W) (hk : A.Invariant e K)
    (f) {P Q : Chart G ι} (hpq : P.wire ≠ Q.wire) (hp : P.width = d) (hq : Q.width = e) :
    A.corner f d e W K = A.csize f P Q (W P) (K Q)
  dual (f : Profile G) (d e W K) :
    A.corner f.dual d e W K = A.corner f e d K W
  edge (f d e) (D : A.Divisor) (hd : D.deg < d) :
    A.corner f d e D A.whole = A.number f d e - A.number f (d-D.deg) e
  nonneg {d e W K} (hw : A.Invariant d W) (hk : A.Invariant e K) (f) :
    0 ≤ A.corner f d e W K
  le_edge {d e W K} (hw : A.Invariant d W) (hk : A.Invariant e K) (f) :
    A.corner f d e W K ≤ A.corner f d e W A.whole
  budget {e K} (hk : A.Invariant e K) (f : Profile G) (d)
      (s : Finset ι) (g : ι → Profile G) (hd : ∑ i ∈ s, (g i).mass ≤ d) :
    (∑ i ∈ s, A.corner f d e (A.cell (.single i (g i))) K) ≤
      A.corner f d e A.whole K
  climb {f : Profile G} {b t} (h : A.Lossless f b t) (hb : 0 < b) (ht : 0 < t)
      (B : A.Divisor) {d d' e} (hd : b < d) (hd' : d < d') (he : t + 2*B.deg < e) :
    A.corner f d' e A.whole B ≤ A.corner f d e A.whole B ∧
    ∀ D : A.Divisor, b + D.deg < d →
      0 ≤ A.corner f d e D B - A.corner f d' e D B ∧
      A.corner f d e D B - A.corner f d' e D B ≤
        A.corner f d e A.whole B - A.corner f d' e A.whole B

abbrev seedlings (g : Chart G ι → Cut S → ℝ) (l : ℝ)
    (K : Chart G ι → Cut S) (Q : Chart G ι) : Cut S := A.seed g l Q (K Q)

/-- The micro-test bound needed here: amplified gain from sufficiently many corners. -/
def Micro : Prop :=
  ∀ {d b e : ℝ} {K} (f : Profile G) {α β γ δ : ℝ},
    0 < b → b < d → 0 < e → A.Invariant e K → 0 < α → β < α → γ < 1 → 0 < δ →
    (∃ᶠ i in cocountable, ∃ x : Profile G, x.mass < d-b ∧
      α*x.mass < A.corner f d e (A.cell (.single i x)) K) →
    ∃ p : ℝ, 0 < p ∧ p < δ ∧
      ∃ᶠ i in cocountable, ∃ g : Profile G, g.mass = p ∧
        ∃ Q : Chart G ι, Q.width = e ∧
          β < (A.obj Q).size (A.seed (A.gain f b (.single i g)) (γ*p) Q (K Q))

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
