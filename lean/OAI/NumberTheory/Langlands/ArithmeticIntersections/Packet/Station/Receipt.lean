module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Result
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Corner.CornerAPI

/-!
# Stabilized formula with triangles computed in raw cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

namespace Station

open Langlands

open scoped ENNReal

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [LinearOrder ι]
  {K : WordKit}

variable (A : Station G ι K)

/-- Packet with base slot, to work modulo that slot. -/
structure Slice (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] where
  level : ℕ
  high : 2 ≤ level
  base : MP G ι

abbrev Slice.w (p : Slice G ι) := stationWord p.level
def Slice.width (p : Slice G ι) := stationSize p.level - p.base.mass

/-- Rectangle data for a triangle space. -/
structure Bid (G ι : Type) [TopologicalSpace G] [MeasurableSpace G] where
  epoch : ι
  left : Profile G
  right : Profile G

/-- Elementary rectangles. -/
def Bid.Small (f : Profile G) (b : Bid G ι) : Prop :=
  ∃ s t : Strip G, b.left = s.profile ∧ b.right = t.profile ∧ Test f s t

/-- Allow general support patches and varying ages below the bounds. -/
def Bid.Fair (f : Profile G) (b : Bid G ι) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
    ∃ s t : Set (TimeGroup G), IsCompact s ∧ IsCompact t ∧
      (∀ z, b.left z ≤ s.indicator (fun _ => x) z) ∧
      (∀ z, b.right z ≤ t.indicator (fun _ => y) z) ∧
      ∀ u ∈ s, ∀ v ∈ t, TestAt f x y (v * u⁻¹)

variable (p q : Slice G ι)

def rootSlot := A.slot p.level p.base

def ask (i : ι) (f : Profile G) := A.slot p.level (p.base + Finsupp.single i f)

/-- Denominator in the tensor product of intervals. -/
def vault : Corner.P K (p.w.pair q.w) :=
  K.cyl (p.w.inl q.w) (A.rootSlot p) ⊔ K.cyl (p.w.inr q.w) (A.rootSlot q)

/-- Rectangle before passing to quotient. -/
def box (b : Bid G ι) : Corner.P K (p.w.pair q.w) :=
  Corner.pair (A.ask p b.epoch b.left) (A.ask q b.epoch b.right)

def pot (s : Finset (Bid G ι)) : Corner.P K (p.w.pair q.w) :=
  A.vault p q ⊔ s.sup (A.box p q)

/-- Unnormalized rank of a finite sum of rectangles in the quotient. -/
def payout (s : Finset (Bid G ι)) : ℝ :=
  let S := K.sys (p.w.pair q.w)
  stationSize p.level * stationSize q.level *
    (S.len (A.pot p q s) - S.len (A.vault p q))

def payouts (allowed : Bid G ι → Prop) : Set ℝ :=
  {v | ∃ s, (∀ b ∈ s, allowed b) ∧ A.payout p q s = v}

variable (T : K.Stabilization)

structure Receipt (N : Profile G → ℝ → ℝ → ℝ)
    (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop
    extends A.Formula T h E, Certificate N h E where
  law : HasHeightLaw h E
  market : Market N
  small (p q : Slice G ι) (f) :
    IsLUB (A.payouts p q (Bid.Small f)) (N f p.width q.width)
  fair (p q : Slice G ι) (f) :
    IsLUB (A.payouts p q (Bid.Fair f)) (N f p.width q.width)

theorem payouts_nonempty (allowed) : (A.payouts p q allowed).Nonempty :=
  ⟨_, ∅, by simp, rfl⟩

/-- A run with stabilization and all outcomes. -/
def Stamped (D : Station G ℤ K) (ι : Type) [LinearOrder ι] : Prop :=
  ∃ (P : Plan ι) (L : WordKit) (B : Station G ι L) (T : L.Stabilization),
    Nonempty (D.Run P B) ∧ B.MDS ∧ B.Indisc T ∧ ∃ N h E, B.Receipt T N h E

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
