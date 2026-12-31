module

public import OAI.NumberTheory.Langlands.JordanTime
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Slope-label cells, strips and triangle test

We use *open* Jordan rectangles throughout, including for bins (of
**inverse** shifts). Strips here have positive age, cells nonempty.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable (G) in
/-- Nonempty open Jordan rectangle. -/
@[ext]
structure Cell where
  set : Set (TimeGroup G)
  rect : IsOpenRect set
  nonempty : set.Nonempty

namespace Cell

variable (c : Cell G)

theorem isOpen : IsOpen c.set := c.rect.isOpen
theorem jordanSet : JordanSet (kappa G) c.set := c.rect.jordanSet
theorem isCompact : IsCompact (closure c.set) := c.jordanSet.isCompact_closure

/-- Haar measure. -/
def area : ℝ := (kappa G).real c.set

/-- Profile of age a (truncated below at zero). -/
def strip (a : ℝ) : Profile G :=
  Profile.strip c.jordanSet.measurableSet c.isCompact a.toNNReal

/-- Every sufficiently small cell (locally uniformly). -/
def Fine (P : Cell G → Prop) : Prop :=
  ∀ x : TimeGroup G, ∃ U ∈ 𝓝 x, ∀ c : Cell G, closure c.set ⊆ U → P c

end Cell

variable (G) in
/-- Elementary strip. -/
@[ext]
structure Strip where
  cell : Cell G
  age : ℝ
  pos : 0 < age

def Strip.profile (s : Strip G) : Profile G := s.cell.strip s.age

/-- Strict match from an early strip to a later one. The bin uses
inverse shifts z: late x → early xz. -/
def MatchEarly (early late : Strip G) (bin : Cell G) (depth : ℝ) : Prop :=
  (∀ z ∈ closure bin.set, MapsTo (· * z⁻¹) (closure early.cell.set) late.cell.set) ∧
  ∀ x ∈ closure late.cell.set, depth < scale x * (late.age - early.age)

/-- Strict match from a later strip into an earlier one. -/
def MatchLate (late early : Strip G) (bin : Cell G) (depth : ℝ) : Prop :=
  (∀ z ∈ closure bin.set, MapsTo (· * z) (closure late.cell.set) early.cell.set) ∧
  ∀ x ∈ closure late.cell.set, depth < scale x * (early.age - late.age)

/-- Triangle test at z with margin on a neighborhood. Equivalent
to the strict inequality at z for lower semicontinuous f. -/
def TestAt (f : Profile G) (a b : ℝ) (z : TimeGroup G) : Prop :=
  ∃ c, b + a / scale z < c ∧ ∀ᶠ z' in 𝓝 z, c ≤ f z'

/-- Strict triangle test on the closed rectangle. -/
def Test (f : Profile G) (s t : Strip G) : Prop :=
  ∀ r ∈ closure s.cell.set, ∀ v ∈ closure t.cell.set,
    TestAt f s.age t.age (v * r⁻¹)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
