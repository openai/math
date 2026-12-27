module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand

@[expose] public section
noncomputable section

/-!
The frequency and angular requests passed to the packet engine.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

/-- Specify a sector by finitely many free directions. -/
@[ext]
structure Sector where
  axis : Axis
  dirs : Finset Base

namespace Sector
variable (s : Sector)

/-- Positive frequencies in the sector. -/
def region : Set Plane :=
  {q | 0 < horizontal s.axis q ∧ ∀ d ∈ s.dirs, ⟪Base.plane d,q⟫ ≤ 0}

/-- Angular share, Gaussian formula. -/
def share : ℝ :=
  Real.sqrt (2*Real.pi) * ∫ q in s.region, horizontal s.axis q ∂stdGaussian Plane

def full (e : Axis) : Sector := ⟨e,∅⟩

@[simp] lemma axis_full (e : Axis) : (full e).axis = e := rfl
@[simp] lemma dirs_full (e : Axis) : (full e).dirs = ∅ := rfl

open scoped Classical in
/-- Slab with slope between `l` and `r`, along an orthogonal `z`. -/
def slab (e z : Axis) (l r : ℝ) : Sector :=
  ⟨e,{l • e.val - z.val, z.val - r • e.val}⟩

@[simp] lemma axis_slab (e z : Axis) (l r : ℝ) : (slab e z l r).axis = e := rfl

lemma mem_dirs_slab {e z : Axis} {l r : ℝ} {d : Base} :
    d ∈ (slab e z l r).dirs ↔ d = l • e.val - z.val ∨ d = z.val - r • e.val := by
  simp [slab]

end Sector

/-- Band and marking multiplicity. -/
@[ext]
structure Stamp where
  band : Band
  m : ℕ

namespace Stamp
variable (s : Stamp)

def mass := s.m * s.band.mass
def len := s.m * s.band.len

lemma mass_nonneg : 0 ≤ s.mass := mul_nonneg (Nat.cast_nonneg _) s.band.mass_pos.le
lemma len_nonneg : 0 ≤ s.len := mul_nonneg (Nat.cast_nonneg _) s.band.len_pos.le

end Stamp

@[ext]
structure Request where
  sector : Sector
  stamp : Stamp
  side : ℕ

/-- Entropy and height per lane. -/
@[ext]
structure Quote where
  E : ℝ
  h : ℝ

namespace Request
variable (r : Request)

def width := Real.log r.side

/-- Ideal entropy at degree d. -/
def U (d : ℝ) := r.sector.share * (d * r.width - r.stamp.len)

/-- Entropy deficit. -/
def D (d : ℝ) (q : Quote) := r.U d - q.E

/-- Excess height. -/
def X (d : ℝ) (q : Quote) := q.h - (r.stamp.mass / d) * q.E

/-- Objective for (H) angular packets. -/
def price (d P : ℝ) (q : Quote) := q.h + P * (r.D d q)⁺

end Request

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
