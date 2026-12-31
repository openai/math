module

public import Mathlib.Analysis.Complex.Exponential

/-!
# Bands and boxes

Box parameters from Paper 1 (`transfer:tape`). Bands correspond to *open*
intervals (`FBand.interior`); we also use half-open realizations (`FBand.region`)
for exact partitions. Endpoint changes do not affect the profile kernels.

`L` denotes a bandwidth on the **log** frequency axis throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- A positive length log-frequency band of length at most `L`. -/
@[ext]
structure FBand (L : ℝ) where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  short : hi - lo ≤ L

variable {L M : ℝ}

namespace FBand

instance : PartialOrder (FBand L) where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := FBand.ext (le_antisymm k.1 h.1) (le_antisymm h.2 k.2)

variable (I J : FBand L)

lemma le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

/-- Length. -/
def len : ℝ := I.hi - I.lo

lemma len_pos : 0 < I.len := sub_pos.mpr I.lt
lemma len_le : I.len ≤ L := I.short

/-- Log frequencies as used pointwise in separation. -/
def interior : Set ℝ := Set.Ioo I.lo I.hi

/-- Half-open realization. -/
def region : Set ℝ := Set.Ioc I.lo I.hi

/-- Smallest frequency on the closure. -/
def lower : ℝ := Real.exp I.lo

/-- Largest frequency on the closure. -/
def upper : ℝ := Real.exp I.hi

/-- Integral of frequencies against log-Lebesgue measure over the band. -/
def moment : ℝ := I.upper - I.lower

lemma lower_pos : 0 < I.lower := Real.exp_pos _
lemma upper_pos : 0 < I.upper := Real.exp_pos _
lemma lower_lt_upper : I.lower < I.upper := Real.exp_lt_exp.mpr I.lt
lemma moment_pos : 0 < I.moment := sub_pos.mpr I.lower_lt_upper

/-- Translate log frequencies by `s`. -/
@[simps]
def shift (s : ℝ) : FBand L where
  lo := I.lo + s
  hi := I.hi + s
  lt := by simpa using I.lt
  short := by simpa using I.short

@[simp] lemma shift_zero : I.shift 0 = I := by ext <;> simp
lemma shift_add (s t : ℝ) : I.shift (s + t) = (I.shift s).shift t := by
  ext <;> simp [add_assoc]
@[simp] lemma shift_le_shift_iff (s : ℝ) : I.shift s ≤ J.shift s ↔ I ≤ J := by
  simp [le_iff]
@[simp] lemma shift_len (s : ℝ) : (I.shift s).len = I.len := by simp [len]

/-- Relax bandwidth. -/
@[simps]
def relax (h : L ≤ M) : FBand M where
  lo := I.lo
  hi := I.hi
  lt := I.lt
  short := I.short.trans h

/-- Partition of a (possibly empty) half-open interval into disjoint bands. -/
structure Partition (s : Finset (FBand L)) (a b : ℝ) : Prop where
  disjoint : (s : Set (FBand L)).PairwiseDisjoint region
  union_eq : (⋃ I ∈ s, I.region) = Set.Ioc a b
  le : a ≤ b

end FBand

/-- A condition box: band + positive thickness (age). -/
@[ext]
structure Box (L : ℝ) where
  band : FBand L
  age : ℝ
  pos : 0 < age

namespace Box

instance : PartialOrder (Box L) where
  le B C := B.band ≤ C.band ∧ B.age ≤ C.age
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Box.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

variable (B C : Box L)

lemma le_iff : B ≤ C ↔ B.band ≤ C.band ∧ B.age ≤ C.age := Iff.rfl

/-- Mass of the condition. -/
def mass : ℝ := B.age * B.band.len

/-- Frequency moment of the condition. -/
def moment : ℝ := B.age * B.band.moment

lemma mass_pos : 0 < B.mass := mul_pos B.pos B.band.len_pos
lemma moment_pos : 0 < B.moment := mul_pos B.pos B.band.moment_pos

/-- Change band. -/
@[simps band age]
def withBand (I : FBand L) : Box L := { B with band := I }

/-- Translate log frequencies by `s`. -/
@[simps band age]
def shift (s : ℝ) : Box L := { B with band := B.band.shift s }

/-- Relax bandwidth. -/
@[simps band age]
def relax (h : L ≤ M) : Box M where
  band := B.band.relax h
  age := B.age
  pos := B.pos

end Box

end OAI.NumberTheory.Langlands.ArithmeticIntersections
