module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory

/-- Closed slope interval of positive length. -/
@[ext] structure Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Sector

variable {I J : Sector}

instance : Inhabited Sector := ⟨⟨0,1,zero_lt_one⟩⟩

instance : SetLike Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨hl, hh⟩ := (Set.Icc_eq_Icc_iff I.lt.le).mp h
    exact Sector.ext hl hh

theorem mem_iff {s : ℝ} : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl

instance : PartialOrder Sector := PartialOrder.lift _ SetLike.coe_injective

instance : IsConcreteLE Sector ℝ := ⟨Iff.rfl⟩

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff I.lt.le

@[simp] theorem lo_mem (I : Sector) : I.lo ∈ I := ⟨le_rfl,I.lt.le⟩
@[simp] theorem hi_mem (I : Sector) : I.hi ∈ I := ⟨I.lt.le,le_rfl⟩

instance : SemilatticeSup Sector where
  sup I J := ⟨min I.lo J.lo, max I.hi J.hi,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩
  le_sup_left _ _ := le_iff.mpr ⟨min_le_left .., le_max_left ..⟩
  le_sup_right _ _ := le_iff.mpr ⟨min_le_right .., le_max_right ..⟩
  sup_le _ _ _ hi hj := by
    rw [le_iff] at *
    exact ⟨le_min hi.1 hj.1, max_le hi.2 hj.2⟩

@[simp] theorem lo_sup : (I ⊔ J).lo = min I.lo J.lo := rfl
@[simp] theorem hi_sup : (I ⊔ J).hi = max I.hi J.hi := rfl

end Sector

/-- The vertical line. -/
def up (h : ℝ) : Plane := PiLp.single 2 1 h

/-- Temperature in direction (s, 1). -/
def temp (s : ℝ) (a : Plane) : ℝ := a 0 * s + a 1

/-- Highest temperature (zero if no sites). -/
def topTemp (S : Finset Plane) (s : ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (temp s) else 0

/-- Slope measure (probability measure on the line). -/
def slopeVol : Measure ℝ :=
  ((stdGaussian Plane).withDensity (fun g => ENNReal.ofReal (Real.sqrt (2 * Real.pi) * g 1))).map
    fun g => g 0 / g 1

def Sector.mass (I : Sector) : ℝ := slopeVol.real I

def Sector.width (I : Sector) (f : ℝ → ℝ) : ℝ := ∫ s in (I : Set ℝ), f s ∂slopeVol

/-- Sectorial width of a finite set of sites. -/
def Sector.w (I : Sector) (S : Finset Plane) : ℝ := I.width (topTemp S)

def Sector.dot (I : Sector) (a : Plane) : ℝ := I.width (fun s => temp s a)

variable (s h k c : ℝ) (a b : Plane)

@[simp] theorem temp_up : temp s (up h) = h := by simp [temp, up]

@[simp] theorem up_zero : up 0 = 0 := by simp [up]

theorem up_add : up (h+k) = up h + up k := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_neg : up (-h) = -up h := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_sub : up (h-k) = up h - up k := by rw [sub_eq_add_neg, up_add, up_neg, sub_eq_add_neg]
theorem up_mul (c h : ℝ) : up (c*h) = c • up h := by
  ext i; simp [up, PiLp.single_apply]

@[simp] theorem temp_zero : temp s 0 = 0 := by simp [temp]
@[simp] theorem temp_add : temp s (a + b) = temp s a + temp s b := by simp [temp]; ring
@[simp] theorem temp_neg : temp s (-a) = -temp s a := by simp [temp]; ring
@[simp] theorem temp_sub : temp s (a - b) = temp s a - temp s b := by simp [sub_eq_add_neg]
@[simp] theorem temp_smul : temp s (c • a) = c * temp s a := by simp [temp]; ring

end OAI.NumberTheory.Beal.Cone
