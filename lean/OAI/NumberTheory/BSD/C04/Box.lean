module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

/-- A short, positive-length, open band of log frequencies. -/
@[ext]
structure Band where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  short : hi - lo ≤ 0.54

namespace Band

variable (I J : Band) (t : ℝ)

/-- Logarithmic band length. -/
def ell : ℝ := I.hi - I.lo

/-- Infimum frequency. -/
def lower : ℝ := Real.exp I.lo

/-- Supremum frequency. -/
def upper : ℝ := Real.exp I.hi

/-- Mean frequency. -/
def avg : ℝ := (I.upper - I.lower) / I.ell

def Ioo : Set ℝ := Set.Ioo I.lo I.hi
def Ioc : Set ℝ := Set.Ioc I.lo I.hi

/-- Band shifted by adding `t` to both log frequencies. -/
def shift : Band where
  lo := I.lo + t
  hi := I.hi + t
  lt := by simpa using I.lt
  short := by simpa using I.short

/-- Disjoint open bands, possibly touching at an endpoint. -/
def Apart : Prop := I.hi ≤ J.lo ∨ J.hi ≤ I.lo

/-- A partition of the log-frequency interval `(a,b]` into short bands. -/
structure Parts (s : Finset Band) (a b : ℝ) : Prop where
  le : a ≤ b
  apart : (s : Set Band).Pairwise Apart
  cover : (⋃ K ∈ s, K.Ioc) = Set.Ioc a b

instance : PartialOrder Band where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Band.ext (k.1.antisymm h.1) (h.2.antisymm k.2)

instance : Inhabited Band := ⟨⟨0, 0.54, by norm_num, by norm_num⟩⟩

theorem ell_pos : 0 < I.ell := sub_pos.mpr I.lt
theorem ell_le : I.ell ≤ 0.54 := I.short
theorem lower_pos : 0 < I.lower := Real.exp_pos _
theorem upper_pos : 0 < I.upper := Real.exp_pos _
theorem lower_lt_upper : I.lower < I.upper := Real.exp_lt_exp.mpr I.lt

theorem avg_mul_ell : I.avg * I.ell = I.upper - I.lower := div_mul_cancel₀ _ I.ell_pos.ne'

theorem exp_ell : Real.exp I.ell = I.upper / I.lower := Real.exp_sub ..

theorem lower_le_avg : I.lower ≤ I.avg := by
  rw [avg, le_div_iff₀ I.ell_pos]
  have h := Real.add_one_le_exp I.ell
  rw [I.exp_ell, le_div_iff₀ I.lower_pos] at h
  linarith

theorem avg_le_upper : I.avg ≤ I.upper := by
  rw [avg, div_le_iff₀ I.ell_pos]
  have h := Real.add_one_le_exp (-I.ell)
  rw [Real.exp_neg, I.exp_ell, inv_div, le_div_iff₀ I.upper_pos] at h
  linarith

theorem avg_pos : 0 < I.avg := I.lower_pos.trans_le I.lower_le_avg

theorem log_pos : 0 < Real.log (2 / I.ell) :=
  Real.log_pos ((one_lt_div I.ell_pos).mpr (I.ell_le.trans_lt (by norm_num)))

@[simp] theorem log_lower : Real.log I.lower = I.lo := Real.log_exp ..
@[simp] theorem log_upper : Real.log I.upper = I.hi := Real.log_exp ..

@[simp] theorem shift_lo : (I.shift t).lo = I.lo + t := rfl
@[simp] theorem shift_hi : (I.shift t).hi = I.hi + t := rfl
@[simp] theorem shift_ell : (I.shift t).ell = I.ell := by simp [ell]
theorem shift_lower : (I.shift t).lower = I.lower * Real.exp t := Real.exp_add ..
theorem shift_upper : (I.shift t).upper = I.upper * Real.exp t := Real.exp_add ..
theorem shift_avg : (I.shift t).avg = I.avg * Real.exp t := by
  simp only [avg, shift_upper, shift_lower, shift_ell]; ring

@[simp] theorem shift_zero : I.shift 0 = I := by ext <;> simp

@[simp] theorem shift_shift (r : ℝ) : (I.shift t).shift r = I.shift (t+r) := by
  ext <;> simp [add_assoc]

variable {I J}

theorem le_def : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl
theorem ell_mono (h : I ≤ J) : I.ell ≤ J.ell := sub_le_sub h.2 h.1
theorem upper_mono (h : I ≤ J) : I.upper ≤ J.upper := Real.exp_le_exp.mpr h.2
theorem lower_anti (h : I ≤ J) : J.lower ≤ I.lower := Real.exp_le_exp.mpr h.1

theorem Ioo_subset : I.Ioo ⊆ J.Ioo ↔ I ≤ J := Set.Ioo_subset_Ioo_iff I.lt
theorem Ioc_subset : I.Ioc ⊆ J.Ioc ↔ I ≤ J := (Set.Ioc_subset_Ioc_iff I.lt).trans and_comm

theorem disjoint_Ioo : Disjoint I.Ioo J.Ioo ↔ I.Apart J := by
  rw [Ioo, Ioo, Set.Ioo_disjoint_Ioo]
  simp [or_comm, I.lt.not_ge, J.lt.not_ge, Apart]
theorem disjoint_Ioc : Disjoint I.Ioc J.Ioc ↔ I.Apart J := by
  rw [Ioc, Ioc, Set.Ioc_disjoint_Ioc]
  simp [or_comm, I.lt.not_ge, J.lt.not_ge, Apart]

theorem Apart.symm (h : I.Apart J) : J.Apart I := Or.symm h

@[simp] theorem not_apart_self : ¬ I.Apart I := by simpa [Apart] using I.lt

theorem Apart.mono {I' J' : Band} (h : I.Apart J) (hI : I' ≤ I) (hJ : J' ≤ J) :
    I'.Apart J' :=
  Or.imp (fun r => (hI.2.trans r).trans hJ.1) (fun r => (hJ.2.trans r).trans hI.1) h

@[simp] theorem shift_le_shift : I.shift t ≤ J.shift t ↔ I ≤ J := by simp [le_def]
@[simp] theorem shift_apart_shift : (I.shift t).Apart (J.shift t) ↔ I.Apart J := by simp [Apart]

theorem Parts.bounds {s : Finset Band} {a b : ℝ} (hs : Parts s a b) (hI : I ∈ s) :
    a ≤ I.lo ∧ I.hi ≤ b := by
  rw [and_comm]
  apply (Set.Ioc_subset_Ioc_iff I.lt).mp
  rw [← hs.cover]
  exact fun _ hx => Set.mem_iUnion₂.mpr ⟨I, hI, hx⟩

theorem Parts.sub {s : Finset Band} (hs : Parts s J.lo J.hi) (hI : I ∈ s) : I ≤ J :=
  hs.bounds hI

end Band

/-- An age-frequency box. -/
@[ext]
structure Box where
  band : Band
  h : ℝ
  pos : 0 < h

namespace Box

variable (B C : Box) (t : ℝ)

/-- Box mass. -/
def m : ℝ := B.h * B.band.ell

/-- Weighted box mass. -/
def M : ℝ := B.h * (B.band.upper - B.band.lower)

/-- Shift in log frequency. -/
def shift : Box := ⟨B.band.shift t, B.h, B.pos⟩

def Apart : Prop := B.band.Apart C.band

instance : PartialOrder Box where
  le B C := B.band ≤ C.band ∧ B.h ≤ C.h
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Box.ext (h.1.antisymm k.1) (h.2.antisymm k.2)

instance : Inhabited Box := ⟨⟨default, 1, zero_lt_one⟩⟩

theorem m_pos : 0 < B.m := mul_pos B.pos B.band.ell_pos
theorem M_pos : 0 < B.M := mul_pos B.pos (sub_pos.mpr B.band.lower_lt_upper)
theorem m_mul_avg : B.m * B.band.avg = B.M := by
  rw [m, M, ← B.band.avg_mul_ell]
  ring

theorem m_mul_lower : B.m * B.band.lower ≤ B.M := by
  rw [← B.m_mul_avg]
  exact mul_le_mul_of_nonneg_left B.band.lower_le_avg B.m_pos.le
theorem m_mul_upper : B.M ≤ B.m * B.band.upper := by
  rw [← B.m_mul_avg]
  exact mul_le_mul_of_nonneg_left B.band.avg_le_upper B.m_pos.le

@[simp] theorem shift_band : (B.shift t).band = B.band.shift t := rfl
@[simp] theorem shift_h : (B.shift t).h = B.h := rfl
@[simp] theorem shift_m : (B.shift t).m = B.m := by simp [m]
theorem shift_M : (B.shift t).M = B.M * Real.exp t := by
  rw [← m_mul_avg, ← m_mul_avg B, shift_band, Band.shift_avg, shift_m, mul_assoc]

@[simp] theorem shift_zero : B.shift 0 = B := by ext1 <;> simp

@[simp] theorem shift_shift (r : ℝ) : (B.shift t).shift r = B.shift (t+r) := by
  ext1 <;> simp

variable {B C}

theorem le_def : B ≤ C ↔ B.band ≤ C.band ∧ B.h ≤ C.h := Iff.rfl

theorem m_mono (h : B ≤ C) : B.m ≤ C.m :=
  mul_le_mul h.2 (Band.ell_mono h.1) B.band.ell_pos.le C.pos.le

theorem M_mono (h : B ≤ C) : B.M ≤ C.M :=
  mul_le_mul h.2 (sub_le_sub (Band.upper_mono h.1) (Band.lower_anti h.1))
    (sub_nonneg.mpr B.band.lower_lt_upper.le) C.pos.le

theorem Apart.symm (h : B.Apart C) : C.Apart B := Band.Apart.symm h

@[simp] theorem not_apart_self : ¬ B.Apart B := Band.not_apart_self

@[simp] theorem shift_le_shift : B.shift t ≤ C.shift t ↔ B ≤ C := by simp [le_def]
@[simp] theorem shift_apart_shift : (B.shift t).Apart (C.shift t) ↔ B.Apart C := by simp [Apart]

end Box

end OAI.NumberTheory.BSD
