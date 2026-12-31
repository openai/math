module

public import OAI.Geometry.PlaneColoring.Pipes.Basic

/-! # Clock arithmetic for pipe/harp/sheet angles

A gap is the sum of the floor and ceiling of a displacement, reduced mod 12.
It remembers the open sextant or exact multiple of 60°.
-/

@[expose] public section

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes

abbrev Slot := ZMod 6

theorem gap_periodic :
    Function.Periodic (fun x : ℝ => ((⌊x⌋ : Gap) + (⌈x⌉ : Gap))) 6 := by
  intro x
  simp only
  rw [show (6:ℝ) = ((6:ℤ):ℝ) from by norm_num, Int.floor_add_intCast, Int.ceil_add_intCast]
  push_cast
  rw [add_add_add_comm, show (6:Gap) + 6 = 0 by decide, add_zero]

def gap (a b : Ang) : Gap := gap_periodic.lift (b-a)

theorem gap_add_coe (a : Ang) (x : ℝ) :
    gap a (a + x) = (⌊x⌋ : Gap) + ⌈x⌉ := by
  rw [gap, add_sub_cancel_left]; rfl

@[simp] theorem gap_self (a : Ang) : gap a a = 0 := by
  simpa using gap_add_coe a 0

theorem gap_coe (a b : ℝ) :
    gap a b = (⌊b-a⌋ : Gap) + ⌈b-a⌉ := by
  rw [gap, ← AddCircle.coe_sub]; rfl

theorem gap_swap (a b : Ang) : gap a b = -gap b a := by
  induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
      rw [gap_coe, gap_coe, ← neg_sub a b, Int.floor_neg, Int.ceil_neg]
      simp

theorem gap_add_add (a b x : Ang) : gap (a+x) (b+x) = gap a b := by
  rw [gap, gap, add_sub_add_right_eq_sub]

theorem gap_neg_neg (a b : Ang) : gap (-a) (-b) = -gap a b := by
  rw [gap_swap, gap, gap, neg_sub_neg]

theorem gap_sgn (f : Frame) (a b : Ang) :
    gap (f.sgn a) (f.sgn b) = f.sgn (gap a b) := by
  unfold Frame.sgn
  split
  · exact gap_neg_neg ..
  · rfl

theorem gap_add_intCast (a b : Ang) (z : ℤ) :
    gap a (b+z) = gap a b + 2*z := by
  induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
      rw [← coe_intCast, ← AddCircle.coe_add, gap_coe, gap_coe,
        add_sub_right_comm, Int.floor_add_intCast, Int.ceil_add_intCast,
        Int.cast_add, Int.cast_add, add_add_add_comm, two_mul]

theorem gap_intCast_add (a b : Ang) (z : ℤ) :
    gap (a+z) b = gap a b - 2*z := by
  rw [gap_swap, gap_add_intCast, gap_swap b a]; abel

theorem gap_add_three (a b : Ang) : gap a (b+3) = gap a b + 6 := by
  convert gap_add_intCast a b 3 using 1; norm_num

theorem gap_three_add (a b : Ang) : gap (a+3) b = gap a b + 6 := by
  rw [gap_swap, gap_add_three, gap_swap b a, neg_add, neg_neg, show -(6:Gap) = 6 by decide]

theorem gap_coe_one {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) (a : Ang) :
    gap a (a + x) = 1 := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h₀.le, by simpa using h₁⟩
  have hc : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by simpa using h₀, by simpa using h₁.le⟩
  simp [gap_add_coe, hf, hc]

theorem exists_gap_lift (a b : Ang) :
    ∃ x ∈ Set.Ico (0:ℝ) 6, b = a+x := by
  let : Fact (0 < (6:ℝ)) := ⟨by norm_num⟩
  refine ⟨AddCircle.equivIco _ 0 (b-a), ?_, ?_⟩
  · simpa using (AddCircle.equivIco _ 0 (b-a)).2
  · rw [AddCircle.coe_equivIco, add_sub_cancel]

theorem gap_val {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 6) (a : Ang) :
    ((gap a (a+x)).val : ℤ) = ⌊x⌋ + ⌈x⌉ := by
  rw [gap_add_coe, ← Int.cast_add, ZMod.val_intCast]
  have hlo : 0 ≤ ⌊x⌋ + ⌈x⌉ := add_nonneg (Int.floor_nonneg.mpr h₀) (Int.ceil_nonneg h₀)
  have hf : ⌊x⌋ < 6 := Int.floor_lt.mpr (by exact_mod_cast h₁)
  have hc : ⌈x⌉ ≤ 6 := Int.ceil_le.mpr (by exact_mod_cast h₁.le)
  omega

theorem gap_eq_zero {a b : Ang} : gap a b = 0 ↔ b = a := by
  constructor
  · obtain ⟨x,⟨hx, hx'⟩,rfl⟩ := exists_gap_lift a b
    intro h
    have h' := gap_val hx hx' a
    simp only [h, ZMod.val_zero, Nat.cast_zero] at h'
    have : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
    have : ⌈x⌉ ≤ 0 := by omega
    rw [Int.ceil_le, Int.cast_zero] at this
    rw [le_antisymm this hx, AddCircle.coe_zero, add_zero]
  · rintro rfl; simp

theorem gap_eq_one {a b : Ang} :
    gap a b = 1 ↔ ∃ x ∈ Set.Ioo (0:ℝ) 1, b = a+x := by
  constructor
  · obtain ⟨x,⟨hx, hx'⟩,rfl⟩ := exists_gap_lift a b
    intro h
    have h' := gap_val hx hx' a
    rw [h, show (1:Gap).val = 1 by decide, Nat.cast_one] at h'
    have := Int.floor_le_ceil x
    have : ⌊x⌋ < 1 := by omega
    have : 0 < ⌈x⌉ := by omega
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · simpa using Int.lt_ceil.mp ‹0 < ⌈x⌉›
    · simpa using Int.floor_lt.mp ‹⌊x⌋ < 1›
  · rintro ⟨x, hx, rfl⟩
    exact gap_coe_one hx.1 hx.2 a

theorem gap_eq_even {a b : Ang} (z : ℤ) :
    gap a b = 2*z ↔ b = a+z := by
  rw [← gap_eq_zero, gap_intCast_add, sub_eq_zero]

theorem gap_eq_odd {a b : Ang} (z : ℤ) :
    gap a b = 2*z+1 ↔ ∃ x ∈ Set.Ioo (0:ℝ) 1, b = a+z+x := by
  rw [← gap_eq_one, gap_intCast_add, sub_eq_iff_eq_add', add_comm]

theorem gap_eq_six {a b : Ang} : gap a b = 6 ↔ b = a + 3 := by
  convert gap_eq_even 3 (a:=a) (b:=b) using 2; norm_num

end OAI.Geometry.PlaneColoring.Pipes
