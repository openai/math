module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal

@[ext] structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi

namespace Band

instance : Inhabited Band := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩

instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff (.inl I.lt)).mp h
    exact Band.ext h1 h2

instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective

instance : IsConcreteLE Band ℝ := ⟨Iff.rfl⟩

variable {I J : Band} {r : ℝ}

theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl

theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt

variable (I)

theorem coe_eq : (I : Set ℝ) = Set.Ico I.lo I.hi := rfl

@[simp] theorem lo_mem : I.lo ∈ I := ⟨le_rfl, I.lt⟩

theorem hi_pos : 0 < I.hi := I.pos.trans I.lt

theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1

/-- Length in logarithmic frequency, integrating `dr/r`. -/
def len : ℝ := Real.log (I.hi / I.lo)

theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)

theorem len_eq : I.len = Real.log I.hi - Real.log I.lo :=
  Real.log_div I.hi_pos.ne' I.pos.ne'

@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo :=
  Real.exp_log (div_pos I.hi_pos I.pos)

/-- Width in reciprocal frequency, integrating `dr/r²`. -/
def width : ℝ := 1 / I.lo - 1 / I.hi

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

variable (c : ℝ) (hc : 0 < c)

def scale (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * I.lo, c * I.hi, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩

@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl

theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp only [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]

@[simp] theorem mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [mem_scale, mul_div_cancel_left₀ _ hc.ne']

@[simp] theorem len_scale : (I.scale c hc).len = I.len := by
  rw [len, hi_scale, lo_scale, mul_div_mul_left _ _ hc.ne']
  rfl

@[simp] theorem width_scale : (I.scale c hc).width = I.width / c := by
  simp [width, div_eq_mul_inv, sub_mul]

@[simp] theorem scale_one : I.scale 1 zero_lt_one = I := by
  ext <;> simp

theorem scale_scale (d : ℝ) (hd : 0 < d) :
    (I.scale c hc).scale d hd = I.scale (d*c) (mul_pos hd hc) := by
  ext <;> simp [mul_assoc]

end Band
end OAI.NumberTheory.Beal
