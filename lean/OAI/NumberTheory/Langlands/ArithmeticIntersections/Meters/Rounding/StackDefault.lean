module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.StackBook

/-!
# A coherent rounding by commensurability classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter
open scoped Topology

namespace Rounding

/-- Rational commensurability. -/
def comm : Setoid ℝ where
  r x y := ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m * x = n * y
  iseqv := {
    refl := fun _ => ⟨1, 1, Nat.one_pos, Nat.one_pos, rfl⟩
    symm := by rintro x y ⟨m,n,hm,hn,e⟩; exact ⟨_, _, hn, hm, e.symm⟩
    trans := by
      rintro x y z ⟨m,n,hm,hn,e⟩ ⟨a,b,ha,hb,f⟩
      refine ⟨a*m, n*b, by positivity, by positivity, ?_⟩
      rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, e, mul_left_comm, f, ← mul_assoc]
  }

/-- Representative rate. -/
def rep (w : ℝ) : ℝ := (Quotient.mk comm w).out

lemma relation (w : ℝ) : comm.r w (rep w) :=
  Quotient.exact (Quotient.out_eq _).symm

lemma rep_mul (w : ℝ) (k : ℕ) (hk : 0 < k) :
    rep (k * w) = rep w :=
  congrArg Quotient.out (Quotient.sound (s := comm) ⟨1, k, Nat.one_pos, hk, by simp⟩)

/-- Number of groups of `s!` letters at the representative rate. -/
def groups (v : ℝ) (s : ℕ) : ℕ := ⌈v * (2 * scale s)⌉₊

def wanted (w : ℝ) (s : ℕ) : ℝ :=
  w / rep w * (groups (rep w) s * scale s)

def count : Counts :=
  fun w s => if w = 0 then 0 else max 1 ⌊wanted w s⌋₊

variable {w : ℝ}

lemma count_pos (hw : 0 < w) (s : ℕ) : 0 < count w s := by
  unfold count
  rw [ite_eq_right hw.ne']
  exact lt_max_of_lt_left Nat.one_pos

lemma rep_pos (hw : 0 < w) : 0 < rep w := by
  obtain ⟨m,n,hm,hn,e⟩ := relation w
  exact pos_of_mul_pos_right (e ▸ mul_pos (by positivity) hw) (by positivity)

lemma eventually_count (hw : 0 < w) :
    ∀ᶠ s in atTop, (count w s : ℝ) = wanted w s := by
  obtain ⟨m,n,hm,hn,e⟩ := relation w
  have hr := rep_pos hw
  filter_upwards [eventually_ge_atTop m] with s hs
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hm hs
  have ratio : w / rep w * m = n := by
    rw [mul_comm, ← mul_div_assoc, e, mul_div_cancel_right₀ _ hr.ne']
  have pos : 0 < wanted w s := by
    have g : 0 < groups (rep w) s :=
      Nat.ceil_pos.mpr (mul_pos hr (mul_pos (by norm_num) (scale_pos _)))
    exact mul_pos (div_pos hw hr) (mul_pos (by positivity) (scale_pos _))
  have nat : wanted w s = ((groups (rep w) s * (n * k) : ℕ) : ℝ) := by
    push_cast
    rw [wanted, scale_factorial, hk, Nat.cast_mul, mul_left_comm, ← mul_assoc (w / _), ratio]
  rw [nat] at pos
  rw [count, ite_eq_right hw.ne', nat, Nat.floor_natCast, max_eq_right (by exact_mod_cast pos)]

lemma count_mul (hw : 0 < w) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ s in atTop, count (k * w) s = k * count w s := by
  filter_upwards [eventually_count hw,
    eventually_count (show 0 < k * w by positivity)] with s f g
  apply_fun ((↑) : ℕ → ℝ)
  · rw [g, Nat.cast_mul, f, wanted, wanted, rep_mul w _ hk, mul_div_assoc, mul_assoc]
  · exact Nat.cast_injective

lemma tends_groups {v : ℝ} (hv : 0 < v) :
    Tendsto (fun s => groups v s / (2 * scale s)) atTop (𝓝 v) := by
  have high : Tendsto (fun s => v + 1 / (2 * scale s)) atTop (𝓝 v) := by
    simpa only [add_zero] using tendsto_const_nhds (x := v) |>.add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (scale_top.const_mul_atTop
        (show (0:ℝ) < 2 by norm_num)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
  · intro s
    exact (le_div_iff₀ (mul_pos (by norm_num) (scale_pos s))).mpr (Nat.le_ceil _)
  · intro s
    have p := scale_pos s
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le

lemma rate (hw : 0 ≤ w) :
    Tendsto (fun s => count w s / (2 * scale s ^ 2)) atTop (𝓝 w) := by
  rcases hw.eq_or_lt with rfl|hw
  · simp [count]
  have hr := rep_pos hw
  have h := (tends_groups hr).const_mul (w / rep w)
  rw [div_mul_cancel₀ _ hr.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_count hw] with s e
  rw [e, wanted]
  have := scale_pos s
  field_simp

variable {rawFog : UFrame ℕ} [RawFree rawFog]

lemma stack : StackBook count := ⟨fun _ h => (rate h).mono_left haze_free⟩

lemma coherent : CoherentCounts count :=
  fun _ hw k hk => haze_free (count_mul hw k hk)

end Rounding
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
