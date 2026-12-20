module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Optic

/-! # Dithering grid -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Filter

def falls (d t : ℝ) : ℝ := ⌊t/d⌋ * d

variable {d a b t : ℝ}

@[simp] theorem rises_zero (d) : rises d 0 = 0 := by simp [rises]

variable (hd : 0 < d)
include hd

theorem le_rises (t) : t ≤ rises d t :=
  (div_le_iff₀ hd).mp (Int.le_ceil _)

theorem rises_lt (t) : rises d t < t+d := by
  rw [rises, ← lt_div_iff₀ hd, add_div, div_self hd.ne']
  exact Int.ceil_lt_add_one _

theorem rises_gc : GaloisConnection (rises d) (falls d) := by
  intro s t
  rw [rises, falls, ← le_div_iff₀ hd, ← Int.le_floor, Int.ceil_le, div_le_iff₀ hd]

theorem rises_sub (t) (i : ℤ) : rises d (t-i*d) = rises d t - i*d := by
  rw [rises, rises, sub_div, mul_div_cancel_right₀ _ hd.ne', Int.ceil_sub_intCast]
  push_cast
  ring

theorem rises_sub_nat (t) (i : ℕ) : rises d (t-i*d) = rises d t - i*d := by
  simpa using rises_sub hd t (i:ℤ)

theorem rises_nat (i : ℕ) : rises d (i*d) = i*d := by
  simp [rises,hd.ne']

theorem rises_cell {i : ℕ} (hl : i*d < t) (hr : t ≤ (i+1:ℕ)*d) :
    rises d t = (i+1:ℕ)*d := by
  apply le_antisymm ((rises_gc hd).monotone_l hr |>.trans_eq (rises_nat hd _))
  have l : (i:ℤ) < ⌈t/d⌉ := by simpa [Int.lt_ceil, lt_div_iff₀ hd] using hl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.mpr l) hd.le

theorem grain_gc (t) :
    GaloisConnection (fun s => t + rises d s) (fun u => falls d (u-t)) :=
  fun _ _ => by rw [← le_sub_iff_add_le', rises_gc hd]

omit hd in
/-- A function with constant tails which in between is determined by a
stepped function is itself stepped. -/
theorem stepped_mid {α β : Type*} {f : ℝ → α} {g : ℝ → β}
    (s : Stepped f)
    (lo : ∀ ⦃x y⦄, x ≤ a → y ≤ a → g x = g y)
    (hi : ∀ ⦃x y⦄, b < x → b < y → g x = g y)
    (mid : ∀ ⦃x y⦄, x ∈ Set.Ioc a b → y ∈ Set.Ioc a b → f x = f y → g x = g y) :
    Stepped g := by
  refine (s.pair ((Stepped.test a).pair (Stepped.test b))).of_fibers ?_
  intro x y h
  simp only [Prod.mk.injEq, eq_iff_iff] at h
  rcases le_or_gt x a with h₁|h₁
  · exact lo h₁ (h.2.1.mp h₁)
  rcases le_or_gt x b with h₂|h₂
  · exact mid ⟨h₁,h₂⟩ ⟨not_le.mp (h.2.1.not.mp h₁.not_ge),h.2.2.mp h₂⟩ h.1
  exact hi h₂ (not_le.mp (h.2.2.not.mp h₂.not_ge))

/-- A dither-family constancy criterion on the range of scores. -/
theorem stepped_grain {α β : Type*} [PartialOrder α] [OrderBot α]
    {X : α} {F : ℝ → α} (f : Ladder X F)
    (ha : F a = X) (hb : Ceil F b) {g : ℝ → β}
    (lo : ∀ ⦃x y⦄, x ≤ a → y ≤ a → g x = g y)
    (hi : ∀ ⦃x y⦄, b < x → b < y → g x = g y)
    (dep : ∀ ⦃x y⦄, grain F d x = grain F d y → g x = g y) :
    Stepped g := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  rw [div_lt_iff₀ hd] at hn
  let f₀ := fun x : ℝ => fun i : Finset.Icc (-(n:ℤ)) (n:ℤ) => F (x + (i:ℤ)*d)
  have s : Stepped f₀ := Stepped.pi fun i => f.step.shift' _
  apply stepped_mid s lo hi
  intro x y hx hy h
  refine dep (funext fun t => ?_)
  rw [grain, grain, rises]
  generalize ⌈t/d⌉ = i
  rcases le_or_gt (-(n:ℤ)) i with hil|hil
  · rcases le_or_gt i (n:ℤ) with hir|hir
    · exact congrFun h ⟨i,Finset.mem_Icc.mpr ⟨hil,hir⟩⟩
    · have := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ i by exact_mod_cast hir.le) hd.le
      rw [hb (by linarith [hx.1]), hb (by linarith [hy.1])]
  · have := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ -(n:ℝ) by exact_mod_cast hil.le) hd.le
    rw [f.floor ha (by linarith [hx.2]), f.floor ha (by linarith [hy.2])]

/-- Mesh-sample of a family with constant tails is stepped. -/
theorem stepped_rises {α : Type*} {f : ℝ → α} {l r}
    (lo : ∀ᶠ x in atBot, f x = l) (hi : ∀ᶠ x in atTop, f x = r) :
    Stepped (fun x => f (rises d x)) := by
  obtain ⟨a,ha⟩ := eventually_atBot.mp lo
  obtain ⟨b,hb⟩ := eventually_atTop.mp hi
  let g := fun x : ℝ => fun i : Finset.Icc ⌈(a-d)/d⌉ ⌈b/d⌉ => x ≤ (i:ℤ)*d
  have s : Stepped g := Stepped.pi fun i => Stepped.test _
  apply stepped_mid (a := a-d) (b := b) s
  · intro x y hx hy
    rw [ha _ (by linarith [rises_lt hd x]), ha _ (by linarith [rises_lt hd y])]
  · intro x y hx hy
    rw [hb _ (hx.le.trans (le_rises hd x)), hb _ (hy.le.trans (le_rises hd y))]
  · have h {x y} (hy : y ∈ Set.Ioc (a-d) b) (e : g x = g y) : ⌈x/d⌉ ≤ ⌈y/d⌉ := by
      rw [Int.ceil_le, div_le_iff₀ hd]
      have mem := Finset.mem_Icc.mpr
        (show ⌈(a-d)/d⌉ ≤ ⌈y/d⌉ ∧ ⌈y/d⌉ ≤ ⌈b/d⌉ by
          rcases hy with ⟨h1,h2⟩; constructor <;> gcongr)
      exact (congrFun e ⟨_,mem⟩).mpr (le_rises hd y)
    intro x y hx hy e
    rw [rises, rises, le_antisymm (h hy e) (h hx e.symm)]

variable {f : ℝ → ℝ} {n : ℕ}
open intervalIntegral

omit hd in
theorem sum_integral_cell (s : Stepped f) (n : ℕ) (d : ℝ) :
    ∫ t in 0..(n*d), f t =
      ∑ i ∈ Finset.range n, ∫ t in (i*d)..((i+1:ℕ)*d), f t := by
  simpa only [Nat.cast_zero, zero_mul] using
    (sum_integral_adjacent_intervals (a := fun i => i*d) (n := n) (fun _ _ => s.ii)).symm

theorem pay_sample (s : Stepped f) (l : ∀ t ≤ 0, f t = f 0)
    (r : ∀ t > n*d, f t = 0)
    (p : ∀ t, f t = f (rises d t)) :
    pay f = ∑ i ∈ Finset.range n, d * f ((i+1:ℕ)*d) := by
  rw [pay_eq s.ii l r, zero_mul, zero_add, mul_zero, sub_zero, sum_integral_cell s]
  apply Finset.sum_congr rfl
  intro i _
  have le : i*d ≤ (i+1:ℕ)*d := by gcongr; simp
  calc
    _ = _ := integral_flat le (c := f ((i+1:ℕ)*d)) fun t ht =>
      (p t).trans (by rw [rises_cell hd ht.1 ht.2])
    _ = _ := by push_cast; ring

/-- If a boundedly supported discrepancy sums to zero on each progression,
its total vanishes. -/
theorem pay_zero_dither (s : Stepped f) (l : ∀ t ≤ d, f t = 0)
    (r : ∀ t > n*d, f t = 0)
    (p : ∀ t ∈ Set.Ioc 0 d, ∑ i ∈ Finset.range n, f (t+(i+1:ℕ)*d) = 0) :
    pay f = 0 := by
  let m := n+1
  have le : n*d ≤ m*d := by gcongr; exact Nat.le_succ _
  rw [pay_eq (a := 0) (b := m*d) s.ii (fun _ h => l _ (h.trans hd.le))
    (fun _ h => r _ (le.trans_lt h)), zero_mul, zero_add, mul_zero, sub_zero,
    sum_integral_cell s]
  have cell (i : ℕ) : (∫ t in (i*d)..((i+1:ℕ)*d), f t) =
      ∫ t in 0..d, f (t+i*d) := by
    rw [integral_comp_add_right, zero_add, add_comm d, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
  simp_rw [cell]
  rw [← integral_finsetSum (fun (i : ℕ) _ => (s.shift' (i*d)).ii)]
  refine (integral_flat hd.le (c := 0) ?_).trans (mul_zero _)
  intro t ht
  change (∑ i ∈ Finset.range (n+1), f (t+i*d)) = 0
  rw [Finset.sum_range_succ', p t ht, Nat.cast_zero, zero_mul, add_zero, l _ ht.2, add_zero]

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
