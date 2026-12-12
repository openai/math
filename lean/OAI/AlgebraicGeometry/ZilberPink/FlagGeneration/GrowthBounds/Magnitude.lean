module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Arithmetic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

variable {r : ThermalInput} {s t : GrowthTerm}

open scoped Rat

instance : HeightBound ℚ := .map fun q => (q.num,q.den)

namespace WithinBound
variable {q : ℚ}

theorem numerator (h : WithinBound r q t) : WithinBound r q.num t := h.1

theorem denominator (h : WithinBound r q t) : WithinBound r q.den t := h.2

theorem divIntCheap : Cheap (fun p : ℤ × ℤ => p.1 /. p.2) := by
  apply Cheap.intro; start_ticket
  rintro r ⟨x,y⟩ h
  change WithinBound r (x /. y) _
  apply WithinBound.split (y = 0)
  · rintro rfl
    rw [Rat.divInt_zero]
    exact .fixed
  · intro hy
    obtain ⟨c,hx,hy'⟩ := Rat.num_den_mk hy (rfl : x /. y = _)
    have hc : c ≠ 0 := fun hz => hy (hy'.trans (by rw [hz,zero_mul]))
    have hl (a b : ℤ) (e : a = c * b) : b.natAbs ≤ a.natAbs := by
      rw [e,Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)
    exact ⟨h.fst.natAbs.smaller (hl _ _ hx), h.snd.natAbs.smaller (hl _ _ hy')⟩

theorem divInt {x y : ℤ} (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x /. y) (divIntCheap.bill.chain (s.join t)) :=
  divIntCheap.run (hx.pair hy)

end WithinBound

instance : BoundedArithmetic ℚ where
  add := by
    apply Cheap.intro; start_ticket; intro r q h
    rw [← Rat.num_divInt_den q.1, ← Rat.num_divInt_den q.2,
      Rat.divInt_add_divInt _ _ (by simp) (by simp)]
    exact ((h.fst.numerator.mul h.snd.denominator.intCast).add
      (h.snd.numerator.mul h.fst.denominator.intCast)).divInt
      (h.fst.denominator.intCast.mul h.snd.denominator.intCast)
  mul := by
    apply Cheap.intro; start_ticket; intro r q h
    rw [← Rat.num_divInt_den q.1, ← Rat.num_divInt_den q.2, Rat.divInt_mul_divInt]
    exact (h.fst.numerator.mul h.snd.numerator).divInt
      (h.fst.denominator.intCast.mul h.snd.denominator.intCast)

instance : BoundedInverse ℚ where
  inv := by
    apply Cheap.intro; start_ticket; intro r q h
    rw [Rat.inv_def]
    exact h.denominator.intCast.divInt h.numerator

theorem Scale.one_le (b : Scale) : 1 ≤ (b : ℝ) := one_le_two.trans b.2

theorem Scale.nonneg (b : Scale) : 0 ≤ (b : ℝ) := zero_le_one.trans b.one_le

instance : HeightBound ℝ where
  withinBound b n x := |x| ≤ (b : ℝ) ^ n
  extend {b _ _ _ _} h hb hn := (h.trans (pow_le_pow_right₀ b.one_le hn)).trans
    (pow_le_pow_left₀ b.nonneg hb _)
  exists_height x := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt |x| one_lt_two
    exact ⟨n,h.le⟩

namespace WithinBound
variable {x y : ℝ}

theorem abs_le (h : WithinBound r x t) : |x| ≤ (r.scale : ℝ) ^ t.eval r.m := h

theorem abs (h : WithinBound r x t) : WithinBound r |x| t := by
  change |_| ≤ _
  rw [abs_abs]; exact h

theorem of_abs (h : WithinBound r |x| t) : WithinBound r x t := by
  change |_| ≤ _ at h
  rw [abs_abs] at h; exact h

theorem of_abs_le (h : WithinBound r y t) (hle : |x| ≤ y) : WithinBound r x t :=
  hle.trans ((le_abs_self _).trans h.abs_le)

theorem of_le (h : WithinBound r y t) (h0 : 0 ≤ x) (hle : x ≤ y) : WithinBound r x t :=
  h.of_abs_le ((abs_of_nonneg h0).trans_le hle)

theorem scale : WithinBound r (r.scale : ℝ) (.const 1) := by
  change |_| ≤ _
  rw [abs_of_nonneg r.scale.nonneg, GrowthTerm.eval, pow_one]

theorem mag {n : ℕ} (hn : WithinBound r n t) (h : |x| ≤ (r.scale : ℝ) ^ n) : WithinBound r x t :=
  h.trans (pow_le_pow_right₀ r.scale.one_le hn.le)

end WithinBound

instance : BoundedArithmetic ℝ where
  add := by
    apply Cheap.intro; start_ticket; intro r p h
    have hm : WithinBound r (GrowthTerm.base.eval r.m) .base := le_refl _
    apply WithinBound.mag (hm.add (WithinBound.num (n := 1)))
    rw [pow_succ]
    apply (abs_add_le ..).trans
    apply (add_le_add h.fst.abs_le h.snd.abs_le).trans
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left r.scale.2 (pow_nonneg r.scale.nonneg _)
  mul := by
    apply Cheap.intro; start_ticket; intro r p h
    have hm : WithinBound r (GrowthTerm.base.eval r.m) .base := le_refl _
    apply WithinBound.mag (hm.add hm)
    rw [pow_add, abs_mul]
    exact mul_le_mul h.fst.abs_le h.snd.abs_le (abs_nonneg _) (pow_nonneg r.scale.nonneg _)

instance : HeightBound ℂ where
  withinBound b n z := ‖z‖ ≤ (b : ℝ) ^ n
  extend {b _ _ _ _} h hb hn := (h.trans (pow_le_pow_right₀ b.one_le hn)).trans
    (pow_le_pow_left₀ b.nonneg hb _)
  exists_height z := by
    obtain ⟨n,h⟩ := pow_unbounded_of_one_lt ‖z‖ one_lt_two
    exact ⟨n,h.le⟩

namespace WithinBound
variable {z : ℂ} {x : ℝ}

theorem norm_le (h : WithinBound r z t) : ‖z‖ ≤ (r.scale : ℝ) ^ t.eval r.m := h

theorem norm (h : WithinBound r z t) : WithinBound r ‖z‖ t := by
  change |_| ≤ _
  rw [abs_of_nonneg (norm_nonneg _)]
  exact h

theorem of_norm_le (h : WithinBound r x t) (hle : ‖z‖ ≤ x) : WithinBound r z t :=
  hle.trans ((le_abs_self _).trans h.abs_le)

theorem of_norm (h : WithinBound r ‖z‖ t) : WithinBound r z t := h.of_norm_le le_rfl

theorem ofReal (h : WithinBound r x t) : WithinBound r (x : ℂ) t := by
  change ‖_‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]; exact h

end WithinBound

instance : BoundedArithmetic ℂ where
  add := by
    apply Cheap.intro; start_ticket; intro r p h
    exact (h.fst.norm.add h.snd.norm).of_norm_le (norm_add_le ..)
  mul := by
    apply Cheap.intro; start_ticket; intro r p h
    exact (h.fst.norm.mul h.snd.norm).of_norm_le (norm_mul ..).le

theorem cheap_rat_cast_real : Cheap (fun q : ℚ => (q : ℝ)) := by
  apply Cheap.intro; start_ticket; intro r q h
  rw [Rat.cast_def]
  apply WithinBound.of_abs_le h.numerator.castInt.abs
  rw [abs_div]
  exact div_le_self (abs_nonneg _)
    (le_trans (by exact_mod_cast q.den_pos) (le_abs_self _))

theorem cheap_rat_cast_complex : Cheap (fun q : ℚ => (q : ℂ)) := by
  apply Cheap.intro; start_ticket; intro r q h
  rw [← Complex.ofReal_ratCast]
  exact (cheap_rat_cast_real.run h).ofReal
