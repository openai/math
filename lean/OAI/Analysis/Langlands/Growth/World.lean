module

public import OAI.Analysis.Langlands.GrowthBasic
public import OAI.Analysis.Langlands.Growth.Strength
public import OAI.Analysis.Langlands.Scale

/-!
# Comparisons for the growth tactic

Bundled ordered exponential field (the tactic works with real and hyperreal
instances). Linear inequalities, their strengths and combination.
-/

@[expose] public section

universe u

namespace OAI.Analysis.Langlands.Growth

structure World where
  K : Type u
  [field : Field K]
  [linearOrder : LinearOrder K]
  [ordered : IsStrictOrderedRing K]
  exp : K → K
  log : K → K
  rpow : K → K → K
  sqrt : K → K
  floor : K → K
  ceil : K → K
  exp_add x y : exp (x + y) = exp x * exp y
  exp_pos x : 0 < exp x
  exp_lt_exp {x y} : exp x < exp y ↔ x < y
  tangent x : x + 1 ≤ exp x
  exp_one_lt : exp 1 < 3
  log_zero : log 0 = 0
  exp_log {x} : x ≠ 0 → exp (log x) = |x|
  rpow_def {x} (y) : 0 < x → rpow x y = exp (log x * y)
  rpow_zero x : rpow x 0 = 1
  zero_rpow {y} : y ≠ 0 → rpow 0 y = 0
  sq_sqrt x : sqrt x ^ 2 = max x 0
  ln2_bounds : 9 < 13 * log 2 ∧ 10 * log 2 < 7
  sqrt_nonneg x : 0 ≤ sqrt x
  rpow_int x (n : ℤ) : rpow x n = x ^ n
  floor_bounds x : floor x ≤ x ∧ x < floor x + 1
  ceil_bounds x : x ≤ ceil x ∧ ceil x < x + 1

attribute [scoped instance] World.field World.linearOrder World.ordered

namespace World

variable (w : World)
variable {x y z : w.K}

def Gap (x y : w.K) := Huge (y - x)
def Loose (x y : w.K) := ¬ w.Gap y x

def Faint (x y : w.K) := Infinitesimal (max (x - y) 0)
def Sep (x y : w.K) := ¬ w.Faint y x

def Cmp (s : Strength) (x y : w.K) : Prop :=
  match s with
  | .loose => w.Loose x y
  | .faint => w.Faint x y
  | .sep => w.Sep x y
  | .weak => x ≤ y
  | .strict => x < y
  | .gap => w.Gap x y

/-! ### Combinators used by the tactic -/

def zro : w.K := 0
def plus (x y : w.K) := x + y
def scale (n : ℕ) (x : w.K) := n • x

lemma gap_lt (h : w.Gap x y) : x < y := sub_pos.mp (Huge.pos h)

lemma loose_of_le (h : x ≤ y) : w.Loose x y := fun g => h.not_gt (w.gap_lt g)

lemma loose_iff : w.Loose x y ↔ ∃ n : ℕ, x ≤ n + y := by
  simp only [Loose, Gap, not_huge, sub_le_iff_le_add]

lemma loose_trans (h : w.Loose x y) (g : w.Loose y z) : w.Loose x z := by
  rw [w.loose_iff] at *
  obtain ⟨n, h⟩ := h
  obtain ⟨m, g⟩ := g
  exact ⟨n + m, by rw [Nat.cast_add, add_assoc]; exact h.trans (by gcongr)⟩

lemma gap_loose (h : w.Gap x y) (g : w.Loose y z) : w.Gap x z :=
  of_not_not fun p => (w.loose_trans g p) h

lemma loose_gap (h : w.Loose x y) (g : w.Gap y z) : w.Gap x z :=
  of_not_not fun p => (w.loose_trans p h) g

lemma faint_of_le (h : x ≤ y) : w.Faint x y := by
  rw [Faint, max_eq_right (sub_nonpos.mpr h)]
  exact infinitesimal_zero

lemma sep_lt (h : w.Sep x y) : x < y := lt_of_not_ge fun g => h (w.faint_of_le g)

lemma faint_iff : w.Faint x y ↔ ∃ e, Infinitesimal e ∧ x ≤ e + y := by
  refine ⟨fun h => ⟨_, h, sub_le_iff_le_add.mp (le_max_left ..)⟩, ?_⟩
  rintro ⟨e, he, h⟩
  exact he.abs.mono (leO_of_le (le_max_right ..)
    (max_le ((sub_le_iff_le_add.mpr h).trans (le_abs_self _)) (abs_nonneg _)))

lemma faint_trans (h : w.Faint x y) (g : w.Faint y z) : w.Faint x z := by
  rw [w.faint_iff] at *
  obtain ⟨e, he, h⟩ := h
  obtain ⟨f, hf, g⟩ := g
  exact ⟨_, he.add hf, by rw [add_assoc]; exact h.trans (by gcongr)⟩

lemma sep_faint (h : w.Sep x y) (g : w.Faint y z) : w.Sep x z :=
  fun p => h (w.faint_trans g p)

lemma faint_sep (h : w.Faint x y) (g : w.Sep y z) : w.Sep x z :=
  fun p => g (w.faint_trans p h)

lemma loose_of_faint (h : w.Faint x y) : w.Loose x y :=
  fun g => (le_max_left _ _).not_gt (h.limited.lt g)

lemma sep_of_gap (h : w.Gap x y) : w.Sep x y := fun g => w.loose_of_faint g h

lemma not_cmp_flip (s : Strength) : (¬ w.Cmp s.flip y x) ↔ w.Cmp s x y := by
  cases s <;> simp only [Cmp, Strength.flip, Sep, Loose, not_lt, not_le, not_not]

lemma contrap (s : Strength) (x y : w.K) :
    (w.Cmp s.flip y x → False) → w.Cmp s x y := (w.not_cmp_flip _).mp

lemma conflict (s : Strength) (x y : w.K) : w.Cmp s x y → w.Cmp s.flip y x → False :=
  (w.not_cmp_flip _).mpr

lemma weaken (s t : Strength) (x y : w.K) (h : decide (t.rank ≤ s.rank) = true) :
    w.Cmp s x y → w.Cmp t x y := by
  cases s <;> cases t <;> first | exact id | contradiction | skip
  · exact w.loose_of_faint
  · exact w.loose_of_le
  · exact w.faint_of_le
  · exact fun g => w.loose_of_le (le_of_lt g)
  · exact fun g => w.faint_of_le (le_of_lt g)
  · exact le_of_lt
  · exact fun g => w.loose_of_le (w.sep_lt g).le
  · exact fun g => w.faint_of_le (w.sep_lt g).le
  · exact fun g => (w.sep_lt g).le
  · exact w.sep_lt
  · exact fun g => w.loose_of_le (w.gap_lt g).le
  · exact fun g => w.faint_of_le (w.gap_lt g).le
  · exact fun g => (w.gap_lt g).le
  · exact w.gap_lt
  · exact w.sep_of_gap

lemma cmp_loose {s : Strength} : w.Cmp s x y → w.Loose x y :=
  w.weaken s .loose x y (by cases s <;> rfl)

lemma cmp_trans (s t : Strength) (x y z : w.K)
    (h : w.Cmp s x y) (g : w.Cmp t y z) : w.Cmp (s.combine t) x z := by
  have hh := w.cmp_loose h
  have gg := w.cmp_loose g
  have hf := fun q => w.weaken s .faint x y q h
  have gf := fun q => w.weaken t .faint y z q g
  cases s <;> cases t <;>
    first
    | exact w.loose_trans hh gg
    | exact w.gap_loose h gg
    | exact w.loose_gap hh g
    | exact w.faint_trans (hf rfl) (gf rfl)
    | exact w.sep_faint h (gf rfl)
    | exact w.faint_sep (hf rfl) g
    | exact le_trans h g
    | exact lt_of_le_of_lt h g
    | exact lt_of_lt_of_le h g
    | exact lt_trans h g

lemma cmp_plus_right (s : Strength) (x y z : w.K) :
    w.Cmp s x y → w.Cmp s (x + z) (y + z) := by
  cases s <;> simp [Cmp, Gap, Loose, Sep, Faint]

lemma cmp_plus (s t : Strength) (x y u v : w.K)
    (h : w.Cmp s x y) (g : w.Cmp t u v) :
    w.Cmp (s.combine t) (w.plus x u) (w.plus y v) := by
  unfold plus
  refine w.cmp_trans _ _ _ _ _ (w.cmp_plus_right _ _ _ _ h) ?_
  rw [add_comm y, add_comm y]
  exact w.cmp_plus_right _ _ _ _ g

lemma cmp_scale (s : Strength) (n : ℕ) (x y : w.K) (h : w.Cmp s x y) :
    w.Cmp s (w.scale (n + 1) x) (w.scale (n + 1) y) := by
  unfold scale
  induction n with
  | zero => simpa
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul y]
      have g := w.cmp_plus _ _ _ _ _ _ ih h
      rwa [show s.combine s = s from by cases s <;> rfl] at g

lemma cmp_eq (x y : w.K) : x = y → w.Cmp .weak x y := le_of_eq
lemma cmp_eq_symm (x y : w.K) : x = y → w.Cmp .weak y x := ge_of_eq

lemma cmp_false (x y z : w.K) (h : w.Cmp .strict x y) (e : x = z) (e' : y = z) : False :=
  (ne_of_lt h) (e.trans e'.symm)

end World
end OAI.Analysis.Langlands.Growth

end

/-! Logarithms and growth comparisons in the setting of the growth tactic. -/

public section

namespace OAI.Analysis.Langlands.Growth.World

variable (w : World) {x y : w.K}

lemma exp_le_exp : w.exp x ≤ w.exp y ↔ x ≤ y :=
  by rw [← not_lt, w.exp_lt_exp, not_lt]

lemma exp_inj : Function.Injective w.exp := StrictMono.injective (fun _ _ => w.exp_lt_exp.mpr)

lemma exp_zero : w.exp 0 = 1 := by
  apply mul_left_cancel₀ (w.exp_pos 0).ne'
  rw [← w.exp_add, add_zero, mul_one]

lemma exp_neg (x : w.K) : w.exp (-x) = (w.exp x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← w.exp_add, neg_add_cancel, w.exp_zero])

lemma log_exp (x : w.K) : w.log (w.exp x) = x :=
  w.exp_inj <| (w.exp_log (w.exp_pos x).ne').trans (abs_of_pos (w.exp_pos x))

lemma log_one : w.log 1 = 0 := w.exp_zero ▸ w.log_exp 0

lemma log_mul (hx : x ≠ 0) (hy : y ≠ 0) : w.log (x * y) = w.log x + w.log y := by
  apply w.exp_inj
  rw [w.exp_log (mul_ne_zero hx hy), w.exp_add, w.exp_log hx, w.exp_log hy, abs_mul]

lemma log_inv (x : w.K) : w.log (x⁻¹) = -w.log x := by
  by_cases hx : x = 0
  · simp [hx, w.log_zero]
  apply w.exp_inj
  rw [w.exp_log (inv_ne_zero hx), w.exp_neg, w.exp_log hx, abs_inv]

lemma log_pow (x : w.K) (n : ℕ) : w.log (x ^ n) = n * w.log x := by
  induction n with
  | zero => simp [w.log_one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, w.log_zero]
    rw [pow_succ, w.log_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma gap_zero : w.Gap 0 x ↔ Huge x := by simp [Gap]
lemma loose_zero : w.Loose x 0 ↔ ¬ Huge x := w.gap_zero.not

lemma limited_cmp : Limited x ↔ w.Loose x 0 ∧ w.Loose 0 x := by
  rw [limited_iff_not_huge, w.loose_zero]
  simp only [Loose, Gap, zero_sub]

lemma limited_exp_natCast (n : ℕ) : Limited (w.exp n) := by
  induction n with
  | zero => simp [w.exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, w.exp_add]
    exact ih.mul ((limited_ofNat 3).of_le (w.exp_pos _).le w.exp_one_lt.le)

lemma loose_exp : w.Loose x y ↔ w.exp x ≼ₙ w.exp y := by
  rw [w.loose_iff, leO_iff, abs_of_pos (w.exp_pos _), abs_of_pos (w.exp_pos _)]
  constructor <;> rintro ⟨n, h⟩
  · obtain ⟨m, hm⟩ := limited_iff.mp (w.limited_exp_natCast n)
    refine ⟨m, (w.exp_le_exp.mpr h).trans ?_⟩
    rw [w.exp_add]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm) (w.exp_pos _).le
  · refine ⟨n, w.exp_le_exp.mp (h.trans ?_)⟩
    rw [w.exp_add]
    apply mul_le_mul_of_nonneg_right _ (w.exp_pos _).le
    exact (le_add_of_nonneg_right zero_le_one).trans (w.tangent _)

lemma loose_log (hx : x ≠ 0) (hy : y ≠ 0) : w.Loose (w.log x) (w.log y) ↔ x ≼ₙ y := by
  rw [w.loose_exp, w.exp_log hx, w.exp_log hy, abs_leO, leO_abs]

lemma gap_log (hx : x ≠ 0) (hy : y ≠ 0) : w.Gap (w.log x) (w.log y) ↔ x ≺ₙ y := by
  rw [← not_leO, ← w.loose_log hy hx, Loose, not_not]

lemma limited_log_bridge : w.Loose (w.log x) 0 ↔ Limited x := by
  by_cases hx : x = 0
  · exact iff_of_true (w.loose_of_le (by simp [hx, w.log_zero])) (hx ▸ limited_zero)
  rw [← w.log_one, w.loose_log hx one_ne_zero]
  rfl

lemma huge_log_bridge : Huge (w.log x) ↔ Huge |x| := by
  rw [huge_abs, ← w.limited_log_bridge, w.loose_zero, not_not]

lemma log_tangent (hx : x ≠ 0) : w.log x + 1 ≤ |x| := w.exp_log hx ▸ w.tangent _

lemma loose_log_tangent (x : w.K) (n : ℕ) : w.Loose (n * w.log x) |x| := by
  by_cases hx : x = 0
  · exact w.loose_of_le <| by simp [hx, w.log_zero]
  rw [w.loose_iff]
  refine ⟨n * n, ?_⟩
  rw [Nat.cast_mul, ← sub_le_iff_le_add', ← mul_sub]
  let y : w.K := w.log x - n
  have he : w.exp n * w.exp y = |x| := by
    rw [← w.exp_add, add_sub_cancel, w.exp_log hx]
  have he' (t : w.K) : t ≤ w.exp t :=
    (le_add_of_nonneg_right zero_le_one).trans (w.tangent _)
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (he' _) (Nat.cast_nonneg n)).trans
    (mul_le_mul_of_nonneg_right (he' _) (w.exp_pos _).le)

lemma faint_zero (hx : 0 ≤ x) : w.Faint x 0 ↔ Infinitesimal x := by
  rw [Faint, sub_zero, max_eq_left hx]

lemma sep_one : w.Sep 0 1 := by
  rw [Sep, w.faint_zero zero_le_one]
  exact not_infinitesimal_one

lemma inf_mag : w.Faint |x| 0 ↔ Infinitesimal x := by
  rw [w.faint_zero (abs_nonneg _), infinitesimal_abs]

lemma inf_log (hx : x ≠ 0) : w.Loose 0 (w.log x) ↔ w.Sep 0 |x| := by
  rw [Sep, w.inf_mag, Infinitesimal, not_ltO, ← w.loose_log one_ne_zero hx, w.log_one]

lemma log_tangent₂ (hx : x ≠ 0) (hy : y ≠ 0) :
    (w.log x - w.log y) * |y| ≤ |x| - |y| := by
  rw [le_sub_iff_add_le, ← add_one_mul]
  have e : |x| = w.exp (w.log x - w.log y) * |y| := by
    rw [← w.exp_log hy, ← w.exp_add, sub_add_cancel, w.exp_log hx]
  rw [e]
  exact mul_le_mul_of_nonneg_right (w.tangent _) (abs_nonneg _)

lemma faint_log (hx : x ≠ 0) (hy : y ≠ 0) {e : w.K}
    (h : |x| ≤ e + |y|) (he : Infinitesimal (e * |y|⁻¹)) :
    w.Faint (w.log x) (w.log y) :=
  w.faint_iff.mpr ⟨_, he, sub_le_iff_le_add.mp ((le_mul_inv_iff₀ (abs_pos.mpr hy)).mpr
    ((w.log_tangent₂ hx hy).trans (sub_le_iff_le_add.mpr h)))⟩

lemma faint_log_of_sep (hx : w.Sep 0 |x|) (h : w.Faint |x| |y|) :
    w.Faint (w.log x) (w.log y) := by
  have hy := w.sep_faint hx h
  obtain ⟨e, he, h⟩ := w.faint_iff.mp h
  apply w.faint_log (abs_pos.mp (w.sep_lt hx)) (abs_pos.mp (w.sep_lt hy)) h
  exact he.mul_limited ((limited_inv (w.sep_lt hy).ne').mpr
    ((w.faint_zero (abs_nonneg _)).not.mp hy))

lemma faint_log_of_gap (hx : w.Gap 0 |x|) (h : w.Loose |x| |y|) :
    w.Faint (w.log x) (w.log y) := by
  have hy := w.gap_loose hx h
  obtain ⟨n, h⟩ := w.loose_iff.mp h
  apply w.faint_log (abs_pos.mp (w.gap_lt hx)) (abs_pos.mp (w.gap_lt hy)) h
  exact (limited_natCast n).mul_infinitesimal (w.gap_zero.mp hy).infinitesimal_inv

lemma faint_of_log (hy : y ≠ 0) (hy' : Limited y) (h : w.Faint (w.log x) (w.log y)) :
    w.Faint |x| |y| := by
  by_cases hx : x = 0
  · exact w.faint_of_le (by simp [hx])
  have hxl := hy'.mono ((w.loose_log hx hy).mp (w.loose_of_faint h))
  obtain ⟨e, he, h⟩ := w.faint_iff.mp h
  refine w.faint_iff.mpr ⟨_, he.mul_limited hxl.abs, sub_le_iff_le_add.mp ?_⟩
  have g := neg_le_neg (w.log_tangent₂ hy hx)
  rw [neg_sub, ← neg_mul, neg_sub] at g
  exact g.trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h) (abs_nonneg _))

lemma gap_log_zero : w.Gap 0 (w.log x) ↔ ¬ Limited x := by
  rw [w.gap_zero, w.huge_log_bridge, huge_abs]

lemma moderate_log (hx : w.Gap 0 (w.log x)) (hy : w.Gap 0 (w.log y)) :
    Moderate y x ↔ w.Loose (w.log (w.log x)) (w.log (w.log y)) := by
  have xpos := w.gap_lt hx
  have ypos := w.gap_lt hy
  have x0 : x ≠ 0 := by rintro rfl; simp [w.log_zero] at xpos
  have y0 : y ≠ 0 := by rintro rfl; simp [w.log_zero] at ypos
  rw [w.loose_log xpos.ne' ypos.ne', leO_iff, abs_of_pos xpos, abs_of_pos ypos]
  constructor <;> rintro ⟨n, h⟩
  · rw [← w.loose_log x0 (pow_ne_zero n y0), w.log_pow, w.loose_iff] at h
    obtain ⟨m, h⟩ := h
    refine ⟨n + 1, h.trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add le_rfl (huge_iff.mp (w.gap_zero.mp hy) m).le
  · refine ⟨n, (w.loose_log x0 (pow_ne_zero n y0)).mp ?_⟩
    rw [w.log_pow]
    exact w.loose_of_le h

end OAI.Analysis.Langlands.Growth.World

end
