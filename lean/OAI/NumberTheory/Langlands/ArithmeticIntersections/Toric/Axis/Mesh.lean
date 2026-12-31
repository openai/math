module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Space

/-!
# Meshes of a monomial window
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Mesh
open Filter Topology

variable {g m : ℕ}

abbrev Grid (g m : ℕ) := Fin g → Fin (m+1)

def span (m : ℕ) (a : Vec g) : Vec g := fun i => a i / (m+1:ℝ)
def lo (a : Vec g) (j : Grid g m) : Vec g := fun i => span m a i * (j i).val
def hi (a : Vec g) (j : Grid g m) : Vec g := lo a j + span m a

variable {a : Vec g} (ha : Pos a) (j : Grid g m)
include ha

lemma span_pos : Pos (span m a) := fun i => div_pos (ha i) (by positivity)

lemma lo_nonneg : 0 ≤ lo a j := fun i =>
  mul_nonneg (span_pos ha i).le (by positivity)

lemma hi_pos : Pos (hi a j) := fun i =>
  add_pos_of_nonneg_of_pos (lo_nonneg ha j i) (span_pos ha i)

lemma hi_le : hi a j ≤ a := by
  intro i
  have h : (j i).val + 1 ≤ (m+1:ℝ) := by exact_mod_cast (j i).isLt
  calc
    hi a j i = span m a i * ((j i).val + 1) := by rw [mul_add, mul_one]; rfl
    _ ≤ span m a i * (m+1:ℝ) := mul_le_mul_of_nonneg_left h (span_pos ha i).le
    _ = a i := div_mul_cancel₀ _ (by positivity)

lemma hi_mono : Monotone (hi (m := m) a) := fun _ _ h i =>
  add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (span_pos ha i).le) _

lemma hi_le_lo {j k : Grid g m} {i} (h : j i < k i) : hi a j i ≤ lo a k i := by
  have he : (j i).val + 1 ≤ ((k i).val : ℝ) := by
    exact_mod_cast (show (j i).val + 1 ≤ (k i).val from h)
  have := mul_le_mul_of_nonneg_left he (span_pos (m := m) ha i).le
  rw [mul_add, mul_one] at this
  exact this

lemma area_span : Fintype.card (Grid g m) * area (span m a) = area a := by
  rw [area_eq (span_pos ha).le, area_eq ha.le]
  simp [Grid, span, Finset.prod_div_distrib]
  field_simp

omit ha in
lemma span_tends (a : Vec g) : Tendsto (fun t => span t a) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma dense {x y : Vec g} (hx : 0 ≤ x) (hy : y ≤ a) (h : ∀ i, x i < y i) :
    ∀ᶠ t in atTop, ∃ j : Grid g t, x ≤ hi a j ∧ hi a j ≤ y := by
  have ev : ∀ᶠ t in atTop, ∀ i, span t a i < y i - x i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp (span_tends a) i).eventually
      (gt_mem_nhds (sub_pos.mpr (h i)))
  filter_upwards [ev] with t ht
  let n i := ⌊x i / span t a i⌋₊
  have low i : (n i : ℝ) * span t a i ≤ x i :=
    (le_div_iff₀ (span_pos ha i)).mp (Nat.floor_le (div_nonneg (hx i) (span_pos ha i).le))
  have up i : x i < ((n i : ℝ)+1) * span t a i :=
    (div_lt_iff₀ (span_pos ha i)).mp (Nat.lt_floor_add_one _)
  have hn i : n i < t+1 := by
    have he : span t a i * (t+1:ℝ) = a i := div_mul_cancel₀ _ (by positivity)
    have : (n i : ℝ) < t+1 := by
      apply lt_of_mul_lt_mul_left _ (span_pos (m := t) ha i).le
      linarith only [low i, h i, hy i, he]
    exact_mod_cast this
  refine ⟨fun i => ⟨_, hn i⟩, fun i => ?_, fun i => ?_⟩ <;>
    dsimp only [hi, lo, Pi.add_apply]
  · linarith only [up i]
  · linarith only [low i, ht i]

abbrev Member (a : Vec g) (j : Grid g m) {n} (y : Slot a n) :=
  In y (span m a) (lo a j)

lemma ends :
    ∀ᶠ n in U.f, ∀ i, tick n (lo a j i) + deg n (span m a i) = deg n (hi a j i) := by
  refine eventually_all.mpr ?_
  intro i
  filter_upwards [deg_eq (span_pos (m := m) ha i), deg_eq (hi_pos ha j i),
    tick_add (lo_nonneg ha j i) (span_pos (m := m) ha i).le] with n u v e
  change tick n (hi a j i) = _ at e
  omega

lemma low_iff (k : Grid g m) :
    ∀ᶠ n in U.f, ∀ y : Slot a n, Member a j y → (Low y (hi a k) ↔ j ≤ k) := by
  by_cases h : j ≤ k
  · filter_upwards [ends ha j, sub (hi_pos ha j).le (hi_mono ha h)] with n u v
    exact fun y hy => iff_of_true (fun i => (hy i).2.trans ((u i).le.trans (v i))) h
  obtain ⟨i, hi⟩ : ∃ i, k i < j i := by
    by_contra! g
    exact h g
  filter_upwards [deg_eq (hi_pos ha k i),
    tick_le (hi_pos ha k i).le (hi_le_lo ha hi)] with n u v
  intro y hy
  refine iff_of_false (fun e => ?_) h
  have := e i
  have := (hy i).1
  omega

variable (R : Type) [CommRing R]
open scoped Matrix

abbrev win (a : Vec g) (j : Grid g m) :=
  ins R a (span m a) (lo a j)

lemma win_inv :
    ∀ᶠ n in U.f, win R a j n * (win R a j n)ᵀ = 1 := by
  filter_upwards [fit (lo_nonneg ha j) (span_pos ha) (hi_le ha j)] with n h
  exact ins_rows h

lemma orth {j k : Grid g m} (ne : j ≠ k) :
    ∀ᶠ n in U.f, win R a j n * (win R a k n)ᵀ = 0 := by
  filter_upwards [low_iff ha j j, low_iff ha j k, low_iff ha k k, low_iff ha k j] with n a₁ a₂ b₁ b₂
  ext x z : 1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.transpose_apply]
  by_cases hx : win R a j n x y = 0
  · rw [hx, zero_mul]
  by_cases hz : win R a k n z y = 0
  · rw [hz, mul_zero]
  have u := ins_in hx
  have v := ins_in hz
  exact (ne (le_antisymm ((a₂ y u).mp ((b₁ y v).mpr le_rfl))
    ((b₂ y v).mp ((a₁ y u).mpr le_rfl)))).elim

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Mesh
