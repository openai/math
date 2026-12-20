module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.LineCore
public import Mathlib.Analysis.Real.Sqrt

/-!
# Real sequence API

We work with scalar asymptotics in the field `u.K` of real sequences
modulo a free ultrafilter. Thus we can do algebra directly on germs,
reasoning both exactly and up to infinitesimals. `u.g` takes the
germ of a sequence, and `u.c` embeds ℝ into `u.K`.
Use `simp only [g_pull]` to pull arithmetic through these maps,
including square root and finite sums.

The growth/asymptotics notation is from `OAI.NumberTheory.RankCircuits.Trop`:
here `x ≼ 1` means bounded, `x ≺ 1` infinitesimal. We additionally
have `x ≈ᵢ y` and `x ≤ᵢ y` for equality and inequality up to an
infinitesimal. The `trop` tactic works directly in this language.

`u.much_iff`, `u.limit_iff`, `u.bound_iff` connect to ordinary
tendsto/boundedness claims.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Line

open OAI.NumberTheory.RankCircuits.Growth

variable (u : Line)

/-! ## Moving arithmetic operations -/

@[g_pull] theorem g_const (x : ℝ) : u.g (fun _ => x) = u.c x := rfl

@[g_pull] theorem c_zero : u.c 0 = 0 := map_zero u.pkg.g
@[g_pull] theorem c_one : u.c 1 = 1 := map_one u.pkg.g

@[g_pull] theorem g_neg (f : ℕ → ℝ) :
    u.g (fun n => -(f n)) = -(u.g f) :=
  map_neg u.pkg.g f

@[g_pull] theorem c_neg (x : ℝ) :
    u.c (-x) = -(u.c x) :=
  u.g_neg (fun _ => x)

@[g_pull] theorem g_inv (f : ℕ → ℝ) :
    u.g (fun n => (f n)⁻¹) = (u.g f)⁻¹ :=
  u.pkg.inv f

@[g_pull] theorem c_inv (x : ℝ) :
    u.c (x⁻¹) = (u.c x)⁻¹ :=
  u.g_inv (fun _ => x)

@[g_pull] theorem g_abs (f : ℕ → ℝ) :
    u.g (fun n => |(f n)|) = |(u.g f)| :=
  u.pkg.abs f

@[g_pull] theorem c_abs (x : ℝ) :
    u.c (|x|) = |(u.c x)| :=
  u.g_abs (fun _ => x)

@[g_pull] theorem g_add (f h : ℕ → ℝ) :
    u.g (fun n => f n + h n) = u.g f + u.g h :=
  map_add u.pkg.g f h

@[g_pull] theorem c_add (x y : ℝ) :
    u.c (x + y) = u.c x + u.c y :=
  u.g_add (fun _ => x) (fun _ => y)

@[g_pull] theorem g_sub (f h : ℕ → ℝ) :
    u.g (fun n => f n - h n) = u.g f - u.g h :=
  map_sub u.pkg.g f h

@[g_pull] theorem c_sub (x y : ℝ) :
    u.c (x - y) = u.c x - u.c y :=
  u.g_sub (fun _ => x) (fun _ => y)

@[g_pull] theorem g_mul (f h : ℕ → ℝ) :
    u.g (fun n => f n * h n) = u.g f * u.g h :=
  map_mul u.pkg.g f h

@[g_pull] theorem c_mul (x y : ℝ) :
    u.c (x * y) = u.c x * u.c y :=
  u.g_mul (fun _ => x) (fun _ => y)

@[g_pull] theorem g_pow (f : ℕ → ℝ) (p : ℕ) :
    u.g (fun n => f n ^ p) = u.g f ^ p :=
  map_pow u.pkg.g f p

@[g_pull] theorem c_pow (x : ℝ) (p : ℕ) :
    u.c (x ^ p) = u.c x ^ p :=
  u.g_pow (fun _ => x) p

@[g_pull] theorem g_div (f h : ℕ → ℝ) :
    u.g (fun n => f n / h n) = u.g f / u.g h := by
  simp only [div_eq_mul_inv, g_mul, g_inv]

@[g_pull] theorem c_div (x y : ℝ) :
    u.c (x / y) = u.c x / u.c y :=
  u.g_div (fun _ => x) (fun _ => y)

@[g_pull] theorem c_ofNat (n : ℕ) [n.AtLeastTwo] :
    u.c ofNat(n) = ofNat(n) := map_ofNat u.pkg.g n

@[g_pull] theorem g_sum {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ) :
    u.g (fun n => ∑ i ∈ s, f n i) = ∑ i ∈ s, u.g (fun n => f n i) := by
  have e : (fun n => ∑ i ∈ s, f n i) = ∑ i ∈ s, fun n => f n i := by
    funext; rw [Finset.sum_apply]
  rw [e]
  exact map_sum u.pkg.g _ _

@[g_pull] theorem c_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    u.c (∑ i ∈ s, f i) = ∑ i ∈ s, u.c (f i) :=
  u.g_sum s (fun _ => f)

/-- Nonnegative square root (zero for negative inputs). -/
def sqrt (x : u.K) : u.K :=
  u.g (fun n => √((u.surj x).choose n))

@[g_pull] theorem g_sqrt (f : ℕ → ℝ) :
    u.g (fun n => √(f n)) = u.sqrt (u.g f) :=
  u.eq_iff.mpr ((u.eq_iff.mp (u.surj (u.g f)).choose_spec.symm).mono
    fun _ => congrArg Real.sqrt)

@[g_pull] theorem c_sqrt (x : ℝ) : u.c (√x) = u.sqrt (u.c x) :=
  u.g_sqrt (fun _ => x)

@[trop_trigger sqrt]
theorem sqrt_nonneg (x : u.K) : 0 ≤ u.sqrt x := by
  rw [← u.c_zero]
  exact u.le fun _ => Real.sqrt_nonneg _

@[trop_trigger sqrt]
theorem sqrt_spec (x : u.K) :
    u.sqrt x ^ 2 = max x 0 := by
  obtain ⟨f, rfl⟩ := u.surj x
  rcases le_total 0 (u.g f) with h|h
  · rw [max_eq_left h, ← u.g_sqrt, ← u.g_pow]
    rw [← u.c_zero] at h
    exact u.eq_iff.mpr ((u.le_iff.mp h).mono fun _ => Real.sq_sqrt)
  · rw [max_eq_right h, ← u.g_sqrt, ← u.g_pow, ← u.c_zero]
    rw [← u.c_zero] at h
    apply u.eq_iff.mpr
    filter_upwards [u.le_iff.mp h] with n hn
    rw [Real.sqrt_eq_zero_of_nonpos hn, sq, mul_zero]

/-! ## Asymptotics -/

variable {x y : u.K} {f h : ℕ → ℝ} {a b : ℝ}

theorem nonneg (p : ∀ n, 0 ≤ f n) : 0 ≤ u.g f := by
  rw [← u.c_zero]
  exact u.le p

theorem c_nonneg : 0 ≤ u.c a ↔ 0 ≤ a := by rw [← u.c_zero, u.c_le_iff]

theorem c_pos : 0 < u.c a ↔ 0 < a := by rw [← u.c_zero, u.c_lt_iff]

@[trop_trigger c]
theorem c_bound (a) : u.c a ≼ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |a| one_lt_two
  refine ⟨n, ?_⟩
  have h := u.c_le_iff.mpr hn.le
  rw [u.c_pow, u.c_abs, u.c_ofNat] at h
  rwa [abs_one, mul_one, abs_of_pos (zero_lt_two (α := u.K)), max_self]

@[trop_trigger c]
theorem c_regular (a) : u.c a ≠ 0 → 1 ≼ u.c a := by
  have h := u.c_bound a⁻¹
  rw [u.c_inv] at h
  trop only [h]

theorem bound : x ≼ 1 ↔ ∃ C : ℝ, |x| ≤ u.c C := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨2 ^ n, ?_⟩
    simpa only [g_pull, abs_one, mul_one, abs_of_pos (zero_lt_two (α := u.K)), max_self] using hn
  · rintro ⟨C,h⟩
    trop

theorem bound_iff : u.g f ≼ 1 ↔ ∃ C, ∀ᶠ n in u.l, |f n| ≤ C := by
  rw [bound, ← g_abs]
  exact exists_congr fun _ => u.le_iff

theorem upper (hx : u.g f ≼ 1) : ∃ C, ∀ᶠ n in u.l, f n ≤ C := by
  obtain ⟨C, h⟩ := u.bound_iff.mp hx
  exact ⟨C, h.mono fun _ h => (le_abs_self _).trans h⟩

theorem much : x ≺ 1 ↔ ∀ ε : ℝ, 0 < ε → |x| < u.c ε := by
  constructor
  · intro h ε hε
    trop only [h, u.c_pos.mpr hε]
  · rintro h ⟨n, hn⟩
    specialize h ((2 ^ n)⁻¹) (inv_pos.mpr (pow_pos zero_lt_two _))
    simp only [g_pull] at h
    rw [abs_one, abs_of_pos (zero_lt_two (α := u.K)), max_self] at hn
    apply (not_lt_of_ge hn)
    rw [← lt_inv_mul_iff₀ (pow_pos (zero_lt_two (α := u.K)) _), mul_one]
    exact h

theorem ale : x ≤ᵢ y ↔ ∀ ε : ℝ, 0 < ε → x < y + u.c ε := by
  rw [AlmostLE, much]
  exact forall₂_congr fun ε hε => by trop only [u.c_pos.mpr hε]

theorem ale_iff : u.g f ≤ᵢ u.g h ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u.l, f n < h n + ε := by
  rw [ale]
  exact forall₂_congr fun ε _ => by rw [c, ← u.g_add, lt_iff]

theorem c_ale : u.c a ≤ᵢ u.c b ↔ a ≤ b := by
  rw [← u.c_le_iff]
  have h := u.c_regular (a - b)
  rw [c_sub] at h
  trop

theorem c_aeq : u.c a ≈ᵢ u.c b ↔ a = b := by
  rw [← u.c_eq_iff]
  have h := u.c_regular (a - b)
  rw [c_sub] at h
  trop

theorem much_iff :
    u.g f ≺ 1 ↔ Tendsto f u.l (𝓝 0) := by
  rw [much, Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero]
  rw [← g_abs]
  exact forall₂_congr fun _ _ => u.lt_iff

theorem limit_iff :
    u.g f ≈ᵢ u.c a ↔ Tendsto f u.l (𝓝 a) := by
  rw [AlmostEq, c, ← g_sub, much_iff, tendsto_sub_nhds_zero_iff]

theorem compact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (g : ℕ → X) (hg : ∀ᶠ n in u.l, g n ∈ s) :
    ∃ x ∈ s, Tendsto g u.l (𝓝 x) :=
  hs.ultrafilter_le_nhds' (u.ul.map g) hg

theorem exists_limit (hx : x ≼ 1) : ∃ a, x ≈ᵢ u.c a := by
  obtain ⟨f, rfl⟩ := u.surj x
  obtain ⟨C,hC⟩ := u.bound_iff.mp hx
  obtain ⟨a,_,ha⟩ := u.compact (isCompact_Icc (a := -C) (b := C)) f
    (hC.mono fun _ h => abs_le.mp h)
  exact ⟨a,u.limit_iff.mpr ha⟩

theorem dist_iff {X : Type*} [PseudoMetricSpace X] {g : ℕ → X} {t : X} :
    u.g (fun n => dist (g n) t) ≺ 1 ↔ Tendsto g u.l (𝓝 t) := by
  rw [much_iff, tendsto_iff_dist_tendsto_zero (a := t)]

theorem proper {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (g : ℕ → X) (t : X) (h : u.g (fun n => dist (g n) t) ≼ 1) :
    ∃ x, Tendsto g u.l (𝓝 x) := by
  obtain ⟨C,hC⟩ := u.upper h
  obtain ⟨x,_,hx⟩ := u.compact (isCompact_closedBall t C) g hC
  exact ⟨x,hx⟩

/-- Standard part, meaningful at bounded values. -/
def st (x : u.K) : ℝ :=
  open Classical in
  if h : x ≼ 1 then (u.exists_limit h).choose else 0

theorem st_spec (hx : x ≼ 1) : x ≈ᵢ u.c (u.st x) := by
  rw [st, dite_eq_left hx]
  exact (u.exists_limit hx).choose_spec

/-- A null sequence. -/
def tiny (n : ℕ) : ℝ := 1 / (n + 1)

theorem tiny_pos (n) : 0 < tiny n :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

@[trop_trigger g]
theorem tiny_much : u.g tiny ≺ 1 ∧ 0 < u.g tiny := by
  refine ⟨u.much_iff.mpr ?_,?_⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u.top
  rw [← u.c_zero]
  exact u.lt tiny_pos

theorem infinite {g : ℕ → ℕ} (h : Tendsto g u.l Filter.atTop) :
    1 ≺ u.g (fun n => ↑(g n)) := by
  intro hx
  obtain ⟨C,hC⟩ := u.upper hx
  obtain ⟨n,hn,hn'⟩ := (hC.and (((tendsto_natCast_atTop_atTop (R := ℝ)).comp h).eventually
    (eventually_gt_atTop C))).exists
  exact not_lt_of_ge hn hn'

end OAI.NumberTheory.BSD.RADCOM.Frames.Line

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Line
open OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} {s : Finset ι} {x y : ι → K} {t : K}

theorem sum_bound (h : ∀ i ∈ s, x i ≼ t) : (∑ i ∈ s, x i) ≼ t :=
  Finset.sum_induction _ (· ≼ t) (fun _ _ => Grow.add) (Grow.zero _) h

theorem sum_much (h : ∀ i ∈ s, x i ≺ 1) : (∑ i ∈ s, x i) ≺ 1 :=
  Finset.sum_induction _ (· ≺ 1) (fun _ _ => Much.add) (by trop) h

theorem sum_ale (h : ∀ i ∈ s, x i ≤ᵢ y i) :
    (∑ i ∈ s, x i) ≤ᵢ ∑ i ∈ s, y i :=
  by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .refl _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_aeq (h : ∀ i ∈ s, x i ≈ᵢ y i) :
    (∑ i ∈ s, x i) ≈ᵢ ∑ i ∈ s, y i :=
  by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .refl _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end OAI.NumberTheory.BSD.RADCOM.Frames.Line
