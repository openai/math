module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.SoftHard

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Filter Topology
open scoped Classical

/-- Mesh step. -/
def step (n : ℕ) : ℝ := ((n+1 : ℝ)^4)⁻¹

lemma step_pos (n) : 0 < step n := by unfold step; positivity

/-- Mesh indexing set. -/
def zone (n : ℕ) : Finset ℤ :=
  Finset.Ico (-((n+1 : ℤ)^5)) ((n+1 : ℤ)^5)

abbrev Spot (n : ℕ) := ↥(zone n)

variable {n : ℕ}

/-- Mesh point. -/
def pos (i : Spot n) : ℝ := (i.val : ℝ) * step n

lemma total_step (n : ℕ) :
    (Fintype.card (Spot n) : ℝ) * step n = 2*(n+1 : ℝ) := by
  have h : ((zone n).card : ℝ) = (n+1 : ℝ)^5 - -(n+1 : ℝ)^5 := by
    exact_mod_cast Int.card_Ico_of_le _ _ (neg_le_self (by positivity))
  unfold Spot step
  rw [Fintype.card_coe, h]
  field_simp
  ring

lemma tendsto_radius : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

lemma tendsto_step : Tendsto step atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_radius).inv_tendsto_atTop

private lemma mem_zone {i : ℤ} :
    i ∈ zone n ↔ -(n+1 : ℝ) ≤ (i : ℝ) * step n ∧ (i : ℝ) * step n < (n+1 : ℝ) := by
  unfold zone step
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity), neg_mul,
    ← pow_succ', Finset.mem_Ico]
  norm_cast

private lemma ceil_tendsto (x : ℝ) :
    Tendsto (fun n => (⌈x / step n⌉ : ℝ) * step n) atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => x + step n) atTop (𝓝 x) by simpa using tendsto_step.const_add x)
  · exact fun n => (div_le_iff₀ (step_pos n)).mp (Int.le_ceil _)
  · intro n
    apply (le_div_iff₀ (step_pos n)).mp
    rw [add_div, div_self (step_pos n).ne']
    exact (Int.ceil_lt_add_one _).le

def extent (n : ℕ) (l r : ℝ) : ℝ :=
  ∑ i : Spot n, if pos i ∈ Set.Ico l r then step n else 0

lemma extent_tendsto (l r : ℝ) :
    Tendsto (fun n => extent n l r) atTop (𝓝 (max (r-l) 0)) := by
  apply (((ceil_tendsto r).sub (ceil_tendsto l)).max tendsto_const_nhds).congr'
  filter_upwards [tendsto_radius.eventually (eventually_ge_atTop (-l)),
    tendsto_radius.eventually (eventually_ge_atTop r)] with n hn hn'
  have hz : {i ∈ zone n | ((i : ℤ) : ℝ)*step n ∈ Set.Ico l r} =
      Finset.Ico ⌈l / step n⌉ ⌈r / step n⌉ := by
    ext i
    rw [Finset.mem_filter, mem_zone, Set.mem_Ico,
      Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ (step_pos n),
      lt_div_iff₀ (step_pos n)]
    exact and_iff_right_of_imp fun h => ⟨(neg_le.mp hn).trans h.1, h.2.trans_le hn'⟩
  have e : (∑ i ∈ zone n, if (i : ℝ)*step n ∈ Set.Ico l r then step n else 0) =
      extent n l r :=
    Finset.sum_subtype (p := fun i => i ∈ zone n) _ (fun _ => Iff.rfl) _
  rw [← e, ← Finset.sum_filter, hz, Finset.sum_const, Int.card_Ico, nsmul_eq_mul,
    ← Int.cast_natCast (R := ℝ), Int.toNat_eq_max]
  push_cast
  rw [max_mul_of_nonneg _ _ (step_pos n).le, sub_mul, zero_mul]

structure Portions (J : Type) where
  l : J → ℝ
  r : J → ℝ
  disj : Pairwise fun i j => Disjoint (Set.Ico (l i) (r i)) (Set.Ico (l j) (r j))

namespace Portions
variable {J : Type} (p : Portions J)

def part (j : J) : Set ℝ := Set.Ico (p.l j) (p.r j)

def width (j : J) : ℝ := max (p.r j - p.l j) 0

lemma unique {x i j} (hi : x ∈ p.part i) (hj : x ∈ p.part j) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (p.disj h) hi hj

/-- Assign targets to mesh positions, base target `b` for unused positions. -/
def spread {α : Type*} (b : α) (C : J → α) (i : Spot n) : α :=
  if h : ∃ j, pos i ∈ p.part j then C h.choose else b

variable {α : Type*}

lemma spread_mem (b : α) (C : J → α) {i : Spot n} {j} (h : pos i ∈ p.part j) :
    p.spread b C i = C j := by
  have e : ∃ j, pos i ∈ p.part j := ⟨_, h⟩
  rw [spread, dite_eq_left e, p.unique e.choose_spec h]

lemma spread_out (b : α) (C : J → α) {i : Spot n} (h : ∀ j, pos i ∉ p.part j) :
    p.spread b C i = b :=
  dite_eq_right (not_exists.mpr h)

lemma spread_all {b : α} {C : J → α} {Q : α → Prop}
    (hb : Q b) (hc : ∀ j, Q (C j)) (i : Spot n) :
    Q (p.spread b C i) := by
  unfold spread
  split
  · exact hc _
  · exact hb

def round (n : ℕ) (j : J) : ℝ := extent n (p.l j) (p.r j)

variable [Fintype J]

lemma sum_spread (n : ℕ) {b : α} (C : J → α) (g : α → ℝ) (hg : g b = 0) :
    (∑ i : Spot n, step n * g (p.spread b C i)) =
      ∑ j, p.round n j * g (C j) := by
  unfold round extent
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ∃ j, pos i ∈ p.part j
  · obtain ⟨j, hj⟩ := h
    unfold part at hj
    rw [p.spread_mem b C hj, Finset.sum_eq_single_of_mem j (Finset.mem_univ _), ite_eq_left hj]
    intro k _ hk
    rw [ite_eq_right, zero_mul]
    exact fun e => hk (p.unique e hj)
  · rw [p.spread_out b C (not_exists.mp h), hg, mul_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right, zero_mul]
    exact fun e => h ⟨j, e⟩

def discrepancy (n : ℕ) : ℝ :=
  ∑ j, |p.round n j - p.width j|

lemma discrepancy_tendsto : Tendsto p.discrepancy atTop (𝓝 0) := by
  have h (j) : Tendsto (fun n => |p.round n j - p.width j|) atTop (𝓝 0) := by
    simpa only [round, width, sub_self, abs_zero] using
      ((extent_tendsto (p.l j) (p.r j)).sub_const (p.width j)).abs
  unfold discrepancy
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ => h j

end Portions

/-- Grouping parameter in the soft-hard comparison. -/
def chunks (n : ℕ) : ℕ := (n+1)^2

lemma chunks_pos (n : ℕ) : 0 < chunks n := by unfold chunks; positivity

/-- Error at mesh level, per unit opposite rank, excluding rounding discrepancy. -/
def fuzz (t : ℝ) (n : ℕ) : ℝ :=
  SoftHard.error (chunks n) t (step n) 1 1 (2*(n+1 : ℝ))

lemma error_eq (t r : ℝ) (n : ℕ) :
    SoftHard.error (chunks n) t (step n) r r (2*(n+1 : ℝ)) = fuzz t n * r := by
  unfold fuzz SoftHard.error
  ring

lemma fuzz_tendsto (t : ℝ) : Tendsto (fuzz t) atTop (𝓝 0) := by
  have h := tendsto_radius.inv_tendsto_atTop
  have g := ((((h.pow 3).const_mul (2*(2+max t 0))).add (h.const_mul 2)).add (h.pow 2))
  norm_num only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero] at g
  apply g.congr
  intro n
  unfold fuzz SoftHard.error chunks step
  push_cast
  simp only [Pi.inv_apply]
  field_simp
  ring

namespace Portions
variable {J : Type} [Fintype J] (p : Portions J)

/-- Total error per unit opposite rank. -/
def err (t : ℝ) (n : ℕ) : ℝ := fuzz t n + p.discrepancy n

lemma err_tendsto (t : ℝ) : Tendsto (p.err t) atTop (𝓝 0) := by
  unfold err
  simpa using (fuzz_tendsto t).add p.discrepancy_tendsto

end Portions
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
