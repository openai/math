module

public import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Schedule
import OAI.Analysis.Fourier.WeightedSobolev.PhysicalSpace
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace SingularTimeDensity

open LerayHopf
open Filter Finset _root_.MeasureTheory
open scoped FastVector FastLp FastSob Topology Real

@[expose] public section

/-- Growth factor at a frequency cut, 2^(k/2). -/
def gain (k : ℕ) := Real.sqrt ((2 : ℝ) ^ k)

/-- Low-high fee at cut `k`. A single decomposition:
an H¹ low part and an L² residual, both costing ≤ fee in
scale-adjusted norm. No solenoidality imposed on either part. -/
def Bill (g : H0) (k : ℕ) (fee : ℝ) : Prop :=
  ∃ l : H1, ‖l‖ ≤ gain k * fee ∧ gain k * ‖g - toH0 l‖ ≤ fee

/-- Bounded average squared fee across cuts. -/
def Paid (g : H0) : Prop :=
  ∃ z : ℕ → ℝ, Average (fun k => z k ^ 2) ∧ ∀ k, Bill g k (z k)

/-- A block in a sparse sum. -/
def Block (u : H1) (k : ℕ) (fee : ℝ) : Prop :=
  ‖u‖ ≤ gain k * fee ∧ gain k * ‖toH0 u‖ ≤ fee

lemma gain_pos (k) : 0 < gain k := by
  unfold gain
  positivity

lemma Average.smul_sq {u : ℕ → ℝ} (hu : Average fun k => u k ^ 2) (c : ℝ) :
    Average (fun k => (c * u k) ^ 2) := by
  obtain ⟨M, hM⟩ := hu
  refine ⟨c ^ 2 * M, fun k => ?_⟩
  simp_rw [mul_pow, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM k) (sq_nonneg c)

end

/-- Read an absolutely convergent series in H0 by `tsum` a.e., in
physical space or frequency space. -/
public lemma series_ae {u : ℕ → H0} (s : Summable fun i => ‖u i‖) (L : H0 →L[ℝ] SpatialL2 R3)
    {v : ℕ → R3 → R3} (hv : ∀ i, L (u i) =ᵐ[volume] v i) :
    L (∑' i, u i) =ᵐ[volume] fun x => ∑' i, v i x := by
  rw [L.map_tsum s.of_norm]
  refine (Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr ?_)).trans
    ((ae_all_iff.mpr hv).mono fun x h => tsum_congr h)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => L.le_opNorm _) (s.mul_left _)

/-! ## Prefix averages against summable decreasing weights -/

lemma Average.summable_weighted {x : ℕ → ℝ} (hav : Average x) (hx : ∀ n, 0 ≤ x n)
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (ha : Antitone w) (hs : Summable w) :
    Summable fun n => w n * x n := by
  obtain ⟨C, h⟩ := hav
  have hC : 0 ≤ C := by simpa using (sum_nonneg (fun i _ => hx i)).trans (h 1)
  apply summable_of_sum_range_le (fun n => mul_nonneg (hw n) (hx n))
  intro n
  apply le_trans _ ((hs.mul_right C).sum_le_tsum (range n) (fun k _ => mul_nonneg (hw k) hC))
  have h' (m) : ∑ i ∈ range m, x i ≤ ∑ _i ∈ range m, C := by
    simpa [mul_comm C] using h m
  refine (sum_range_by_parts w x n).trans_le (le_trans ?_ (sum_range_by_parts w (fun _ => C) n).ge)
  refine sub_le_sub (mul_le_mul_of_nonneg_left (h' _) (hw _)) ?_
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonpos_left (h' _) (sub_nonpos.mpr (ha (Nat.le_succ i)))

lemma Average.summable_geom {x : ℕ → ℝ} (hav : Average x) (hx : ∀ n, 0 ≤ x n)
    {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) : Summable (fun k => r ^ k * x k) :=
  hav.summable_weighted hx (fun _ => pow_nonneg hr _)
    (fun _ _ => pow_le_pow_of_le_one hr hlt.le)
    (summable_geometric_of_lt_one hr hlt)

/-!
## Summation of low-high bills

A block fee decays geometrically in cut distance. For a sum of blocks,
the worst such discounted fee (with half the exponent of decay)
suffices, up to a uniform factor (paying the sum). This envelope
still has bounded prefix square averages: to bound it at cut n
keep the whole sum of squares for i < 2n, noting that for i ≥ 2n
the discounted fees are uniformly bounded.

In the mismatch estimate the gaps even absorb the ratios of viscosities
since they pay for the band indices.
-/

namespace Sparse

def s := (Real.sqrt (Real.sqrt 2))⁻¹

lemma s_nonneg : 0 ≤ s := by unfold s; positivity
lemma s_small : s < 1 :=
  inv_lt_one_of_one_lt₀ (by norm_num [Real.lt_sqrt])

lemma s_sq : s ^ 2 = (Real.sqrt 2)⁻¹ := by
  rw [s, inv_pow, Real.sq_sqrt (by positivity)]

def kernel (d : ℤ) := s ^ d.natAbs
/-- Square root of the cut fee multiplier. -/
def w (n k : ℕ) := kernel ((k : ℤ) - n)
def mass := ∑' d, kernel d

lemma w_nonneg (n k) : 0 ≤ w n k := pow_nonneg s_nonneg _
lemma mass_nn : 0 ≤ mass := tsum_nonneg fun _ => pow_nonneg s_nonneg _

lemma square (n k) : w n k ^ 2 ≤ w n k :=
  (pow_two _).trans_le (mul_le_of_le_one_right (w_nonneg n k) (pow_le_one₀ s_nonneg s_small.le))

lemma w_symm (n k) : w n k = w k n := by
  rw [w, w, kernel, kernel, ← Int.natAbs_neg, neg_sub]

variable {ι : Type}

lemma row {k : ι → ℕ} (hk : Function.Injective k) (n) (t : Finset ι) :
    ∑ i ∈ t, w n (k i) ≤ mass := by
  have h : Summable kernel := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [kernel] using summable_geometric_of_lt_one s_nonneg s_small
  have e : Function.Injective (fun i => ((k i : ℤ) - n)) :=
    fun _ _ g => hk (by simpa using g)
  exact (sum_image (f := kernel) e.injOn).symm.trans_le
    (h.sum_le_tsum _ (fun _ _ => pow_nonneg s_nonneg _))

lemma scaling {n k} (h : n ≤ k) : gain k * w n k ^ 2 = gain n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  have pw (j : ℕ) : gain j = Real.sqrt 2 ^ j := by
    rw [gain, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by norm_num)]
  simp only [w, kernel, Int.natCast_add, add_sub_cancel_left, Int.natAbs_natCast, pw]
  rw [pow_add, pow_right_comm s, s_sq, inv_pow, mul_inv_cancel_right₀ (by positivity)]

/-- A block pays a geometrically discounted fee at every other cut. -/
lemma passes {u k a} (h : Block u k a) (n) : Bill (toH0 u) n (w n k ^ 2 * a) := by
  have g : 0 ≤ a := le_trans (mul_nonneg (gain_pos _).le (norm_nonneg _)) h.2
  rcases le_total n k with nk | kn
  · refine ⟨0, by rw [norm_zero]; exact mul_nonneg (gain_pos _).le (by positivity), ?_⟩
    rw [show toH0 (0 : H1) = 0 from map_zero _, sub_zero, ← scaling nk,
      mul_comm (gain k), mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)
  · refine ⟨u, ?_, by rw [sub_self, norm_zero, mul_zero]; positivity⟩
    rw [w_symm, ← mul_assoc, scaling kn]
    exact h.1

lemma add_bill {g : ι → H0} {c : ι → ℝ} {n}
    (hc : Summable c) (h : ∀ i, Bill (g i) n (c i)) :
    Summable (fun i => ‖g i‖) ∧ Bill (∑' i, g i) n (∑' i, c i) := by
  choose l hl hr using h
  have ls := (hc.mul_left (gain n)).of_norm_bounded hl
  have d (i) := (le_div_iff₀' (gain_pos n)).mpr (hr i)
  have ds : HasSum (fun i => toH0 (l i)) (toH0 (∑' i, l i)) :=
    (HartleySpace.toWeight _).hasSum ls.hasSum
  have gs : Summable (fun i => ‖g i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (norm_le_norm_sub_add _ _).trans
      (add_le_add (d i)
        ((HartleySpace.norm_toWeight_le (Weight.polynomial_mono (by decide)) _).trans (hl i))))
      ((hc.div_const _).add (hc.mul_left _))
  refine ⟨gs, (∑' i, l i), ?_, ?_⟩
  · exact tsum_of_norm_bounded (hc.hasSum.mul_left _) hl
  · exact (le_div_iff₀' (gain_pos n)).mp
      ((gs.of_norm.hasSum.sub ds).norm_le_of_bounded (hc.hasSum.div_const _) d)

lemma mono {g n a b} (h : Bill g n a) (l : a ≤ b) : Bill g n b :=
  h.imp fun _ h =>
    ⟨h.1.trans (mul_le_mul_of_nonneg_left l (gain_pos _).le), h.2.trans l⟩

/-- The largest discounted block price (half exponent) controls the bill. -/
lemma combine {u : ι → H1} {k : ι → ℕ} {a : ι → ℝ} {n z}
    (hk : Function.Injective k) (hu : ∀ i, Block (u i) (k i) (a i))
    (hz : 0 ≤ z) (hz' : ∀ i, w n (k i) * a i ≤ z) :
    Summable (fun i => ‖toH0 (u i)‖) ∧ Bill (∑' i, toH0 (u i)) n (mass * z) := by
  have hs := summable_of_sum_le (fun _ => w_nonneg ..) (row hk n)
  obtain ⟨h, b⟩ := add_bill (hs.mul_right z) (fun i => mono (passes (hu i) n)
    (by rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left (hz' i) (w_nonneg ..)))
  rw [tsum_mul_right] at b
  exact ⟨h, mono b (mul_le_mul_of_nonneg_right (hs.tsum_le_of_sum_le (row hk n)) hz)⟩

section Average

variable {a : ℕ → ℝ} {k : ℕ → ℕ}

/-- Second moment (on each prefix) of an envelope of discounted prices. -/
lemma moment (hk : StrictMono k) (ha : Average fun i => a i ^ 2) :
    ∃ z : ℕ → ℝ, Average (fun n => z n ^ 2) ∧ (∀ n, 0 ≤ z n) ∧
      ∀ n i, w n (k i) * a i ≤ z n := by
  let v n i := w n (k i) * a i
  -- tail i ≥ 2n
  have hs := ha.summable_geom (fun _ => sq_nonneg _) s_nonneg s_small
  obtain ⟨T, hT⟩ := hs.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  have tail n i (hi : 2 * n ≤ i) : v n i ^ 2 ≤ T := by
    have hi' : i ≤ k i := hk.id_le i
    unfold v w kernel
    rw [mul_pow, ← pow_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one s_nonneg s_small.le (by omega)) (sq_nonneg _))
      (hT (Set.mem_range_self i))
  have T0 : 0 ≤ T := (sq_nonneg _).trans (tail 0 0 le_rfl)
  -- add column charges from the first 2n blocks
  obtain ⟨B, hB⟩ := ha
  have column (i N) : ∑ n ∈ range N, v n i ^ 2 ≤ mass * a i ^ 2 := by
    simp_rw [v, mul_pow, ← sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((sum_le_sum (fun n _ => (square n (k i)).trans_eq (w_symm ..))).trans
        (row Function.injective_id _ _)) (sq_nonneg _)
  refine ⟨fun n => Real.sqrt (T + ∑ i ∈ range (2 * n), v n i ^ 2),
    ⟨T + mass * (B * 2), ?_⟩, fun n => Real.sqrt_nonneg _, ?_⟩
  · intro N
    calc
      _ ≤ ∑ n ∈ range N, (T + ∑ i ∈ range (2 * N), v n i ^ 2) := by
        refine sum_le_sum fun n hn => ?_
        rw [Real.sq_sqrt (by positivity)]
        gcongr
        exact (mem_range.mp hn).le
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm,
          add_mul, mul_comm _ T, mul_assoc, mul_assoc]
        refine add_le_add le_rfl ((sum_le_sum (fun i _ => column i N)).trans ?_)
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by simpa using hB (2 * N)) mass_nn
  · intro n i
    apply Real.le_sqrt_of_sq_le
    rcases lt_or_ge i (2 * n) with hi | hi
    · exact (single_le_sum (f := fun j => v n j ^ 2) (fun _ _ => sq_nonneg _)
        (mem_range.mpr hi)).trans (le_add_of_nonneg_left T0)
    · exact (tail n i hi).trans (le_add_of_nonneg_right (by positivity))

/-- Any sum of blocks with distinct increasing scales, bounded
prefix mean square block price, converges (in H0) and is Paid. -/
public lemma paid_sum {u : ℕ → H1} (hk : StrictMono k) (ha : Average fun i => a i ^ 2)
    (hu : ∀ i, Block (u i) (k i) (a i)) :
    Summable (fun i => ‖toH0 (u i)‖) ∧ Paid (∑' i, toH0 (u i)) := by
  obtain ⟨z, h, hz, hz'⟩ := moment hk ha
  have h' n := combine hk.injective hu (hz n) (hz' n)
  exact ⟨(h' 0).1, _, h.smul_sq mass, fun n => (h' n).2⟩

end Average

/-- Half the discount exponent absorbs viscosity ratios for a mismatch. -/
lemma absorb {r : Schedule} {M : ℕ} (h : r.Valid M) {i j : ℕ} (ne : i ≠ j) :
    w (r.k j) (r.k i) * r.a i ≤ (2 ^ M)⁻¹ * r.a j := by
  let d := (r.p i).natAbs + (r.p j).natAbs + M + 1
  have e : 4 * d ≤ ((r.k i : ℤ) - r.k j).natAbs := by
    unfold d
    rcases lt_or_gt_of_ne ne with l | l <;> have := h.gaps l <;> omega
  have p : w (r.k j) (r.k i) ≤ (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    refine (pow_le_pow_of_le_one s_nonneg s_small.le e).trans_eq ?_
    rw [pow_mul, show 4 = 2 * 2 from rfl, pow_mul, s_sq, inv_pow,
      Real.sq_sqrt (by norm_num), inv_pow]
  calc
    _ ≤ (2 : ℝ) ^ (-(d : ℤ)) * 2 ^ (r.p i + 1) := mul_le_mul p (h.band i).2.le
      (band_pos (h.band i)).le (by positivity)
    _ ≤ (2 ^ M)⁻¹ * 2 ^ (r.p j) := by
      rw [← zpow_natCast _ M, ← zpow_neg, ← zpow_add₀ (by norm_num),
        ← zpow_add₀ (by norm_num)]
      exact zpow_right_mono₀ (by norm_num) (by unfold d; omega)
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.band j).1 (by positivity)

/-- Mismatched terms are arbitrarily cheap at a schedule cut. -/
public theorem mismatch {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ m, ∀ M ≥ m, ∀ s : Schedule, s.Valid M → ∀ u : ℕ → H1,
      (∀ j, Block (u j) (s.k j) (C * s.a j)) →
      ∀ j, Bill ((∑' i, toH0 (u i)) - toH0 (u j)) (s.k j) (ε * s.a j) := by
  have lim : Tendsto (fun m : ℕ => mass * C * (2 ^ m)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop.const_mul (mass * C)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (lim.eventually (ge_mem_nhds he))
  refine ⟨m, fun M hM r h u hu j => ?_⟩
  have hs := (paid_sum h.mono (h.charge.smul_sq C) hu).1
  rw [← hs.of_norm.sum_add_tsum_compl (s := {j}), sum_singleton, add_sub_cancel_left]
  have nn := (band_pos (h.band j)).le
  refine mono (combine (h.mono.injective.comp Subtype.val_injective) (fun i => hu i)
    (show 0 ≤ C * ((2 ^ M)⁻¹ * r.a j) by positivity) ?_).2 ?_
  · intro i
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (absorb h (by simpa using i.property)) hC.le
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hm M hM) nn

end Sparse

/-! ## The spectral characterization

### X and the prefix criterion -/

namespace Spectrum

def test (q : ℝ) (N k : ℕ) : ℝ := q * N / (((N + k) * (N + k + 1) : ℕ) : ℝ)

section
variable {q : ℝ} {N : ℕ} (hq : 0 < q) (hp : 0 < N)
include hq hp

lemma test_pos (k) : 0 < test q N k := by unfold test; positivity

lemma test_sum (m) : ∑ k ∈ range m, test q N k ≤ q := by
  let f (k : ℕ) : ℝ := q * N / ((N : ℝ) + k)
  have e (k) : test q N k = f k - f (k + 1) := by
    unfold test f
    push_cast
    rw [← add_assoc, div_sub_div _ _ (by positivity) (by positivity),
      mul_comm (_ + _) (q * _), ← mul_sub, add_sub_cancel_left, mul_one]
  simp_rw [e]
  rw [sum_range_sub']
  refine (sub_le_self _ (by unfold f; positivity)).trans_eq ?_
  simp [f, hp.ne']

lemma test_le {k D : ℕ} (h : (N + k) * (N + k + 1) ≤ D) : q * N / D ≤ test q N k :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr h)

lemma test_anti : Antitone (test q N) :=
  fun _ _ h => test_le hq hp (Nat.mul_le_mul (by omega) (by omega))

lemma test_double (k) : 4⁻¹ * test q N k ≤ test q N (2 * k) := by
  rw [test, inv_mul_eq_div, div_div, ← Nat.cast_ofNat (n := 4), ← Nat.cast_mul]
  apply test_le hq hp
  rw [show 4 = 2 * 2 from rfl, mul_mul_mul_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

lemma test_low {k} (hk : k < N) : q / (9 * N) ≤ test q N (2 * k) := by
  rw [← mul_div_mul_right q _ (show (N : ℝ) ≠ 0 by positivity),
    ← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul]
  apply test_le hq hp
  rw [show 9 = 3 * 3 from rfl, mul_assoc, mul_mul_mul_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

end

/-- Drop the normalization at zero. -/
lemma inX_weight {g} (hg : InX g) {w : ℕ → ℝ} (wp : ∀ n, 0 < w n) (wa : Antitone w)
    (wd : ∀ k, 4⁻¹ * w k ≤ w (2 * k)) (ws : Summable w) :
    Summable fun k => w (2 * k) * size g k ^ 2 := by
  have wp' := inv_pos.mpr (wp 0)
  have h : Admissible fun k => (w 0)⁻¹ * w k := by
    refine ⟨fun k => mul_pos wp' (wp k), inv_mul_cancel₀ (wp 0).ne', fun _ _ he =>
      mul_le_mul_of_nonneg_left (wa he) wp'.le, 4⁻¹, by norm_num, fun k => ?_⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (wd k) wp'.le
  exact ((hg _ h (ws.mul_left _)).mul_left (w 0)).congr fun k => by
    rw [mul_assoc, mul_inv_cancel_left₀ (wp 0).ne']

/-- Fuse countably many bad prefixes into a single summable admissible test. -/
lemma inX_average {g} (hg : InX g) : Average fun k => size g k ^ 2 := by
  let q (j : ℕ) : ℝ := 2⁻¹ ^ j
  have qp (j) : 0 < q j := by unfold q; positivity
  have qs : Summable q := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  by_contra he
  unfold Average at he
  push Not at he
  choose N hN using fun j : ℕ => he (j * 9 / q j)
  have np (j) : 0 < N j := Nat.pos_of_ne_zero fun h => by simpa [h] using hN j
  let a k j := test (q j) (N j) k
  have ap k j : 0 < a k j := test_pos (qp j) (np j) k
  have total : Summable fun p : ℕ × ℕ => a p.2 p.1 := by
    have st j := summable_of_sum_range_le (fun k => (ap k j).le) (test_sum (qp j) (np j))
    rw [summable_prod_of_nonneg (fun p => (ap p.2 p.1).le)]
    refine ⟨st, ?_⟩
    refine Summable.of_nonneg_of_le (fun j => tsum_nonneg fun k => (ap k j).le) ?_ qs
    intro j
    exact (st j).tsum_le_of_sum_range_le (test_sum (qp j) (np j))
  let w k := ∑' j, a k j
  have ak k : Summable (a k) := total.prod_symm.prod_factor k
  have wp k : 0 < w k := (ak k).tsum_pos (fun j => (ap k j).le) 0 (ap k 0)
  have hs : Summable fun k => w (2 * k) * size g k ^ 2 := by
    refine inX_weight hg wp ?_ ?_ total.prod_symm.prod
    · exact fun i j h => Summable.tsum_le_tsum (fun l =>
        test_anti (qp l) (np l) h) (ak j) (ak i)
    · intro k
      unfold w
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum ?_ ((ak k).mul_left _) (ak _)
      exact fun j => test_double (qp j) (np j) k
  -- Already the j-th component of the weight contributes > j at Nⱼ.
  obtain ⟨j, hj⟩ := exists_nat_gt (∑' k, w (2 * k) * size g k ^ 2)
  have qj := qp j
  have nj := np j
  apply not_le.mpr hj
  apply le_trans _ (hs.sum_le_tsum (range (N j)) (fun k _ =>
    mul_nonneg (wp _).le (sq_nonneg _)))
  calc
    _ = q j / (9 * N j) * (j * 9 / q j * N j) := by field_simp
    _ ≤ q j / (9 * N j) * ∑ k ∈ range (N j), size g k ^ 2 :=
      mul_le_mul_of_nonneg_left (hN j).le (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc
        _ ≤ a (2 * k) j := test_low qj nj (mem_range.mp hk)
        _ ≤ _ := (ak _).le_tsum _ (fun i _ => (ap _ i).le)

lemma average_inX {g} (h : Average (fun k => size g k ^ 2)) : InX g := by
  intro w hw hs
  have hm : StrictMono (fun k : ℕ => 2 * k) := by intro i j; dsimp; omega
  exact h.summable_weighted (fun _ => sq_nonneg _) (fun k => (hw.pos _).le)
    (hw.anti.comp_monotone hm.monotone) (hs.comp_injective hm.injective)

/-! ### The partition into frequency shells -/

def ball (k : ℕ) := {ξ : R3 | 2 * π * ‖ξ‖ ≤ 2 ^ k}

lemma shell_eq : shell = disjointed ball := by
  have hm : Monotone ball := fun _ _ h _ hx =>
    le_trans hx (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h)
  funext k
  cases k with
  | zero => simp [shell, ball]
  | succ k =>
    refine Eq.trans ?_ (hm.disjointed_succ (i := k) (not_isMax _)).symm
    ext
    simp [shell, ball, and_comm]

lemma cover : ⋃ k, shell k = Set.univ := by
  rw [shell_eq, iUnion_disjointed]
  exact Set.eq_univ_of_forall fun ξ => Set.mem_iUnion.mpr
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop (2 * π * ‖ξ‖))).exists)

lemma ms (k) : MeasurableSet (shell k) := by
  rw [shell_eq]
  refine MeasurableSet.disjointed (fun _ => measurableSet_le ?_ measurable_const) k
  exact measurable_const.mul (measurable_id.norm)

variable {ξ : R3} {k : ℕ}

lemma lower (h : ξ ∈ shell k) : 2 ^ k ≤ 2 * Weight.polynomial 1 ξ := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (Weight.one_le ..)
  | succ k =>
    rw [pow_succ', Weight.polynomial_apply, pow_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact h.1.le.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left one_pos.le))

lemma upper_sq (h : ξ ∈ shell k) : 1 + (2 * π * ‖ξ‖) ^ 2 ≤ (2 * 2 ^ k) ^ 2 := by
  rw [shell_eq] at h
  have r : 2 * π * ‖ξ‖ ≤ 2 ^ k := disjointed_le ball k h
  rw [mul_pow]
  linarith [one_le_pow₀ (one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)) (n := 2),
    pow_le_pow_left₀ (by positivity) r 2]

lemma upper (h : ξ ∈ shell k) : Weight.polynomial 1 ξ ≤ 2 * 2 ^ k := by
  rw [Weight.polynomial_apply, pow_one]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, upper_sq h⟩

/-! ### Shell projections as blocks, and their prices -/

section Projections

def proj (j : ℕ) : H0 →L[ℝ] H1 :=
  HartleySpace.scalar _ ((shell j).indicator fun _ => 1)

def cut (j : ℕ) : H0 →L[ℝ] H0 :=
  (HartleySpace.toWeight _).comp (proj j)

lemma proj_hart (j) {g : H0} {φ} (h : g.HasHartleyTransform φ) :
    (proj j g).HasHartleyTransform ((shell j).indicator φ) := by
  refine (h.scalar (aestronglyMeasurable_const.indicator (ms j))
    (C := 2 * 2 ^ j) (Eventually.of_forall fun ξ => ?_)).congr fun ξ => ?_
  · by_cases hm : ξ ∈ shell j
    · simpa [hm] using upper hm
    · simp [hm]
  · by_cases hm : ξ ∈ shell j <;> simp [hm]

lemma cut_hart (j) {g : H0} {φ} (h : g.HasHartleyTransform φ) :
    (cut j g).HasHartleyTransform ((shell j).indicator φ) :=
  (proj_hart j h).toWeight (Weight.polynomial_mono (by decide))

lemma resolution {g} (hs : Summable fun k => ‖cut k g‖) :
    ∑' k, cut k g = g := by
  have hd : Pairwise (Function.onFun Disjoint shell) := by
    rw [shell_eq]
    exact disjoint_disjointed _
  apply HartleySpace.hartleyTransform_injective
  refine Lp.ext ((series_ae hs _ (fun k => (cut_hart k g.hasHart).ae)).trans
    (.of_forall fun ξ => ?_))
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (show ξ ∈ ⋃ k, shell k by rw [cover]; trivial)
  beta_reduce
  rw [tsum_eq_single k, Set.indicator_of_mem hk]
  exact fun i h => Set.indicator_of_notMem (Set.disjoint_right.mp (hd h) hk) _

lemma size_eq (g) (k) : size g k = gain k * ‖cut k g‖ := by
  have e : ‖cut k g‖ ^ 2 = ∫ ξ in shell k, ‖g.hartleyTransform ξ‖ ^ 2 := by
    have h := cut_hart k g.hasHart
    rw [← real_inner_self_eq_norm_sq, h.inner h, ← integral_indicator (ms k)]
    exact integral_congr_ae (.of_forall fun ξ => by
      by_cases hm : ξ ∈ shell k <;> simp [hm])
  rw [size, ← e, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), gain]

lemma norm_shell_le {u v : Weight} {f : HartleySpace u R3} {g : HartleySpace v R3} {φ}
    (hf : f.HasHartleyTransform φ) (hg : g.HasHartleyTransform ((shell k).indicator φ))
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ ξ ∈ shell k, v ξ ≤ C * u ξ) : ‖g‖ ≤ C * ‖f‖ := by
  refine hg.norm_le hf fun ξ => ?_
  by_cases hm : ξ ∈ shell k
  · rw [Set.indicator_of_mem hm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h ξ hm) (norm_nonneg _)
  · rw [Set.indicator_of_notMem hm, norm_zero, mul_zero]
    exact mul_nonneg hc (mul_nonneg (Weight.pos ..).le (norm_nonneg _))

lemma proj_block (g) (k) : Block (proj k g) k (2 * size g k) := by
  rw [size_eq]
  refine ⟨?_, le_mul_of_one_le_left (mul_nonneg (gain_pos k).le (norm_nonneg (cut k g)))
    (by norm_num)⟩
  rw [mul_left_comm, ← mul_assoc (gain k), gain, Real.mul_self_sqrt (by positivity),
    ← mul_assoc]
  refine norm_shell_le (k := k) (cut_hart k g.hasHart) ?_ (by positivity) ?_
  · rw [Set.indicator_indicator, Set.inter_self]
    exact proj_hart k g.hasHart
  · exact fun ξ h => by simpa using upper h

public lemma paid {g} (hg : InX g) : Paid g := by
  obtain ⟨hs, h⟩ := Sparse.paid_sum strictMono_id ((inX_average hg).smul_sq 2) (proj_block g)
  exact resolution hs ▸ h

lemma cut_norm (g) (k) : ‖cut k g‖ ≤ ‖g‖ := by
  rw [← one_mul ‖g‖]
  exact norm_shell_le g.hasHart (cut_hart k g.hasHart) zero_le_one (by simp)

lemma cut_down (l : H1) (k) : 2 ^ k * ‖cut k (toH0 l)‖ ≤ 2 * ‖l‖ := by
  rw [← le_div_iff₀' (by positivity), mul_div_right_comm]
  refine norm_shell_le l.hasHart (cut_hart k
    (l.hasHart.toWeight (Weight.polynomial_mono (by decide)))) (by positivity) ?_
  intro ξ h
  rw [Weight.polynomial_zero_apply, div_mul_eq_mul_div, le_div_iff₀' (by positivity), mul_one]
  exact lower h

lemma size_bound {g k fee} (h : Bill g k fee) : size g k ≤ 3 * fee := by
  obtain ⟨l, hl, hr⟩ := h
  have low : gain k * ‖cut k (toH0 l)‖ ≤ 2 * fee := by
    apply le_of_mul_le_mul_left _ (gain_pos k)
    rw [mul_left_comm _ 2, ← mul_assoc (gain k), gain, Real.mul_self_sqrt (by positivity)]
    exact (cut_down l k).trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  rw [size_eq, ← sub_add_cancel g (toH0 l), map_add, show 3 * fee = fee + 2 * fee by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (gain_pos k).le)
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left (cut_norm ..) (gain_pos k).le).trans hr) low

public lemma paid_inX {g} (hp : Paid g) : InX g := by
  obtain ⟨z, ha, hb⟩ := hp
  obtain ⟨C, hC⟩ := ha.smul_sq 3
  exact average_inX ⟨C, fun n => (sum_le_sum (fun k _ =>
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (size_bound (hb k)) 2)).trans (hC n)⟩

end Projections

/-! ### Sobolev regularity below index 1/2 -/

lemma envelope {s : ℝ} (hs : s < 1 / 2) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 2 ∧ ∀ k ξ, ξ ∈ shell k →
      (1 + (2 * π * ‖ξ‖) ^ 2) ^ s ≤ b ^ (k + 1) := by
  let t := max 0 s
  have ht : t < 1 / 2 := max_lt (by norm_num) hs
  refine ⟨(2 ^ 2) ^ t, by positivity, ?_, fun k ξ h => ?_⟩
  · refine (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ht).trans_eq ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  · calc
      _ ≤ (1 + (2 * π * ‖ξ‖) ^ 2) ^ t :=
        Real.rpow_le_rpow_of_exponent_le (by simp [sq_nonneg]) (le_max_right ..)
      _ ≤ ((2 * (2 : ℝ) ^ k) ^ 2) ^ t :=
        Real.rpow_le_rpow (by positivity) (upper_sq h) (le_max_left ..)
      _ = _ := by
        rw [← pow_succ', pow_right_comm, Real.rpow_pow_comm (by norm_num)]

public lemma regular {g} (hg : InX g) : BelowHalf g := by
  intro s hs
  obtain ⟨b, hb, hb2, h⟩ := envelope hs
  let mass (ξ : R3) := ‖g.hartleyTransform ξ‖ ^ 2
  have hm : Integrable mass := (Lp.memLp g.hartleyTransform).norm.integrable_sq
  let f ξ := (1 + (2 * π * ‖ξ‖) ^ 2) ^ s * mass ξ
  have hf : AEStronglyMeasurable f volume := by
    have c : Continuous fun ξ : R3 => (1 + (2 * π * ‖ξ‖) ^ 2) ^ s := by
      exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
    exact c.aestronglyMeasurable.mul hm.aestronglyMeasurable
  have major k : ∀ᵐ ξ ∂(volume.restrict (shell k)), ‖f ξ‖ ≤ b ^ (k + 1) * mass ξ := by
    filter_upwards [ae_restrict_mem (ms k)] with ξ hξ
    rw [Real.norm_of_nonneg (by unfold f mass; positivity)]
    exact mul_le_mul_of_nonneg_right (h _ ξ hξ) (sq_nonneg _)
  change Integrable f
  rw [← integrableOn_univ, ← cover]
  have hi k := (hm.restrict (s := shell k)).const_mul (b ^ (k + 1))
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun k => (hi k).mono' hf.restrict (major k)) ?_
  have ht := ((inX_average hg).summable_geom (fun _ => sq_nonneg _)
    (by positivity : 0 ≤ b / 2) ((div_lt_one (by norm_num)).mpr hb2)).mul_left b
  have nn : ∀ ξ, 0 ≤ ‖f ξ‖ := fun _ => norm_nonneg _
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg nn) (fun k => ?_) ht
  refine (integral_mono_of_nonneg (.of_forall nn) (hi k) (major k)).trans_eq ?_
  have hp : 0 ≤ 2 ^ k * ∫ ξ in shell k, mass ξ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  rw [integral_const_mul, size, Real.sq_sqrt hp, div_pow,
    ← mul_assoc _ (2 ^ k), div_mul_cancel₀ _ (by positivity), pow_succ', mul_assoc]

end Spectrum

end SingularTimeDensity

end

end OAI.MathematicalPhysics.NavierStokes
