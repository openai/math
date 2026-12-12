module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Box

/-!
# Arithmetic data for the catalyst

Chapter 11 (extraction in characteristic zero). Tables of boxes, budgets
and shared scalars, keeping exactly the properties needed for interpolation.
We use boxes cut out by log width (`WidthLE`) rather than basis coordinates.
For small relative enlargement, pigeonhole among many successive boxes;
a crude log-cardinality estimate suffices.
-/

open Filter Real

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- * `B`: amplifier copy count;
* `W`: allowed output values;
* `C`: shared interpolation scalars (enough points for all `B` copies);
* `Z`: catalyst box;
* `Z'`: enlarged box for the affine combinations.

`C` and `W` are also finite subsets in the same ring to simplify notation. -/
public structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * W.card < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'

public section
namespace Box

variable {R : Type*} [CommRing R] (b : Box R)

theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)

instance : Nonempty b.C := b.nonempty_C.to_subtype
instance : Nonempty b.W := b.nonempty_W.to_subtype
instance : Nonempty b.Z := b.nonempty_Z.to_subtype

/-- A catalyst plus the output times the shared scalar, in the enlarged alphabet. -/
@[expose] def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
instance : Nonempty b.Z' := by
  obtain ⟨z⟩ := (inferInstance : Nonempty b.Z)
  obtain ⟨c⟩ := (inferInstance : Nonempty b.C)
  obtain ⟨w⟩ := (inferInstance : Nonempty b.W)
  exact ⟨b.line z c w⟩

end Box

end

private lemma small_growth {n : ℕ} (f : ℕ → ℝ) (hn : 0 < n)
    {ε : ℝ} (h : f n ≤ f 0 + n * ε) : ∃ i < n, f (i + 1) ≤ f i + ε := by
  by_contra! h'
  have ht : ∑ _i ∈ Finset.range n, ε < ∑ i ∈ Finset.range n, (f (i + 1) - f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (by intro i hi; specialize h' i (Finset.mem_range.mp hi); linarith)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  linarith

variable {R : Type*} [CommRing R] [CharZero R]

/-- Small-loss catalyst boxes for a width window of size `O(m)`.

Only a crude log-cardinality bound is used. All resulting catalyst values in `Z`
have log width `O(m)` as well; this lets us separate them by reduction. -/
private theorem exists_box_aux
    (hgrowth : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ℝ, 0 ≤ h → ∃ S : Finset R,
      (∀ x, x ∈ S ↔ WidthLE x h) ∧ log S.card ≤ D * (h + 2))
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∃ b : Box R,
      (∀ x : R, WidthLE x (H * m) → x ∈ b.W) ∧ (∀ z ∈ b.Z, WidthLE z (K * m)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  classical
  obtain ⟨D, hD, hD'⟩ := hgrowth
  -- Constant A for the scalar range, K for all catalyst widths.
  let A := D * (H + 2) + 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := H + A + 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have big (x : ℝ) : ∀ᶠ m : ℕ in atTop, x ≤ m * ε := by
    filter_upwards
      [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (x / ε))]
      with m hm using (div_le_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop 1, big A, big (D * (K + 2))] with m hm ha hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  let B := m ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  have small (x : ℝ) (hx : x ≤ m * ε) : x * m ≤ B * ε := by
    dsimp [B]
    push_cast
    nlinarith
  have grows_small : log (B + 1) ≤ 2 * m := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    dsimp [B]
    push_cast
    nlinarith [add_one_le_exp (m : ℝ)]

  -- Output box and scalar range.
  obtain ⟨W, hW, hg⟩ := hD' (H * m) (by positivity)
  have hn : W.Nonempty := ⟨0, (hW 0).mpr WidthLE.zero⟩
  let C : Finset R := (Finset.Ioc 0 ((B + 1) * W.card)).image Nat.cast
  have hC : C.card = (B + 1) * W.card := by
    simp [C, Finset.card_image_of_injective _ Nat.cast_injective]
  have hC0 : 0 ∉ C := by simp [C]
  have hCpos : 0 < (C.card : ℝ) := by have := hn.card_pos; rw [hC]; positivity
  have hCwidth : log C.card ≤ A * m := by
    have := hn.card_pos
    rw [hC, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    refine (add_le_add grows_small hg).trans ?_
    dsimp [A]
    nlinarith

  -- A chain of boxes absorbing successively more translates.
  let s (i : ℕ) := H * m + A * m + log (i + 1)
  choose Z hZ hgZ using fun i => hD' (s i) (by
    dsimp [s]
    exact add_nonneg (by positivity) (log_nonneg (by simp)))
  have hnZ (i : ℕ) : (Z i).Nonempty := ⟨0, (hZ _ 0).mpr WidthLE.zero⟩
  have swidth (i : ℕ) (hi : i ≤ B) : s i ≤ K * m := by
    have := log_le_log (x := i + 1) (y := B + 1) (by positivity) (by gcongr)
    dsimp [s, K]
    linarith
  obtain ⟨i, hi, hz⟩ := small_growth (fun i => log (Z i).card) hB (ε := ε) (by
    have : 0 ≤ log (Z 0).card := log_nonneg (by exact_mod_cast (hnZ 0).card_pos)
    refine le_add_of_nonneg_of_le this ((hgZ B).trans (le_trans ?_ (small _ hk)))
    rw [mul_assoc]
    gcongr
    linarith [swidth B le_rfl])
  refine ⟨⟨B, W, C, Z i, Z (i + 1), hB, hn, hnZ i, hC0, ?_, ?_⟩, (fun x => (hW x).mpr),
    ?_, hCwidth.trans (small _ ha), hz⟩
  · rw [hC, add_mul]
    simpa using hn.card_pos
  · intro z c w
    apply (hZ _ _).mpr
    have hc : WidthLE (c : R) (A * m) := by
      obtain ⟨n, hn', hn⟩ := Finset.mem_image.mp c.2
      rw [← hn]
      apply WidthLE.natCast
      refine le_trans ?_ ((log_le_iff_le_exp hCpos).mp hCwidth)
      rw [hC]
      exact_mod_cast (Finset.mem_Ioc.mp hn').2
    apply ((hZ i z).mp z.2).add_of_le (hc.mul ((hW w).mp w.2))
    simp only [s, exp_add]
    rw [exp_log (by positivity), exp_log (by positivity)]
    push_cast
    exact le_of_eq (by ring)
  · intro z hz
    exact ((hZ i z).mp hz).mono (swidth i hi.le)

open NumberField

/-- For all large `m` there are boxes

* serving the **whole** output width window,
* with catalyst injective after reduction to the auxiliary prime field,
* with log cost of the shared interpolation index at most `ε` per copy,
* with the needed enlargement costing at most `ε` in log volume.

In particular there is no dependence of the threshold on labels,
number of lanes, prime or sensors. -/
public theorem exists_box (K : Type*) [Field K] [NumberField K]
    (H : ℝ) (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Box (𝓞 K),
      (∀ x : 𝓞 K, WidthLE x (H * m) → x ∈ b.W) ∧
      (∀ (p : ℕ), 0 < p → (m : ℝ) ^ 2 ≤ log p →
        ∀ φ : 𝓞 K →+* ZMod p, Function.Injective (fun z : b.Z => φ z)) ∧
      log b.C.card ≤ b.B * ε ∧ log b.Z'.card ≤ log b.Z.card + ε := by
  obtain ⟨C, _, hC⟩ := exists_box_aux (R := 𝓞 K) (by
    refine ⟨Module.finrank ℚ K, by positivity, ?_⟩
    intro h hh
    have hf : Set.Finite {x : 𝓞 K | WidthLE x h} := by
      exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (WidthBox K h)))
    refine ⟨hf.toFinset, by simp, ?_⟩
    let := hf.fintype
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
    refine (log_card_widthBox_le K hh).trans ?_
    gcongr
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]) H hH ε hε
  filter_upwards [hC, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Module.finrank ℚ K * (C + 1))), eventually_ge_atTop 1]
    with m hb hm h1
  obtain ⟨b, hW, hZ, h⟩ := hb
  refine ⟨b, hW, ?_, h⟩
  intro p hp hpm φ x y hxy
  refine Subtype.ext ((hZ x x.2).eq_of_map_eq (hZ y y.2) hp (lt_of_lt_of_le ?_ hpm) φ hxy)
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast h1
  have hlog : log 2 ≤ (m : ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  nlinarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
