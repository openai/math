module

public import OAI.Geometry.Langlands.EF.Obar
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Finite.Sigma

import OAI.Geometry.Langlands.EF.FS.FastSum
import Mathlib.Tactic.Positivity

/-!
# Rules for four-bar dyadic expansions

Height is additive in products; for sums we take a uniform bound
plus a bit bound on the number of summands.
-/

public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Obar

variable {ι κ : Type}

@[simp] lemma signed_zero : signed 0 = 0 := rfl
@[simp] lemma shift_zero : shift 0 = 0 := rfl
@[simp] lemma mass_zero : mass 0 = 0 := rfl

lemma signed_add (x y : Pair) : signed (x + y) = signed x + signed y := by
  simp only [signed, Prod.fst_add, Prod.snd_add]; omega

lemma shift_add (x y : Weight) : shift (x + y) = shift x + shift y := by
  simp only [shift, Prod.fst_add, Prod.snd_add, signed_add]; omega

lemma mass_add (x y : Weight) : mass (x + y) = mass x + mass y := by
  simp only [mass, Prod.fst_add, Prod.snd_add]; omega

lemma signed_finsum [Finite ι] (f : ι → Pair) :
    signed (∑ᶠ i, f i) = ∑ᶠ i, signed (f i) :=
  FS.map_sum (⟨⟨signed, signed_zero⟩, signed_add⟩ : Pair →+ ℤ) f

lemma shift_finsum [Finite ι] (f : ι → Weight) :
    shift (∑ᶠ i, f i) = ∑ᶠ i, shift (f i) :=
  FS.map_sum (⟨⟨shift, shift_zero⟩, shift_add⟩ : Weight →+ ℤ) f

lemma mass_finsum [Finite ι] (f : ι → Weight) :
    mass (∑ᶠ i, f i) = ∑ᶠ i, mass (f i) :=
  FS.map_sum (⟨⟨mass, mass_zero⟩, mass_add⟩ : Weight →+ ℕ) f

lemma integral_zero : integral 0 := ⟨0, Int.cast_zero.symm⟩

lemma integral_finsum [Finite ι] {f : ι → ℚ} (hf : ∀ i, integral (f i)) :
    integral (∑ᶠ i, f i) := by
  choose z hz using hf
  exact ⟨∑ᶠ i, z i, (finsum_congr hz).trans (FS.intCast_sum _).symm⟩

variable {h : ℕ} {w : ι → Weight} {x : ℤ} {s : ι → ℤ}

lemma Four.mono (hx : Four h w x s) {k : ℕ} (hk : h ≤ k) : Four k w x s where
  identity := hx.identity
  pos₁ := hx.pos₁
  pos₂ := hx.pos₂
  neg _ _ hf :=
    (hx.neg _ _ hf).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hk)
      ((abs_nonneg _).trans (hf 0)))
  l1 := hx.l1.trans (pow_le_pow_right₀ (by decide) hk)

lemma Four.zero (h : ℕ) (w : ι → Weight) : Four h w 0 (fun _ => 0) where
  identity := by simp
  pos₁ _ := by simpa using integral_zero
  pos₂ _ := by simpa using integral_zero
  neg f b hf := by
    have : 0 ≤ b := (abs_nonneg _).trans (hf 0)
    simpa using mul_nonneg (show (0 : ℚ) ≤ 2 ^ h by positivity) this
  l1 := by simp

lemma Four.bound [Finite ι] (hx : Four h w x s) (i : ι) : |(s i : ℚ)| ≤ 2 ^ h :=
  (FS.single_le_sum (fun j => abs_nonneg (s j : ℚ)) i).trans hx.l1

lemma Two.identity {w : ι → Pair} (hx : Two h w x s) :
    (x : ℚ) = ∑ᶠ i, 2 ^ signed (w i) * (s i : ℚ) := by
  simpa only [shift, signed_zero, add_zero] using Four.identity hx

lemma Two.pos {w : ι → Pair} (hx : Two h w x s) (f : ℕ → ℤ) :
    integral (∑ᶠ i, 2 ^ (-(↑(w i).2 : ℤ)) * (s i : ℚ) * (f (w i).1 : ℚ)) := by
  simpa only [signed_zero, add_zero] using hx.pos₁ f

lemma Two.mk [Finite ι] {w : ι → Pair}
    (hid : (x : ℚ) = ∑ᶠ i, 2 ^ signed (w i) * (s i : ℚ))
    (hp : ∀ f : ℕ → ℤ, integral
      (∑ᶠ i, 2 ^ (-(↑(w i).2 : ℤ)) * (s i : ℚ) * (f (w i).1 : ℚ)))
    (hb : (∑ᶠ i, |(s i : ℚ)|) ≤ 2 ^ h) :
    Two h w x s where
  identity := by simpa only [shift, signed_zero, add_zero]
  pos₁ f := by simpa only [signed_zero, add_zero] using hp f
  pos₂ f := integral_finsum fun i => ⟨s i * f (w i, 0), by simp⟩
  neg f b hf := by
    simp only [signed_zero, zpow_zero, one_mul]
    refine (FS.abs_sum_le _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hb ((abs_nonneg _).trans (hf 0)))
    rw [finsum_mul]
    apply FS.sum_le
    intro i
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)
  l1 := hb

lemma Four.singleton (ι : Type) [Unique ι] (hb : |(x : ℚ)| ≤ 2 ^ h) :
    Four h (fun _ : ι => 0) x (fun _ => x) := by
  show Two h (fun _ : ι => 0) x (fun _ => x)
  refine Two.mk ?_ (fun f => ⟨x * f 0, ?_⟩) ?_ <;>
    simp [finsum_unique, hb]

/-- Combine leaves with the same weight, or reindex. -/
lemma Four.coarsen [Finite ι] [Finite κ] [DecidableEq κ]
    {u : κ → Weight} {t : κ → ℤ} (hx : Four h w x s)
    (φ : ι → κ) (hw : ∀ i, s i ≠ 0 → u (φ i) = w i)
    (ht : ∀ j, t j = ∑ᶠ i, if φ i = j then s i else 0) :
    Four h u x t := by
  have transfer (a b : Weight → ℚ) :
      (∑ᶠ j, a (u j) * (t j : ℚ) * b (u j)) =
        ∑ᶠ i, a (w i) * (s i : ℚ) * b (w i) := by
    simp only [ht, FS.intCast_sum, mul_finsum, finsum_mul]
    rw [FS.sum_comm]
    apply finsum_congr
    intro i
    rw [finsum_eq_single _ (φ i) (by intro j h; simp [Ne.symm h])]
    by_cases h : s i = 0
    · simp [h]
    · rw [ite_eq_left rfl, hw i h]
  refine { identity := ?_, pos₁ := ?_, neg := ?_, pos₂ := ?_, l1 := ?_ }
  · rw [hx.identity]
    simpa only [mul_one] using (transfer (fun z => 2 ^ shift z) (fun _ => 1)).symm
  · intro f
    rw [transfer (fun z => 2 ^ (-(z.1.2 : ℤ) + signed z.2)) (fun z => f z.1.1)]
    exact hx.pos₁ _
  · intro f b hb
    rw [transfer (fun z => 2 ^ signed z.2) (fun z => f z.1)]
    exact hx.neg _ _ hb
  · intro f
    rw [transfer (fun z => 2 ^ (-(z.2.2 : ℤ))) (fun z => f (z.1, z.2.1))]
    exact hx.pos₂ _
  · simp only [ht, FS.intCast_sum]
    refine (FS.sum_le fun j => FS.abs_sum_le _).trans ?_
    rw [FS.sum_comm]
    apply le_trans _ hx.l1
    apply FS.sum_le
    intro i
    rw [finsum_eq_single _ (φ i) (by intro j h; simp [Ne.symm h]), ite_eq_left rfl]

lemma Four.equiv [Finite ι] [Finite κ] {u : κ → Weight} {t : κ → ℤ}
    (hx : Four h w x s) (e : κ ≃ ι)
    (hu : ∀ j, u j = w (e j)) (ht : ∀ j, t j = s (e j)) :
    Four h u x t := by
  classical
  apply hx.coarsen e.symm
  · intro i _
    rw [hu, e.apply_symm_apply]
  · intro j
    rw [ht]
    simpa only [Equiv.symm_apply_eq] using (FS.sum_delta s (e j)).symm

private lemma card_bound [Finite ι] {c : ℕ} (hc : Nat.card ι ≤ 2 ^ c)
    {f : ι → ℚ} {a : ℚ} (ha : 0 ≤ a) (hf : ∀ i, f i ≤ a) :
    ∑ᶠ i, f i ≤ 2 ^ c * a := by
  refine (FS.sum_le hf).trans ?_
  rw [FS.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

lemma Four.sigma {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    {w : ∀ i, κ i → Weight} {x : ι → ℤ} {s : ∀ i, κ i → ℤ}
    {c : ℕ} (hc : Nat.card ι ≤ 2 ^ c) (hx : ∀ i, Four h (w i) (x i) (s i)) :
    Four (c + h) (fun z : Sigma κ => w z.1 z.2) (∑ᶠ i, x i) (fun z => s z.1 z.2) where
  identity := by
    rw [FS.intCast_sum, FS.sum_sigma]
    exact finsum_congr fun i => (hx i).identity
  pos₁ f := by rw [FS.sum_sigma]; exact integral_finsum fun i => (hx i).pos₁ f
  pos₂ f := by rw [FS.sum_sigma]; exact integral_finsum fun i => (hx i).pos₂ f
  neg f b hf := by
    have : 0 ≤ b := (abs_nonneg _).trans (hf 0)
    rw [FS.sum_sigma, pow_add, mul_assoc]
    exact (FS.abs_sum_le _).trans (card_bound hc (by positivity) fun i => (hx i).neg f b hf)
  l1 := by
    rw [FS.sum_sigma, pow_add]
    exact card_bound hc (by positivity) fun i => (hx i).l1

lemma Four.sum [Finite ι] [Finite κ] {x : κ → ℤ} {s : κ → ι → ℤ}
    {c : ℕ} (hc : Nat.card κ ≤ 2 ^ c) (hx : ∀ j, Four h w (x j) (s j)) :
    Four (c + h) w (∑ᶠ j, x j) (fun i => ∑ᶠ j, s j i) := by
  classical
  apply (Four.sigma hc hx).coarsen (fun z => z.2) (fun _ _ => rfl)
  intro i
  rw [FS.sum_sigma]
  exact finsum_congr fun j => (FS.sum_delta _ _).symm

lemma Four.mul [Finite ι] [Finite κ]
    {k : ℕ} {u : κ → Weight} {y : ℤ} {t : κ → ℤ}
    (hx : Four h w x s) (hy : Four k u y t) :
    Four (h + k) (fun z : ι × κ => w z.1 + u z.2) (x * y) (fun z => s z.1 * t z.2) := by
  -- Each test of the product is a nested test: first against y with
  -- x-prefix as parameter, then against x.
  have nest (a : Weight → ℤ) (ha : ∀ p q, a (p + q) = a p + a q)
      (b : Weight → ℚ) :
      (∑ᶠ z : ι × κ, 2 ^ a (w z.1 + u z.2) * (↑(s z.1 * t z.2) : ℚ) * b (w z.1 + u z.2)) =
        ∑ᶠ i, 2 ^ a (w i) * (s i : ℚ) *
          (∑ᶠ j, 2 ^ a (u j) * (t j : ℚ) * b (w i + u j)) := by
    rw [FS.sum_prod_type]
    apply finsum_congr
    intro i
    rw [mul_finsum]
    apply finsum_congr
    intro j
    rw [ha, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), Int.cast_mul]
    ac_rfl
  refine { identity := ?_, pos₁ := ?_, neg := ?_, pos₂ := ?_, l1 := ?_ }
  · rw [Int.cast_mul, hx.identity, hy.identity, finsum_mul]
    simpa only [mul_one] using (nest shift shift_add (fun _ => 1)).symm
  · intro f
    rw [nest (fun z => -(z.1.2 : ℤ) + signed z.2) (by
      intro p q
      simp only [Prod.snd_add, Prod.fst_add, signed_add]
      omega) (fun z => f z.1.1)]
    choose g hg using fun p => hy.pos₁ (fun q => f (p + q))
    convert hx.pos₁ g using 1
    exact finsum_congr fun i => congrArg (_ * ·) (hg (w i).1.1)
  · intro f b hf
    rw [nest (fun z => signed z.2) (fun p q => signed_add ..) (fun z => f z.1)]
    rw [pow_add, mul_assoc]
    exact hx.neg (fun p => ∑ᶠ j, 2 ^ signed (u j).2 * (t j : ℚ) * f (p + (u j).1)) _
      fun p => hy.neg (fun q => f (p + q)) _ (fun _ => hf _)
  · intro f
    rw [nest (fun z => -(z.2.2 : ℤ)) (by
      intro p q
      simp only [Prod.snd_add]
      omega) (fun z => f (z.1, z.2.1))]
    choose g hg using fun p => hy.pos₂ (fun q => f (p + q))
    convert hx.pos₂ g using 1
    exact finsum_congr fun i => congrArg (_ * ·) (hg ((w i).1, (w i).2.1))
  · rw [FS.sum_prod_type, pow_add]
    simp only [Int.cast_mul, abs_mul, ← mul_finsum, ← finsum_mul]
    exact mul_le_mul hx.l1 hy.l1 (finsum_nonneg fun _ => abs_nonneg _) (by positivity)

lemma Four.scale [Finite ι] (hx : Four h w x s)
    {k : ℕ} {a : ℤ} (ha : |(a : ℚ)| ≤ 2 ^ k) :
    Four (k + h) w (a * x) (fun i => a * s i) :=
  ((Four.singleton Unit ha).mul hx).equiv (Equiv.punitProd ι).symm
    (fun i => (zero_add (w i)).symm) (fun _ => rfl)

lemma Four.scale_right [Finite ι] (hx : Four h w x s)
    {k : ℕ} {a : ℤ} (ha : |(a : ℚ)| ≤ 2 ^ k) :
    Four (h + k) w (x * a) (fun i => s i * a) :=
  (hx.mul (Four.singleton Unit ha)).equiv (Equiv.prodPUnit ι).symm
    (fun i => (add_zero (w i)).symm) (fun _ => rfl)

lemma Four.prod {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    {h : ι → ℕ} {w : ∀ i, κ i → Weight} {x : ι → ℤ} {s : ∀ i, κ i → ℤ}
    (hx : ∀ i, Four (h i) (w i) (x i) (s i)) :
    Four (∑ᶠ i, h i) (fun a : ∀ i, κ i => ∑ᶠ i, w i (a i))
      (∏ᶠ i, x i) (fun a => ∏ᶠ i, s i (a i)) := by
  classical
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with he | ⟨⟨i⟩⟩
    · simp only [finsum_of_isEmpty, finprod_of_isEmpty]
      exact Four.singleton _ (by simp)
    · have hlt : Nat.card {j // j ≠ i} < n := by
        let := Fintype.ofFinite ι
        rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)
      have rest := ih _ hlt (fun j : {j // j ≠ i} => hx j) rfl
      rw [FS.sum_split h i, FS.prod_split x i]
      exact ((hx i).mul rest).equiv (Equiv.piSplitAt i κ)
        (fun a => FS.sum_split (fun j => w j (a j)) i)
        (fun a => FS.prod_split (fun j => s j (a j)) i)

lemma Two.prod {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    {h : ι → ℕ} {w : ∀ i, κ i → Pair} {x : ι → ℤ} {s : ∀ i, κ i → ℤ}
    (hx : ∀ i, Two (h i) (w i) (x i) (s i)) :
    Two (∑ᶠ i, h i) (fun a : ∀ i, κ i => ∑ᶠ i, w i (a i))
      (∏ᶠ i, x i) (fun a => ∏ᶠ i, s i (a i)) := by
  simpa only [Two, FS.sum_pair, finsum_zero] using Four.prod hx

/-- Sequential composition. Different second-stage expansions may be used
for different first-stage leaves. Pay for the number of first-stage leaves
in the final height (even if a first-stage coefficient vanishes, its expansion
need not be trivial). -/
lemma Two.extend [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    {w : ι → Pair} (hx : Two h w x s)
    {k c : ℕ} {u : ∀ i, κ i → Pair} {t : ∀ i, κ i → ℤ}
    (hy : ∀ i, Two k (u i) (s i) (t i)) (hc : Nat.card ι ≤ 2 ^ c) :
    Four (max h (c + k)) (fun z : Sigma κ => (w z.1, u z.1 z.2)) x (fun z => t z.1 z.2) := by
  have restore (a : ι → ℤ) (b : ι → ℚ) :
      (∑ᶠ z : Sigma κ, 2 ^ (a z.1 + signed (u z.1 z.2)) * (t z.1 z.2 : ℚ) * b z.1) =
        ∑ᶠ i, 2 ^ a i * (s i : ℚ) * b i := by
    rw [FS.sum_sigma]
    apply finsum_congr
    intro i
    rw [(hy i).identity, mul_finsum, finsum_mul]
    apply finsum_congr
    intro j
    rw [zpow_add₀ (by decide : (2 : ℚ) ≠ 0), mul_assoc ((2 : ℚ) ^ a i)]
  refine { identity := ?_, pos₁ := ?_, neg := ?_, pos₂ := ?_, l1 := ?_ }
  · rw [hx.identity]
    simpa only [shift, mul_one] using (restore (fun i => signed (w i)) (fun _ => 1)).symm
  · intro f
    rw [restore (fun i => -((w i).2 : ℤ)) (fun i => f (w i).1)]
    exact hx.pos f
  · intro f b hf
    have e := restore (fun _ => 0) (fun i => f (w i))
    simp only [zero_add] at e
    rw [e]
    simpa only [signed_zero] using
      (hx.mono (le_max_left h (c+k))).neg f b hf
  · intro f
    rw [FS.sum_sigma]
    exact integral_finsum fun i => (hy i).pos fun q => f (w i, q)
  · rw [FS.sum_sigma]
    refine le_trans ?_ (pow_le_pow_right₀ (by decide) (le_max_right _ _))
    rw [pow_add]
    exact card_bound hc (by positivity) fun i => (hy i).l1

end OAI.Geometry.Langlands.EF.Obar
