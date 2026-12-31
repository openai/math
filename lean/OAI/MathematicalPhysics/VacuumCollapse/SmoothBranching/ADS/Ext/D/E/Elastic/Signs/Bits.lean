module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-!
# Conditioning device: bit streams

This is for §D6 (real-valued/finite preparation for conditional synthesis). Each
integer tag is used in two ways: numerically in smooth data, and as a stream of private
bits. We need complex masses interpolating the low Walsh spectrum at zero, even upon
specifying a value of the stream. The construction here is a variant of the manuscript's
binary code: it repeatedly bisects a signed measure along a high Walsh character; no
linear algebra required. We allow zero weights. And to handle the desired integer
range (a symmetric interval) we use two extra bits and plant the stream on a subcube.

We also set up the associated low-degree Walsh projector, estimate its
error from *separate* approximation by polynomials, and encode the result by a
short table of Walsh signs via a root-of-unity expansion. The pieces fit as follows:

* `mkCode`: the digit range `D` is a quotient of a bit cube; choose an encoding.
* `mkStamp`: place a stamp (and a complex weight) on each digit. The cumulative
  conditioning identity is `Stamp.interpolate`: we can sum across digits at
  hidden tags, interpolating low Walsh spectra all while treating the stamps
  there as independent and uniform.
* `Code.proj`, `Code.proj_err`: lift to a cube, project and return.
* `table`: approximate that projection by `Sheet.eval`; crucially `Selector`
  has size polynomial in the root order with fixed exponent.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs

set_option autoImplicit false
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

abbrev Bit := ZMod 2
abbrev Cube (ι : Type) := ι → Bit

namespace Raw
open scoped RealArith

def pm (b : Bit) : ℂ := if b = 0 then 1 else -1

lemma casesBit (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact .inl rfl
  · exact .inr rfl

lemma bit_self (b : Bit) : b + b = 0 := by
  rcases casesBit b with rfl|rfl <;> decide

lemma pm_zero : pm 0 = 1 := rfl
lemma pm_add (a b : Bit) : pm (a + b) = pm a * pm b := by
  rcases casesBit a with rfl|rfl <;> rcases casesBit b with rfl|rfl <;>
    simp [pm, bit_self]

variable {ι : Type} [Fintype ι]

/-- Walsh characters. -/
def wh (a x : Cube ι) : ℂ := pm (∑ i, a i * x i)

lemma wh_comm (a x : Cube ι) : wh a x = wh x a :=
  congrArg pm (sum_congr rfl fun _ _ => mul_comm ..)

lemma wh_zero (x : Cube ι) : wh 0 x = 1 := by
  simp [wh, pm_zero]

lemma wh_at_zero (a : Cube ι) : wh a 0 = 1 := (wh_comm ..).trans (wh_zero _)

lemma wh_add (a b x : Cube ι) : wh (a + b) x = wh a x * wh b x := by
  simp only [wh, Pi.add_apply, add_mul, sum_add_distrib, pm_add]

lemma wh_unit (a x : Cube ι) : wh a x = 1 ∨ wh a x = -1 := by
  unfold wh pm
  split <;> simp

lemma norm_wh (a x : Cube ι) : ‖wh a x‖ = 1 := by
  rcases wh_unit a x with h | h <;> simp [h]

variable [DecidableEq ι]

def spike (i : ι) : Cube ι := fun j => if j = i then 1 else 0

lemma wh_spike (x : Cube ι) (i : ι) : wh (spike i) x = pm (x i) := by
  simp [spike, wh, ite_mul]

lemma sum_wh_zero {a : Cube ι} (ha : a ≠ 0) : ∑ x, wh a x = 0 := by
  obtain ⟨i, h⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at h
  have g : (∑ x, wh a x) = -∑ x, wh a x := by
    refine (Equiv.sum_comp (Equiv.addRight (spike i)) (wh a)).symm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    change wh a (x + spike i) = _
    rw [wh_comm, wh_add, wh_spike, wh_comm, pm, ite_eq_right h, mul_neg_one]
  apply (mul_eq_zero.mp (show 2 * ∑ x, wh a x = 0 from ?_)).resolve_left two_ne_zero
  rw [two_mul]
  exact eq_neg_iff_add_eq_zero.mp g

omit [Fintype ι] [DecidableEq ι] in
lemma cube_iff (a b : Cube ι) : a + b = 0 ↔ a = b := by
  rw [← add_left_inj b]
  have : b + b = 0 := funext fun i => bit_self (b i)
  rw [add_assoc, this, add_zero, zero_add]

lemma wh_orth (a b : Cube ι) : ∑ x, wh a x * wh b x =
    if a = b then (Fintype.card (Cube ι) : ℂ) else 0 := by
  simp only [← wh_add]
  split
  next h => simp [ (cube_iff ..).mpr h, wh_zero]
  next h => exact sum_wh_zero ((cube_iff ..).not.mpr h)

/-- Walsh indices with degree at most the given integer. -/
def small (ι : Type) [Fintype ι] [DecidableEq ι] : ℕ → Finset (Cube ι)
  | 0 => {0}
  | k + 1 => ((small ι k) ×ˢ insert 0 (univ.image spike)).image fun z => z.1 + z.2

lemma small_step {k : ℕ} {a b : Cube ι} (ha : a ∈ small ι k)
    (hb : b ∈ insert 0 (univ.image spike)) : a + b ∈ small ι (k + 1) := by
  rw [small]
  exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩

lemma small_mono : Monotone (small ι) :=
  monotone_nat_of_le_succ fun _ a h => by
    simpa only [add_zero] using small_step h (mem_insert_self ..)

lemma small_zero (k : ℕ) : 0 ∈ small ι k :=
  small_mono (Nat.zero_le k) (by simp [small])

lemma small_add {k l : ℕ} {a b : Cube ι} (ha : a ∈ small ι k) (hb : b ∈ small ι l) :
    a + b ∈ small ι (k + l) := by
  induction l generalizing b with
  | zero =>
    simp [small] at hb
    simpa [hb] using ha
  | succ l ih =>
    rw [small, mem_image] at hb
    obtain ⟨⟨b, c⟩, h, rfl⟩ := hb
    rw [← add_assoc a]
    exact small_step (ih (mem_product.mp h).1) (mem_product.mp h).2

lemma small_sum {k : ℕ} {J : Type} {f : J → Cube ι} (h : ∀ j, f j ∈ small ι k) (s : Finset J) :
    ∑ j ∈ s, f j ∈ small ι (s.card * k) := by
  induction s using Finset.induction with
  | empty =>
    rw [sum_empty]
    exact small_zero _
  | @insert j s hj ih =>
    rw [sum_insert hj, card_insert_of_notMem hj, add_comm _ 1, add_mul, one_mul]
    exact small_add (h j) ih

lemma card_small (k : ℕ) : (small ι k).card ≤ (Fintype.card ι + 1) ^ k := by
  induction k with
  | zero => simp [small]
  | succ k ih =>
    rw [small, pow_succ]
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul ih ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))

/-- Orthogonality on powers of a binary numeral. -/
lemma high_pow (w : ι → ℂ) (d : Cube ι → ℂ)
    (hd : ∀ x, d x = ∑ i, w i * (1 - wh (spike i) x))
    {n : ℕ} {a : Cube ι} (ha : a ∉ small ι n) : ∑ x, wh a x * d x ^ n = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, mul_one]
    exact sum_wh_zero (fun h => ha (h.symm ▸ small_zero _))
  | succ n ih =>
    simp only [pow_succ, ← mul_assoc]
    conv_lhs =>
      arg 2
      ext x
      congr
      · skip
      · rw [hd]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have h₁ := ih (fun h => ha (small_mono (Nat.le_succ n) h))
    have h₂ : a + spike i ∉ small ι n := by
      intro h
      have hi := small_step h (mem_insert_of_mem (mem_image_of_mem spike (mem_univ i)))
      rw [add_assoc, (cube_iff ..).mpr rfl, add_zero] at hi
      exact ha hi
    rw [← show w i * ((∑ x, wh a x * d x ^ n) - (∑ x, wh (a + spike i) x * d x ^ n)) = 0 by
      rw [h₁, ih h₂, sub_self, mul_zero], ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [wh_add]
    ring

/-! ## Splitting the interpolating measure -/

private theorem split (s : Finset (Cube ι)) (n : ℕ)
    (big : 2 ^ n * s.card * s.card < Fintype.card (Cube ι)) :
    ∃ (f : Fin (2 ^ n) → Cube ι → ℂ) (S : Finset (Cube ι)),
      S.card ≤ 2 ^ n * s.card ∧
      (∀ j x, ‖f j x‖ * Fintype.card (Cube ι) ≤ (2 : ℝ) ^ n * s.card) ∧
      (∀ j a, a ∈ s → ∑ x, f j x * wh a x = 1) ∧
      (∀ j a, a ∉ S → ∑ x, f j x * wh a x = 0) ∧
      (∀ x j l, f j x ≠ 0 → f l x ≠ 0 → j = l) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    let c : ℂ := Fintype.card (Cube ι)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    let g (x) := c⁻¹ * ∑ a ∈ s, wh a x
    have hg (a) : ∑ x, g x * wh a x = if a ∈ s then 1 else 0 := by
      unfold g
      simp only [mul_assoc, ← mul_sum]
      simp only [sum_mul]
      rw [sum_comm]
      simp only [wh_orth, sum_ite_eq']
      split
      · exact inv_mul_cancel₀ hc
      · exact mul_zero _
    refine ⟨fun _ => g, s, le_rfl, fun _ x => ?_, fun _ a h => (hg a).trans (ite_eq_left h),
      fun _ a h => (hg a).trans (ite_eq_right h), fun _ j l _ _ => Subsingleton.elim (α := Fin 1) j l⟩
    rw [show (Fintype.card (Cube ι) : ℝ) = ‖c‖ from (Complex.norm_natCast _).symm,
      ← norm_mul, mul_comm _ c, show c * g x = _ from mul_inv_cancel_left₀ hc _]
    exact (norm_sum_le ..).trans (by simp [norm_wh])
  | succ n ih =>
    have hbig : 2 ^ n * s.card * s.card < Fintype.card (Cube ι) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))) big
    obtain ⟨f, S, hS, hf, h1, h0, hd⟩ := ih hbig
    obtain ⟨b, _, hb⟩ : ∃ b ∈ univ, b ∉ (S ×ˢ s).image fun p => p.1 - p.2 :=
      exists_mem_notMem_of_card_lt_card (card_image_le.trans_lt (by
        rw [card_product]
        exact (Nat.mul_le_mul_right _ hS).trans_lt hbig))
    have high (a) (ha : a ∈ s) : b + a ∉ S :=
      fun h => hb (mem_image.mpr ⟨(b + a, a), mem_product.mpr ⟨h, ha⟩, add_sub_cancel_right ..⟩)
    simp only [pow_succ]
    let e := (finProdFinEquiv (m := 2 ^ n) (n := 2)).symm
    let u (i : Fin 2) : ℂ := if i = 0 then 1 else -1
    let g j x := f (e j).1 x * (1 + u (e j).2 * wh b x)
    have hg (j a) : ∑ x, g j x * wh a x =
        (∑ x, f (e j).1 x * wh a x) + u (e j).2 * ∑ x, f (e j).1 x * wh (b + a) x := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold g
      rw [wh_add]
      ring
    refine ⟨g, S ∪ S.image (· - b), ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_right_comm, mul_two]
      exact (card_union_le ..).trans (Nat.add_le_add hS (card_image_le.trans hS))
    · intro j x
      unfold g
      rw [norm_mul, mul_right_comm, mul_right_comm _ (2 : ℝ)]
      refine mul_le_mul (hf ..) ?_ (norm_nonneg _) (by positivity)
      exact (norm_add_le ..).trans (by
        rw [norm_one, norm_mul, norm_wh, mul_one]
        unfold u
        split <;> norm_num)
    · intro j a ha
      erw [hg, h1 _ _ ha, h0 _ _ (high a ha), mul_zero, add_zero]
    · intro j a ha
      have : b + a ∉ S := fun h => ha <| mem_union_right _ (mem_image.mpr
        ⟨_, h, (add_sub_cancel_left b a)⟩)
      erw [hg, h0 _ _ this, h0 _ _ (fun h => ha (mem_union_left _ h)), mul_zero, add_zero]
    · intro x j l h k
      obtain ⟨h, h'⟩ := mul_ne_zero_iff.mp h
      obtain ⟨k, k'⟩ := mul_ne_zero_iff.mp k
      refine e.injective (Prod.ext (hd _ _ _ h k) ?_)
      suffices ∀ i : Fin 2, 1 + u i * wh b x ≠ 0 → (i = 0 ↔ wh b x = 1) by
        have h'' := (this _ h').trans (this _ k').symm
        clear * - h''
        omega
      intro i hi
      unfold u at hi
      rcases wh_unit b x with r | r <;> rw [r] at hi ⊢ <;>
        by_cases h : i = 0 <;> simp [h] at hi ⊢
      norm_num

/-! ## Integer alphabet -/

abbrev Index (m : ℕ) := Option (Option (Fin m))
abbrev Frequency (m : ℕ) := Cube (Index m)

variable {m : ℕ}

def pad (x : Cube (Fin m)) : Frequency m
  | none | some none => 0
  | some (some i) => x i

structure Code (m : ℕ) (D : Type) [Zero D] where
  dec : Frequency m → D
  enc : D → Frequency m
  left : LeftInverse dec enc
  slice (x : Cube (Fin m)) : enc (dec (pad x)) = pad x
  enc_zero : enc 0 = 0

private def bin (x : Cube (Fin m)) : ℤ :=
  ∑ i, if x i = 0 then 0 else (2 : ℤ) ^ i.val

private lemma bin_step (x : Cube (Fin (m + 1))) : bin x =
    bin (fun i : Fin m ↦ x i.castSucc) + if x (Fin.last _) = 0 then 0 else 2 ^ m :=
  Fin.sum_univ_castSucc _

private lemma bin_ok (x : Cube (Fin m)) : 0 ≤ bin x ∧ bin x < 2 ^ m := by
  induction m with
  | zero => simp [bin]
  | succ m ih =>
    rw [bin_step, pow_succ]
    have := ih (fun i ↦ x i.castSucc)
    split <;> omega

private lemma bin_surj {z : ℤ} (h : 0 ≤ z) (hz : z < 2 ^ m) :
    ∃ x : Cube (Fin m), bin x = z := by
  induction m generalizing z with
  | zero =>
    refine ⟨0, ?_⟩
    simp [bin]
    omega
  | succ m ih =>
    rw [pow_succ] at hz
    obtain ⟨b, hb⟩ : ∃ b : Bit, let v := z - if b = 0 then 0 else 2 ^ m; 0 ≤ v ∧ v < 2 ^ m := by
      by_cases h' : z < 2 ^ m
      · exact ⟨0, by simpa using And.intro h h'⟩
      · exact ⟨1, by dsimp; omega⟩
    obtain ⟨x, hx⟩ := ih hb.1 hb.2
    refine ⟨Fin.lastCases b x, ?_⟩
    rw [bin_step]
    simp [hx]

private lemma bin_inj : Injective (bin (m := m)) := by
  let g : Cube (Fin m) → Set.Ico 0 ((2 : ℤ) ^ m) := fun x => ⟨_, bin_ok x⟩
  have hp : Bijective g := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro z
      obtain ⟨x, hx⟩ := bin_surj z.prop.1 z.prop.2
      exact ⟨x, Subtype.ext hx⟩
    · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_Ico,
        Int.card_Ico, sub_zero]
      exact (Int.toNat_natCast _).symm
  exact fun _ _ h => hp.1 (Subtype.ext h)

variable {D : Type} [Zero D]

theorem mkCode (v : D → ℤ) (b : ℤ) (hv : Injective v) (hv0 : v 0 = 0)
    (hr : Set.range v = Set.Icc (-b) b)
    (hb : 2 ^ m ≤ b) (hb' : b < 2 ^ m * 2) :
    ∃ (c : Code m D) (w : Index m → ℂ), ∀ x,
      (v (c.dec x) : ℂ) = ∑ i, w i * (1 - wh (spike i) x) := by
  let u := b - 2 ^ m + 1
  let k (i j : Bit) := (if i = 0 then (0 : ℤ) else -b) + (if j = 0 then 0 else u)
  let pr (x : Frequency m) (i) := x (some (some i))
  let g (x : Frequency m) := k (x none) (x (some none)) + bin (pr x)
  have h (x) : g x ∈ Set.range v := by
    rw [hr, Set.mem_Icc]
    have := bin_ok (pr x)
    unfold g k
    split <;> split <;> omega
  choose f hf using h
  have pad_val (x) : v (f (pad x)) = bin x :=
    (hf ..).trans (show (0 : ℤ) + bin x = _ from zero_add _)

  have sf : Surjective f := by
    intro d
    have hr' := Set.mem_Icc.mp (hr ▸ (show v d ∈ Set.range v from ⟨d, rfl⟩))
    obtain ⟨i, hi⟩ : ∃ i : Bit, 0 ≤ v d - k i 0 ∧ v d - k i 0 ≤ b := by
      by_cases hh : v d < 0
      · exact ⟨1, by simp [k]; omega⟩
      · exact ⟨0, by simp [k]; omega⟩
    obtain ⟨j, hj⟩ : ∃ j : Bit, 0 ≤ v d - k i j ∧ v d - k i j < 2 ^ m := by
      by_cases hh : v d - k i 0 < 2 ^ m
      · exact ⟨0, hi.1, hh⟩
      · refine ⟨1, ?_⟩
        rw [show k i 1 = k i 0 + u by simp [k]]
        omega
    obtain ⟨x, hx⟩ := bin_surj hj.1 hj.2
    let y : Frequency m := fun
      | none => i
      | some none => j
      | some (some t) => x t
    refine ⟨y, hv ((hf y).trans ?_)⟩
    change k i j + bin x = _
    rw [hx, add_sub_cancel]
  choose sec hsec using sf
  let e x := f (pad x)
  have ie : Injective e := fun x y h => bin_inj <|
    (pad_val x).symm.trans ((congrArg v h).trans (pad_val y))
  let enc := extend e pad sec
  have s (x) : enc (e x) = pad x := ie.extend_apply ..

  let z : Index m → ℤ := fun
    | none => -b
    | some none => u
    | some (some i) => 2 ^ i.val
  have sl : LeftInverse f enc := by
    intro d
    by_cases hd : ∃ x, e x = d
    · obtain ⟨x, rfl⟩ := hd
      rw [s]
    · rw [show enc d = sec d from extend_apply' _ _ _ hd]
      exact hsec d
  have sz : enc 0 = 0 := by
    rw [← show e 0 = 0 from hv ((pad_val 0).trans (by simp [bin, hv0])), s]
    funext i
    rcases i with _|(_|_) <;> rfl
  refine ⟨⟨f, enc, sl, s, sz⟩, fun i => (z i : ℂ) / 2, fun x => ?_⟩
  change (v (f x) : ℂ) = _
  rw [hf, show g x = ∑ i, if x i = 0 then 0 else z i by
    rw [Fintype.sum_option, Fintype.sum_option, ← add_assoc]
    rfl, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [wh_spike, pm]
  split
  · simp
  · ring

/-- Proposition indicator (changing a decidability instance should never matter). -/
def ind (p : Prop) : ℂ := if p then 1 else 0

lemma yes {p : Prop} (h : p) : ind p = 1 := ite_eq_left h
lemma no {p : Prop} (h : ¬p) : ind p = 0 := ite_eq_right h

def mass (X : Type) [Fintype X] : ℂ := (Fintype.card X : ℂ)⁻¹

lemma norm_mass_le (X : Type) [Fintype X] [Nonempty X] : ‖mass X‖ ≤ 1 := by
  rw [mass, norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)

def Code.sign (c : Code m D) (a : Frequency m) (d : D) : ℂ := wh a (c.enc d)

/-- Reserving independent stamp bits on which the low-moment interpolation is unaffected. -/
structure Stamp [Fintype D] (c : Code m D) (k : ℕ) (X : Type) [Fintype X] where
  read : D → X
  μ : D → ℂ
  bound : ∀ d, ‖μ d‖ ≤ 1
  moment : ∀ x a, a ∈ small (Index m) k →
    ∑ d, μ d * ind (read d = x) * c.sign a d = mass X

lemma card_indices : Fintype.card (Index m) = m + 2 := by
  simp [Index, add_assoc]

lemma card_band (k : ℕ) : (small (Index m) k).card ≤ (m + 3) ^ k :=
  (card_small k).trans (by rw [card_indices])

lemma mkStamp [Fintype D] (c : Code m D) (k : ℕ) (X : Type) [Fintype X] [Nonempty X]
    (n : ℕ) (budget : Fintype.card X ≤ 2 ^ n)
    (big : 2 ^ n * (m + 3) ^ k * (m + 3) ^ k < 2 ^ m) :
    Nonempty (Stamp c k X) := by
  let p (a : Frequency m) (i : Fin m) := a (some (some i))
  let e x := c.dec (pad x)
  have sl (x) : c.enc (e x) = pad x := c.slice x
  have ie : Injective e :=
    LeftInverse.injective (g := p ∘ c.enc) (fun x => by rw [comp_apply, sl]; rfl)
  have val a x : c.sign a (e x) = wh (p a) x := by
    rw [Code.sign, sl]
    unfold wh
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [pad, mul_zero, zero_add]
    rfl
  let s := (small (Index m) k).image p
  have hs : s.card ≤ (m + 3) ^ k := card_image_le.trans (card_band k)
  rw [← show Fintype.card (Cube (Fin m)) = 2 ^ m by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]] at big
  obtain ⟨f, _, _, bound, h1, _, disj⟩ := split s n
    ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hs).trans_lt big)
  obtain ⟨j⟩ : Nonempty (X ↪ Fin (2 ^ n)) :=
    Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])

  have hex y : ∃ x, ∀ t, f (j t) y ≠ 0 → x = t := by
    by_cases h : ∃ x, f (j x) y ≠ 0
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ ht => j.injective (disj _ _ _ hx ht)⟩
    · exact ⟨Classical.ofNonempty, fun t ht => (h ⟨t, ht⟩).elim⟩
  choose z hz using hex
  let r := extend e z (fun _ => Classical.ofNonempty)
  let μ := extend e (fun y => mass X * f (j (z y)) y) (fun _ => 0)
  have m0 d (h : d ∉ Set.range e) : μ d = 0 := extend_apply' _ _ _ h
  have m1 y : μ (e y) = mass X * f (j (z y)) y := ie.extend_apply ..
  refine ⟨⟨r, μ, ?_, ?_⟩⟩
  · intro d
    by_cases h : d ∈ Set.range e
    · obtain ⟨y, rfl⟩ := h
      rw [m1, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_mass_le X)).trans ?_
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (Fintype.card_pos (α := Cube (Fin m))))
      rw [one_mul]
      refine (bound ..).trans ?_
      have hb : 2 ^ n * s.card ≤ Fintype.card (Cube (Fin m)) :=
        (Nat.mul_le_mul_left _ hs).trans
          ((Nat.le_mul_of_pos_right _ (by positivity)).trans big.le)
      exact_mod_cast hb
    · simp [m0 _ h]
  · intro x a ha

    calc
      _ = ∑ y, mass X * (f (j x) y * wh (p a) y) := by
        symm
        refine Fintype.sum_of_injective e ie _ _ (fun d h => by rw [m0 _ h, zero_mul, zero_mul])
          (fun y => ?_)
        rw [m1, val, show r (e y) = z y from ie.extend_apply ..]
        by_cases h : z y = x
        · rw [yes h, mul_one, h, mul_assoc]
        · have : f (j x) y = 0 := not_ne_iff.mp (fun k => h (hz _ _ k))
          rw [no h, mul_zero, this, zero_mul, mul_zero]
      _ = _ := by rw [← mul_sum, h1 _ _ (mem_image_of_mem p ha), mul_one]

/-! ## Elementary finite averages and indicators -/

section
variable {X Y : Type} [Fintype X] [Fintype Y]

def av (f : X → ℂ) : ℂ := mass X * ∑ x, f x

lemma av_congr {f g : X → ℂ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg _ (funext h)

lemma card_mass (X : Type) [Fintype X] [Nonempty X] :
    (Fintype.card X : ℂ) * mass X = 1 :=
  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

lemma av_const [Nonempty X] (c : ℂ) : av (fun _ : X => c) = c := by
  rw [av, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_comm (mass X), card_mass, one_mul]

lemma av_mul (f : X → ℂ) (c : ℂ) : av (fun x => f x * c) = av f * c := by
  rw [av, av, ← sum_mul, mul_assoc]

lemma mul_av (c : ℂ) (f : X → ℂ) : av (fun x => c * f x) = c * av f := by
  rw [av, av, ← mul_sum, mul_left_comm]

lemma av_sub (f g : X → ℂ) : av (fun x => f x - g x) = av f - av g := by
  rw [av, av, av, sum_sub_distrib, mul_sub]

lemma av_sum {Z : Type} (s : Finset Z) (f : X → Z → ℂ) :
    av (fun x => ∑ z ∈ s, f x z) = ∑ z ∈ s, av (fun x => f x z) := by
  unfold av
  rw [sum_comm, mul_sum]

lemma av_comm (f : X → Y → ℂ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  unfold av
  rw [← mul_sum, ← mul_sum, sum_comm, mul_left_comm]

lemma av_prod (f : X × Y → ℂ) : av f = av (fun x => av (fun y => f (x, y))) := by
  unfold av mass
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, mul_assoc, ← mul_sum]

lemma av_equiv (e : X ≃ Y) (f : X → ℂ) (g : Y → ℂ) (h : ∀ x, f x = g (e x)) :
    av f = av g := by
  unfold av mass
  rw [Fintype.sum_equiv e f g h, Fintype.card_congr e]

lemma norm_av_le [Nonempty X] {f : X → ℂ} {R : ℝ} (h : ∀ x, ‖f x‖ ≤ R) :
    ‖av f‖ ≤ R := by
  rw [av, norm_mul, mass, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀
    (Nat.cast_pos.mpr Fintype.card_pos)]
  simpa using norm_sum_le_of_le univ (fun x _ => h x)

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases h : p <;> simp [ind, h]

lemma ind_all (p : X → Prop) : ind (∀ x, p x) = ∏ x, ind (p x) := by
  by_cases h : ∀ x, p x
  · rw [yes h, prod_eq_one fun x _ => yes (h x)]
  · rw [no h]
    obtain ⟨x, hx⟩ := not_forall.mp h
    rw [prod_eq_zero (mem_univ x) (no hx)]

lemma ind_congr {p : Prop} {x y : ℂ} (h : p → x = y) : ind p * x = ind p * y := by
  by_cases hp : p
  · rw [h hp]
  · rw [no hp, zero_mul, zero_mul]

lemma sum_ind (x : X) (f : X → ℂ) : ∑ y, ind (y = x) * f y = f x := by
  simp [ind, ite_mul]

lemma sum_ind' (x : X) (f : X → ℂ) : ∑ y, ind (x = y) * f y = f x := by
  simp [ind, ite_mul]

lemma av_ind (x : X) (f : X → ℂ) : av (fun y => ind (y = x) * f y) = mass X * f x := by
  rw [av, sum_ind]

lemma av_shift [AddGroup X] (a : X) (f : X → ℂ) : av (fun x => f (x + a)) = av f :=
  av_equiv (Equiv.addRight a) _ _ (fun _ ↦ rfl)

/-- A function of a uniform input is uniform if all output shifts are induced by
input shifts. -/
lemma av_factor [AddGroup X] [AddCommGroup Y] (π : X → Y)
    (h : ∀ b, ∃ a, ∀ x, π (x + a) = π x + b)
    (f : Y → ℂ) : av (fun x => f (π x)) = av f := by
  calc
    _ = av (fun b => av (fun x => f (π x + b))) := by
      symm
      refine Eq.trans (av_congr fun b => ?_) (av_const _)
      obtain ⟨a, ha⟩ := h b
      exact (av_congr fun x => congrArg f (ha x).symm).trans (av_shift a (fun x => f (π x)))
    _ = _ := by
      rw [av_comm]
      exact (av_congr fun x => av_equiv (Equiv.addLeft (π x)) _ f (fun _ => rfl)).trans (av_const _)
end

lemma av_resample {T X : Type} [Fintype T] [DecidableEq T] [Fintype X] [Nonempty X]
    (t : T) (f : (T → X) → ℂ) :
    av (fun x => av (fun y => f (update x t y))) = av f := by
  let e : (T → X) × X → (T → X) × X := fun (x, y) => (update x t y, x t)
  have he : Involutive e := by intro p; simp [e]
  have := av_equiv he.toPerm (fun p => f (e p).1) (fun p => f p.1) (fun _ => rfl)
  rw [av_prod, av_prod (Y := X) (fun p => f p.1)] at this
  exact this.trans (av_congr fun x => av_const (f x))

/-! ## Projection from separate slice approximation -/

variable {T : Type} [Fintype T]

def W (a x : T → Frequency m) : ℂ := ∏ t, wh (a t) (x t)

lemma norm_W (a x : T → Frequency m) : ‖W a x‖ = 1 := by
  rw [W, norm_prod]
  exact prod_eq_one fun _ _ => norm_wh ..

lemma W_comm (a x : T → Frequency m) : W a x = W x a :=
  prod_congr rfl fun _ _ => wh_comm ..

variable [DecidableEq T]

def band (m : ℕ) (T : Type) [Fintype T] [DecidableEq T] (k : ℕ) :
    Finset (T → Frequency m) := Fintype.piFinset (fun _ => small _ k)

lemma card_band_all (k : ℕ) :
    (band m T k).card ≤ ((m + 3) ^ k) ^ Fintype.card T := by
  rw [band, Fintype.card_piFinset, prod_const, card_univ]
  exact Nat.pow_le_pow_left (card_band k) _

lemma W_orth (x y : T → Frequency m) :
    ∑ a, W a x * W a y =
      ind (x = y) * (Fintype.card (T → Frequency m) : ℂ) := by
  calc
    _ = ∏ t, ∑ a, wh (x t) a * wh (y t) a := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [W_comm a x, W_comm a y, prod_mul_distrib]
      rfl
    _ = _ := by
      rw [funext_iff, ind_all, Fintype.card_fun, Nat.cast_pow,
        ← (show (univ : Finset T).card = _ from card_univ), ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun t _ => ?_
      rw [wh_orth, ind, ite_mul, one_mul, zero_mul]
      split <;> rfl

namespace Code
variable (c : Code m D)

def coeff (f : (T → D) → ℂ) (a : T → Frequency m) : ℂ :=
  av (fun x => W a x * f (c.dec ∘ x))

lemma coeff_bound {f : (T → D) → ℂ} {R : ℝ} (h : ∀ d, ‖f d‖ ≤ R) (a) :
    ‖c.coeff f a‖ ≤ R := by
  apply norm_av_le
  intro x
  rw [norm_mul, norm_W, one_mul]
  exact h _

/-- Project after decoding, then return via the chosen encoding. -/
def proj (k : ℕ) (f : (T → D) → ℂ) (d : T → D) : ℂ :=
  ∑ a ∈ band m T k, c.coeff f a * W a (c.enc ∘ d)

lemma inversion (f : (T → D) → ℂ) (d : T → D) :
    ∑ a, c.coeff f a * W a (c.enc ∘ d) = f d := by
  let y := c.enc ∘ d
  have hy : c.dec ∘ y = d := funext fun t => c.left _
  let N : ℂ := Fintype.card (T → Frequency m)
  calc
    _ = av (fun x => ∑ a, W a x * f (c.dec ∘ x) * W a y) := by
      rw [av_sum]
      exact sum_congr rfl fun _ _ => (av_mul ..).symm
    _ = av (fun x => ind (x = y) * (N * f (c.dec ∘ x))) :=
      av_congr fun x => by
        rw [← mul_assoc, ← W_orth, sum_mul]
        exact sum_congr rfl fun _ _ => mul_right_comm ..
    _ = _ := by
      rw [av_ind, hy, ← mul_assoc, mul_comm _ N]
      unfold N
      rw [card_mass, one_mul]

def sliceOK (v : D → ℂ) (k : ℕ) (r : ℝ) (g : D → ℂ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → ℂ), n ≤ k ∧ ∀ d, ‖g d - ∑ i ∈ range n, p i * v d ^ i‖ ≤ r

lemma slice_bound (v : D → ℂ) (w : Index m → ℂ)
    (hw : ∀ x, v (c.dec x) = ∑ i, w i * (1 - wh (spike i) x))
    {g : D → ℂ} {k : ℕ} {r : ℝ} (h : sliceOK v k r g)
    {a : Frequency m} (ha : a ∉ small _ k) :
    ‖av (fun x => wh a x * g (c.dec x))‖ ≤ r := by
  obtain ⟨n, p, hn, hp⟩ := h
  let q d := ∑ i ∈ range n, p i * v d ^ i
  have h0 : av (fun x => wh a x * q (c.dec x)) = 0 := by
    rw [av]
    suffices ∑ x, wh a x * q (c.dec x) = 0 by rw [this, mul_zero]
    simp only [q, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    simp only [mul_left_comm _ (p i), ← mul_sum]
    rw [high_pow w _ hw, mul_zero]
    exact fun h => ha (small_mono ((mem_range.mp hi).le.trans hn) h)
  rw [← sub_zero (av _), ← h0, ← av_sub]
  refine norm_av_le fun x => ?_
  rw [← mul_sub, norm_mul, norm_wh, one_mul]
  exact hp _

lemma coeff_bound_high (v : D → ℂ) (w : Index m → ℂ)
    (hw : ∀ x, v (c.dec x) = ∑ i, w i * (1 - wh (spike i) x))
    {k : ℕ} {r : ℝ} {f : (T → D) → ℂ}
    (h : ∀ t d, sliceOK v k r (fun e => f (update d t e)))
    {a : T → Frequency m} (ha : a ∉ band m T k) :
    ‖c.coeff f a‖ ≤ r := by
  rw [band, Fintype.mem_piFinset, not_forall] at ha
  obtain ⟨t, ht⟩ := ha
  rw [coeff, ← av_resample t]
  refine norm_av_le fun x => ?_
  let u := ∏ s ∈ univ.erase t, wh (a s) (x s)
  have hW y : W a (update x t y) = u * wh (a t) y := by
    rw [W, ← prod_erase_mul _ _ (mem_univ t), update_self]
    congr 1
    exact prod_congr rfl fun s hs => congrArg _ (update_of_ne (mem_erase.mp hs).1 ..)
  simp only [hW, mul_assoc, comp_update, mul_av]
  rw [norm_mul, show ‖u‖ = 1 by simp [u, norm_prod, norm_wh], one_mul]
  exact c.slice_bound v w hw (h t (c.dec ∘ x)) ht

lemma proj_err (v : D → ℂ) (w : Index m → ℂ)
    (hw : ∀ x, v (c.dec x) = ∑ i, w i * (1 - wh (spike i) x))
    {k : ℕ} {r : ℝ} (hr : 0 ≤ r) {f : (T → D) → ℂ}
    (h : ∀ t d, sliceOK v k r (fun e => f (update d t e))) (d) :
    ‖c.proj k f d - f d‖ ≤ ((2 : ℝ) ^ (m + 2)) ^ Fintype.card T * r := by
  rw [proj, norm_sub_rev, ← c.inversion f d, ← sum_sdiff_eq_sub (subset_univ _)]
  refine (norm_sum_le_of_le _ (n := fun _ => r) (fun a ha => ?_)).trans ?_
  · rw [norm_mul, norm_W, mul_one]
    exact c.coeff_bound_high v w hw h (mem_sdiff.mp ha).2
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hr
    have hs := card_le_univ ((univ : Finset (T → Frequency m)) \ band m T k)
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, card_indices] at hs
    exact_mod_cast hs

end Code

/-! ## Conditioning the interpolation -/

omit [DecidableEq T] in
/-- Functions supported on low Walsh indices with respect to the chosen encoding.
(No invariance of the coding assumed.) -/
inductive Low (c : Code m D) (k : ℕ) : ((T → D) → ℂ) → Prop where
  | atom (a : T → Frequency m) (ha : ∀ t, a t ∈ small _ k) :
      Low c k (fun d => ∏ t, c.sign (a t) (d t))
  | scale {f} (u : ℂ) (h : Low c k f) : Low c k (fun d => u * f d)
  | add {f g} (h : Low c k f) (i : Low c k g) : Low c k (fun d => f d + g d)

namespace Low

omit [DecidableEq T]
variable {c : Code m D} {k l : ℕ} {f g : (T → D) → ℂ}

lemma congr (h : Low c k f) (e : ∀ d, f d = g d) : Low c k g := funext e ▸ h

lemma const (u : ℂ) : Low c k (fun _ : T → D => u) := by
  refine (scale u (atom (fun _ : T => 0) (fun _ => small_zero k))).congr ?_
  intro d
  simp [Code.sign, wh_zero]

lemma mono (h : Low c k f) (hkl : k ≤ l) : Low c l f := by
  induction h with
  | atom a ha => exact atom a (fun t => small_mono hkl (ha t))
  | scale u _ ih => exact scale u ih
  | add _ _ ih jh => exact add ih jh

lemma sum {J : Type} {s : Finset J} {f : J → (T → D) → ℂ} (h : ∀ j ∈ s, Low c k (f j)) :
    Low c k (fun d => ∑ j ∈ s, f j d) := by
  induction s using Finset.induction with
  | empty => simpa only [sum_empty] using (const (T := T) (c := c) (k := k) 0)
  | @insert j s hj ih =>
    exact (add (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))).congr
      fun _ => by rw [sum_insert hj]

lemma mul (h : Low c k f) (i : Low c l g) : Low c (k + l) (fun d => f d * g d) := by
  induction h with
  | scale u _ ih => exact (scale u ih).congr (fun _ => (mul_assoc ..).symm)
  | add _ _ ih jh => exact (add ih jh).congr (fun _ => (add_mul ..).symm)
  | atom a ha =>
    induction i with
    | scale u _ ih => exact (scale u ih).congr (fun _ => mul_left_comm ..)
    | add _ _ ih jh => exact (add ih jh).congr (fun _ => (mul_add ..).symm)
    | atom b hb =>
      refine (atom (a + b) (fun t => small_add (ha t) (hb t))).congr (fun d => ?_)
      simp only [Pi.add_apply, Code.sign, wh_add, prod_mul_distrib]

lemma prod {J : Type} {f : J → (T → D) → ℂ} (s : Finset J) (h : ∀ j, Low c k (f j)) :
    Low c (s.card * k) (fun d => ∏ j ∈ s, f j d) := by

  induction s using Finset.induction with
  | empty =>
    simp only [prod_empty]
    exact const 1
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj, add_comm _ 1, add_mul, one_mul]
    exact (mul (h j) ih).congr fun _ => by rw [prod_insert hj]

end Low

lemma low_proj (c : Code m D) (k : ℕ) (f : (T → D) → ℂ) :
    Low c k (c.proj k f) :=
  Low.sum (fun a ha => .scale _ (.atom a (Fintype.mem_piFinset.mp ha)))

/-- Mix two strings, using the first on `P` and the second elsewhere. -/
def mix {T Y : Type} (P : T → Prop) (x y : T → Y) : T → Y :=
  fun t => if P t then x t else y t

namespace Stamp
variable [Fintype D] {X : Type} [Fintype X] [Nonempty X]
  {c : Code m D} {k : ℕ}

theorem interpolate (s : Stamp c k X)
    (P : T → Prop) [DecidablePred P] (y : T → D)
    (f : (T → X) → (T → D) → ℂ) (h : ∀ x, Low c k (f x)) :
    ∑ d : T → D, ind (∀ t, P t → d t = y t) *
      (∏ t ∈ univ.filter (fun t => ¬P t), s.μ (d t)) * f (s.read ∘ d) d
    = av (fun x => f (mix P (s.read ∘ y) x) (mix P y 0)) := by

  let z := mix P y 0
  let Q := mix P (s.read ∘ y)
  let b t e r :=
    if P t then ind (e = y t) * mass X else s.μ e * ind (s.read e = r)
  let B (d : T → D) (x : T → X) := ∏ t, b t (d t) (x t)
  have marg d : ∑ x, B d x = ind (∀ t, P t → d t = y t) *
      (∏ t ∈ univ.filter (fun t => ¬P t), s.μ (d t)) := by
    unfold B
    rw [← Fintype.prod_sum, ind_all, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    by_cases hp : P t
    · simp only [b, hp, ite_true, not_true_eq_false, ite_false, mul_one, true_implies,
        sum_const, card_univ, nsmul_eq_mul]
      rw [mul_left_comm, card_mass, mul_one]
    · simp [b, hp, ind, mul_ite]
  have pin t (r : X) a (ha : a ∈ small (Index m) k) :
      ∑ e, b t e r * c.sign a e = mass X * c.sign a (z t) := by
    by_cases hp : P t
    · simp only [b, ite_eq_left hp, z, mix, mul_assoc]
      rw [sum_ind]
    · simp only [b, ite_eq_right hp, z, mix, Pi.zero_apply]
      rw [s.moment _ _ ha, Code.sign, c.enc_zero, wh_at_zero, mul_one]

  have all x (g : (T → D) → ℂ) (hg : Low c k g) :
      ∑ d, B d x * g d = mass (T → X) * g z := by
    induction hg with
    | add _ _ ih jh =>
      simp only [mul_add, sum_add_distrib, ih, jh]
    | scale u _ ih =>
      simp only [mul_left_comm _ u, ← mul_sum, ih]
    | atom a ha =>
      simp only [B, ← prod_mul_distrib]
      rw [← Fintype.prod_sum (fun t e => b t e (x t) * c.sign (a t) e),
        show mass (T → X) = ∏ _ : T, mass X by
          simp [mass], ← prod_mul_distrib]
      exact prod_congr rfl fun t _ => pin _ _ _ (ha t)
  calc
    _ = ∑ d, ∑ x, B d x * f (Q x) d := by
      refine sum_congr rfl fun d _ => ?_
      rw [← marg, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases hn : B d x = 0
      · rw [hn, zero_mul, zero_mul]
      suffices s.read ∘ d = Q x by rw [this]
      funext t
      have hb : b t (d t) (x t) ≠ 0 := fun h => hn (prod_eq_zero (mem_univ t) h)
      by_cases hp : P t
      · simp only [b, ite_eq_left hp, Q, mix, comp_apply] at hb ⊢
        apply congrArg
        exact not_not.mp (fun h => hb (by rw [no h, zero_mul]))
      · simp only [b, ite_eq_right hp, Q, mix, comp_apply] at hb ⊢
        exact not_not.mp (fun h => hb (by rw [no h, mul_zero]))
    _ = _ := by
      rw [sum_comm, av, mul_sum]
      exact sum_congr rfl fun x _ => all x _ (h _)

end Stamp

/-! ## Quantization by roots

To get arbitrary power accuracy in a sum of only polynomially many signed roots,
expand in the small *complex* radix `exp(2πi/N)-1` rounding real and imaginary
parts. (Variant of the real radix in §D6.) -/

variable {N : ℕ} [NeZero N]
open scoped Real

def root (a : ZMod N) : ℂ := ZMod.stdAddChar a

lemma root_add (a b : ZMod N) : root (a + b) = root a * root b :=
  ZMod.stdAddChar.map_add_eq_mul ..

lemma root_zero : root (0 : ZMod N) = 1 := ZMod.stdAddChar.map_zero_eq_one

lemma norm_root (a : ZMod N) : ‖root a‖ = 1 := by
  rw [root, ZMod.stdAddChar_apply]
  simp

lemma quarter (h : 4 ∣ N) : root ((N / 4 : ℕ) : ZMod N) = Complex.I := by
  rw [root, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  apply congrArg
  rw [Nat.cast_div h (by norm_num)]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  push_cast
  field_simp
  norm_num

private lemma high_step : ‖root (1 : ZMod N) - 1‖ ≤ 8 / N := by
  rw [← Nat.cast_one (R := ZMod N), root, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π / N)
  rw [Real.norm_of_nonneg (by positivity)] at h
  push_cast at h
  rw [Nat.cast_one, mul_one, show 2 * (π : ℂ) * _ / _ = Complex.I * (2 * π / N) by ring]
  exact h.trans (div_le_div_of_nonneg_right (by rarith [Real.pi_le_four]) (by positivity))

private lemma low_step (h : 4 ∣ N) : 2 ≤ N * ‖root (1 : ZMod N) - 1‖ := by
  let d := ‖root (1 : ZMod N) - 1‖
  have step (n : ℕ) : ‖root (n : ZMod N) - 1‖ ≤ n * d := by
    induction n with
    | zero => simp [root_zero]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, root_add, add_mul, one_mul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (root (1 : ZMod N)) _).trans
        (add_le_add ?_ le_rfl)
      rw [← sub_one_mul, norm_mul, norm_root, mul_one]
      exact ih
  have := step (N / 4 + N / 4)
  rw [Nat.cast_add, root_add, quarter h, Complex.I_mul_I,
    show ‖(-1 : ℂ) - 1‖ = 2 by norm_num] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (norm_nonneg _))

private def ev (w : ZMod N → ℤ) : ℂ := ∑ j, root j * (w j : ℂ)

private lemma round (h : 4 ∣ N) (z : ℂ) (hz : ‖z‖ ≤ N) :
    ∃ w : ZMod N → ℤ, (∀ j, |w j| ≤ 2 * N) ∧ ‖ev w - z‖ ≤ 2 := by
  let a := ⌊z.re⌋
  let b := ⌊z.im⌋
  have bound (x : ℝ) (hx : |x| ≤ N) : |⌊x⌋| ≤ (N : ℤ) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨Int.le_floor.mpr (by simpa), by exact_mod_cast (Int.floor_le x).trans h₂⟩
  let q : ZMod N := (N / 4 : ℕ)
  let w j := (if j = 0 then a else 0) + if j = q then b else 0
  refine ⟨w, fun j => ?_, ?_⟩
  · have ha : |a| ≤ (N : ℤ) := bound _ ((Complex.abs_re_le_norm _).trans hz)
    have hb : |b| ≤ (N : ℤ) := bound _ ((Complex.abs_im_le_norm _).trans hz)
    rw [two_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · split
      · exact ha
      · simp
    · split
      · exact hb
      · simp

  · have eq : ev w = (a : ℂ) + Complex.I * (b : ℂ) := by
      simp [ev, w, mul_add, mul_ite, sum_add_distrib, root_zero, q, quarter h]
    rw [eq, norm_sub_rev]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have err (x : ℝ) : |x - (⌊x⌋:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact (Int.fract_lt_one x).le
    simpa [a, b] using (add_le_add (err z.re) (err z.im)).trans (show (1 : ℝ) + 1 ≤ 2 by norm_num)

private lemma ev_step (w v : ZMod N → ℤ) :
    ev (fun j => w j + (v (j - 1) - v j)) = ev w + (root (1 : ZMod N) - 1) * ev v := by
  unfold ev
  simp only [Int.cast_add, Int.cast_sub, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    sub_mul, one_mul]
  rw [mul_sum]
  congr 2
  symm
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun j => by
    rw [show (Equiv.addRight 1) j = j + 1 from rfl, root_add, add_sub_cancel_right]
    rw [← mul_assoc, mul_comm (root (1 : ZMod N))])

private lemma expand (h : 4 ∣ N) (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ N) :
    ∃ w : ZMod N → ℤ, (∀ j, |w j| ≤ 4 ^ k * N) ∧
      ‖ev w - z‖ ≤ N * (8 / (N : ℝ)) ^ k := by
  induction k generalizing z with
  | zero =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simpa [ev] using hz
  | succ k ih =>
    obtain ⟨w, bw, rw⟩ := round h z hz
    let r := root (1 : ZMod N) - 1
    have hr : r ≠ 0 := fun he => by
      have : (2 : ℝ) ≤ N * ‖r‖ := low_step h
      rw [he, norm_zero, mul_zero] at this
      norm_num at this
    let y := (z - ev w) / r
    have hy : ‖y‖ ≤ N := by
      unfold y
      rw [norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.mpr hr)]
      exact rw.trans (low_step h)
    obtain ⟨v, bv, rv⟩ := ih y hy
    refine ⟨fun j => w j + (v (j - 1) - v j), fun j => ?_, ?_⟩
    · refine (abs_add_le ..).trans ((add_le_add (bw _) ((abs_sub ..).trans
        (add_le_add (bv _) (bv _)))).trans ?_)
      rw [pow_succ, mul_right_comm _ 4 (N : ℤ)]

      have : (N : ℤ) ≤ 4 ^ k * N :=
        le_mul_of_one_le_left (Int.natCast_nonneg _) (one_le_pow₀ (by decide))
      omega
    · have : r * y = z - ev w := mul_div_cancel₀ _ hr
      rw [ev_step, show ev w + r * ev v - z = r * (ev v - y) by
        rw [mul_sub, this]; ring, norm_mul, pow_succ', mul_left_comm (N : ℝ)]
      exact mul_le_mul high_step rv (norm_nonneg _) (by positivity)

private lemma balance (Y : Type) [Fintype Y] (he : Even (Fintype.card Y))
    (a : ℤ) (ha : 2*|a| ≤ Fintype.card Y) :
    ∃ f : Y → ℂ, (∀ y, f y = 1 ∨ f y = -1) ∧ ∑ y, f y = 2 * (a : ℂ) := by
  obtain ⟨n, hn⟩ := he
  let b := ((n : ℤ) + a).toNat
  have := le_abs_self a
  have := neg_le_abs a
  have hb : b ≤ (univ : Finset Y).card := by rw [card_univ]; unfold b; omega
  obtain ⟨s, _, _, hs⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hb
  refine ⟨fun y => (if y ∈ s then 2 else 0) - 1, fun y => ?_, ?_⟩
  · dsimp; split <;> norm_num
  · have h : (b : ℤ) = n + a := by unfold b; omega
    rw [sum_sub_distrib, Fintype.sum_extend_by_zero, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, hs, hn]
    have : (b : ℂ) = n + a := by exact_mod_cast h
    rw [this]
    push_cast
    ring

abbrev Slot (N : ℕ) := ZMod N × ZMod N

private def value (f : ZMod N → Slot N → ℂ) : ℂ :=
  ∑ a, ∑ y, root a * f a y

private theorem slots (h : 4 ∣ N) (k : ℕ) (budget : 2 * 4 ^ k ≤ N)
    (z : ℂ) (hz : ‖z‖ ≤ N) :
    ∃ f : ZMod N → Slot N → ℂ, (∀ a y, f a y = 1 ∨ f a y = -1) ∧
      ‖value f - z‖ ≤ 2 * (N * (8 / (N : ℝ)) ^ k) ∧
      (z = 0 → value f = 0) := by
  obtain ⟨w, b, r, e⟩ : ∃ w : ZMod N → ℤ, (∀ j, |w j| ≤ 4 ^ k * N) ∧
      ‖ev w - z / 2‖ ≤ N * (8 / (N : ℝ)) ^ k ∧ (z = 0 → ev w = 0) := by
    by_cases he : z = 0
    · subst z
      refine ⟨fun _ => 0, fun _ => ?_, ?_, ?_⟩
      · rw [abs_zero]; positivity
      · simpa [ev] using (show (0 : ℝ) ≤ N * (8 / (N : ℝ)) ^ k by positivity)
      · simp [ev]
    · obtain ⟨w, b, r⟩ := expand h k (z / 2) (by
        rw [norm_div, Complex.norm_ofNat]
        exact (half_le_self (norm_nonneg _)).trans hz)
      exact ⟨w, b, r, fun h => (he h).elim⟩

  have hc : Fintype.card (Slot N) = N * N := by rw [Fintype.card_prod, ZMod.card]
  have he : Even (Fintype.card (Slot N)) := by
    rw [hc, even_iff_two_dvd]
    exact dvd_mul_of_dvd_left (dvd_trans (by decide) h) N
  have cost a : 2 * |w a| ≤ Fintype.card (Slot N) := by
    rw [hc, Int.natCast_mul]
    refine (mul_le_mul_of_nonneg_left (b a) (by decide)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast budget) (by positivity)
  choose f hf sf using (fun a => balance (Slot N) he (w a) (cost a))
  have q : value f = 2 * ev w := by
    rw [value, ev, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, sf, mul_left_comm]
  refine ⟨f, hf, ?_, fun h => by rw [q, e h, mul_zero]⟩
  rw [q, show 2 * ev w - z = 2 * (ev w - z / 2) by ring, norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left r (by norm_num)

abbrev Selector (N : ℕ) := ZMod N × ZMod N × Slot N

/-- The table accessed in signing. Each entry gives a sign and a low Walsh index. -/
structure Sheet (T : Type) (m k N : ℕ) where
  mark : Selector N → ℂ
  sign : ∀ s, mark s = 1 ∨ mark s = -1
  row : Selector N → T → Frequency m
  low : ∀ s t, row s t ∈ small _ k

variable {k : ℕ}

def Sheet.eval (q : Sheet T m k N) (c : Code m D) (d : T → D) : ℂ :=
  ∑ s, root s.2.1 * (q.mark s * W (q.row s) (c.enc ∘ d))

omit [DecidableEq T] in
lemma Sheet.spectrum (q : Sheet T m k N) (c : Code m D) :
    Low c k (q.eval c) := by
  unfold Sheet.eval
  exact .sum fun s _ => .scale _ (.scale _ (.atom (q.row s) (q.low s)))

def loss (N k : ℕ) : ℝ := N * (2 * (N * (8 / (N : ℝ)) ^ k))

omit [DecidableEq T] in
private lemma arrange (c : Code m D)
    (h : 4 ∣ N) (budget : 2 * 4 ^ k ≤ N)
    (a : ZMod N → T → Frequency m) (ha : ∀ i t, a i t ∈ small _ k)
    (g : ZMod N → ℂ) (hg : ∀ i, ‖g i‖ ≤ N) :
    ∃ q : Sheet T m k N, (∀ d, ‖q.eval c d - ∑ i, g i * W (a i) (c.enc ∘ d)‖ ≤ loss N k)
      ∧ ((∀ i, g i = 0) → ∀ d, q.eval c d = 0) := by

  choose f hf err ex using (fun i => slots h k budget (g i) (hg i))
  let q : Sheet T m k N :=
    ⟨fun s => f s.1 s.2.1 s.2.2, fun _ => hf .., fun s => a s.1, fun _ => ha _⟩
  have form d : q.eval c d = ∑ i, value (f i) * W (a i) (c.enc ∘ d) := by
    rw [Sheet.eval, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, value, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => (mul_assoc ..).symm
  refine ⟨q, fun d => ?_, fun h d => ?_⟩
  · rw [form, ← sum_sub_distrib]
    have each i : ‖value (f i) * W (a i) (c.enc ∘ d) -
        g i * W (a i) (c.enc ∘ d)‖ ≤ 2 * (N * (8 / (N : ℝ)) ^ k) := by
      rw [← sub_mul, norm_mul, norm_W, mul_one]
      exact err _
    simpa [loss, ZMod.card] using norm_sum_le_of_le univ (fun i _ => each i)
  · rw [form]
    exact sum_eq_zero fun i _ => by rw [ex i (h i), zero_mul]

theorem table (c : Code m D)
    (h : 4 ∣ N) (budget : 2 * 4 ^ k ≤ N)
    (rows : ((m + 3) ^ k) ^ Fintype.card T ≤ N)
    (f : (T → D) → ℂ) (hf : ∀ d, ‖f d‖ ≤ N) :
    ∃ q : Sheet T m k N, (∀ d, ‖q.eval c d - c.proj k f d‖ ≤ loss N k) ∧
      ((∀ d, f d = 0) → ∀ d, q.eval c d = 0) := by
  obtain ⟨e⟩ : Nonempty (band m T k ↪ ZMod N) := Embedding.nonempty_of_card_le (by
    rw [ZMod.card, Fintype.card_coe]
    exact (card_band_all k).trans rows)
  let a := extend e (fun i => i.val) (fun _ => 0)
  let g := extend e (fun i => c.coeff f i) (fun _ => 0)
  have ha i t : a i t ∈ small _ k := by
    by_cases h : ∃ y, e y = i
    · obtain ⟨j, rfl⟩ := h
      rw [show a (e j) = j.val from e.injective.extend_apply ..]
      exact Fintype.mem_piFinset.mp j.prop _
    rw [show a i = 0 from extend_apply' _ _ _ h]
    exact small_zero _
  have eg j : g (e j) = c.coeff f j := e.injective.extend_apply ..
  have zero i (h : i ∉ Set.range e) : g i = 0 := extend_apply' _ _ _ h
  have hg i : ‖g i‖ ≤ N := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      rw [eg]
      exact c.coeff_bound hf _
    rw [zero _ h, norm_zero]; positivity

  obtain ⟨q, hq, ex⟩ := arrange c h budget a ha g hg
  refine ⟨q, fun d => ?_, fun hf => ex (fun i => ?_)⟩
  · suffices c.proj k f d = ∑ i, g i * W (a i) (c.enc ∘ d) by
      rw [this]
      exact hq d
    rw [Code.proj, ← sum_attach]
    exact Fintype.sum_of_injective e e.injective _ _
      (fun i h => by rw [zero _ h, zero_mul])
      (fun j => by rw [eg, show a (e j) = j.val from e.injective.extend_apply ..])
  · by_cases h : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      rw [eg]
      simp [Code.coeff, hf, av]
    exact zero _ h
end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs
