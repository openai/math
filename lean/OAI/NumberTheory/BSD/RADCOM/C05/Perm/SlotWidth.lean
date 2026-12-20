module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Layout
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.DiscreteCompare

/-!
# Lower bound on width in the slot experiment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open Finset
variable {n g h D : ℕ}
local notation "P" => Slots g h
local notation "R" => (Fintype.card P : ℝ)
local notation "F" => (count g h : ℝ)
local notation "I" => Positions g h

/-- Bit board. -/
abbrev Board (n g h : ℕ) := Slots g h × Fin n → ZMod 2

variable (L : Layout n g h D) (x y : Board n g h)

/-- Raw dot product. -/
def rawSlot (p : P) (i : Fin D) : ℝ :=
  ∑ t, signVal (x (p,t)) * signVal (y (L.π i p,t))

/-- Normalized charge for each slot. -/
def slot (p : P) (i : Fin D) : ℝ :=
  rawSlot L x y p i / (√F * √n)

def diffCount (p q : P) :=
  (univ.filter fun t => y (p,t) ≠ y (q,t)).card

theorem expect_pair {J : Type} [Fintype J] (e : J ≃ J) (f : J → ℝ) :
    (𝔼 z, f z) = 𝔼 z, (f z + f (e z))/2 := by
  rw [← expect_div, expect_add_distrib,
    Fintype.expect_equiv e (fun z => f (e z)) f (fun _ => rfl)]
  ring

theorem expect_power_diff {p q : P} (ne : p ≠ q) :
    (𝔼 y : Board n g h, (1/2 : ℝ) ^ diffCount y p q) = (3/4)^n := by
  let f (z : Board n g h) t : ℝ := if z (p,t) ≠ z (q,t) then 1/2 else 1
  have step (s : Finset (Fin n)) :
      (𝔼 z, ∏ t ∈ s, f z t) = (3/4)^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      let flip : Board n g h := fun k => if k = (p,t) then 1 else 0
      rw [expect_pair (Equiv.addRight flip), card_insert_of_notMem ht,
        pow_succ', ← ih, mul_expect]
      refine expect_congr rfl fun z _ => ?_
      have st : ∏ i ∈ s, f (z+flip) i = ∏ i ∈ s, f z i :=
        prod_congr rfl fun i hi => by
          simp [f, flip, ne_of_mem_of_not_mem hi ht]
      have sf : f z t + f (z+flip) t = 3/2 := by
        rcases eq_zero_or_one (z (p,t)) with a|a <;>
          rcases eq_zero_or_one (z (q,t)) with b|b <;>
          norm_num [f, flip, a, b, ne.symm, show (1:ZMod 2)+1 = 0 by decide]
      rw [prod_insert ht, prod_insert ht, Equiv.coe_addRight, st, ← add_mul, sf]
      ring
  simpa only [f, ← prod_filter, prod_const, diffCount, card_univ, Fintype.card_fin] using step univ

def loss (p q : P) : ℝ :=
  if p = q then 0 else 2 ^ bits n * (1/2)^diffCount y p q

theorem loss_nonneg (p q) : 0 ≤ loss y p q := by
  unfold loss
  split <;> positivity

/-- Charge pairs of possible outputs at each slot that fail to be well
separated in y. -/
def debt (p : P) : ℝ :=
  ∑ a, ∑ b, loss y (L.read p a) (L.read p b)

theorem debt_nonneg (p : P) : 0 ≤ debt L y p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => loss_nonneg ..

theorem debt_ge (p : P) (i j) :
    loss y (L.π i p) (L.π j p) ≤ debt L y p := by
  rw [← L.spec, ← L.spec]
  unfold debt
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => loss_nonneg ..)
    (mem_univ (L.label i p)))
  exact single_le_sum (fun _ _ => loss_nonneg _ _ _) (mem_univ (L.label j p))

theorem debt_expect (p : P) : (𝔼 y, debt L y p) ≤ 1/16 := by
  have k (s t : P) : (𝔼 y : Board n g h, loss y s t) ≤ 2 ^ bits n * (3/4)^n := by
    by_cases e : s = t
    · simp [loss,e]; positivity
    · simp only [loss, ite_eq_right e, ← mul_expect, expect_power_diff e]
      exact le_rfl
  have c : Fintype.card (Fin (nbits n) → ZMod 2) = 2^(8 * bits n) := card_label n
  simp only [debt, expect_sum_comm]
  apply (sum_le_sum fun a _ => sum_le_sum fun b _ => k _ _).trans
  simp only [sum_const, card_univ, c, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ 2^(8*bits n) * (2^(8*bits n) * (2^bits n * (3/4)^(64*bits n))) := by
        have pwr : (3/4:ℝ)^n ≤ (3/4)^(64*bits n) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (bits_le n)
        gcongr
    _ = (2^17*(3/4)^64 : ℝ) ^ bits n := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; ring
    _ ≤ (1/16 : ℝ) ^ bits n := by gcongr; norm_num
    _ ≤ 1/16 := by
        have b : 1 ≤ bits n := le_trans (by have := L.large; omega) L.bits_ge
        simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) b

theorem debt_local (p : P) (i j) :
    (if L.π i p = L.π j p then 0 else (bits n:ℝ)) ≤
      diffCount y (L.π i p) (L.π j p) + bits n * debt L y p := by
  have dp := debt_nonneg L y p
  split
  · positivity
  · rename_i ne
    rcases le_total (bits n) (diffCount y (L.π i p) (L.π j p)) with ge|lt
    · exact le_add_of_le_of_nonneg (by exact_mod_cast ge) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      apply le_mul_of_one_le_right (by positivity)
      refine le_trans ?_ (debt_ge L y p i j)
      rw [loss, ite_eq_right ne, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        one_mul]
      gcongr; norm_num

def probes (z : P × Fin n) (i : Fin D) : ZMod 2 := y (L.π i z.1,z.2)

theorem separates (good : ∑ p, debt L y p ≤ R/8) :
    Discrete.Separates (probes L y) univ
      (1/1024 * Fintype.card (P × Fin n)) := by
  intro i j ne
  have ct :
      (univ.filter fun z => probes L y z i ≠ probes L y z j).card =
        ∑ p, diffCount y (L.π i p) (L.π j p) := by
    simp_rw [diffCount, card_filter, Fintype.sum_prod_type, probes]
  rw [ct, Fintype.card_prod, Fintype.card_fin]
  push_cast
  have loc (p) :
      (if L.π i p ≠ L.π j p then (bits n:ℝ) else 0) ≤
        diffCount y (L.π i p) (L.π j p) + bits n * debt L y p := by
    simpa using debt_local L y p i j
  have hs := sum_le_sum (s := univ) fun p _ => loc p
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hs
  have f := (Nat.cast_le (α := ℝ)).mpr (L.far ne)
  have b := (Nat.cast_le (α := ℝ)).mpr L.bits_lower
  push_cast at f b
  have nz : (0:ℝ) ≤ bits n := by positivity
  linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ R by positivity),
    mul_le_mul_of_nonneg_left good nz, mul_le_mul_of_nonneg_right f nz]

variable [NeZero n] [NeZero g] [NeZero h]
variable {W : (Fin D → ℝ) → ℝ}

theorem slot_scale :
    (√F * √n) • ∑ p, slot L x y p =
      ∑ z, signVal (x z) • signVec (probes L y z) := by
  have fp : 0 < count g h := NeZero.pos _
  have np : 0 < n := NeZero.pos _
  rw [smul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  ext i
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, slot]
  rw [mul_div_cancel₀ _ (by positivity)]
  rfl

theorem width_slot_single (hw : Discrete.Width W) (a : Fin D → ZMod 2)
    (good : ∑ p, debt L y p ≤ R/8) :
    2 * (W (signVec a) / 10^10) ≤
      𝔼 x, W (∑ p, slot L x y p) := by
  have fp : 0 < count g h := NeZero.pos _
  have np : 0 < n := NeZero.pos _
  have q := hw.compare (by norm_num) (by norm_num) (separates L y good) a
  apply le_of_mul_le_mul_left _ (show 0 < √F * √n by positivity)
  rw [mul_expect]
  have scale (x) :
      √F * √n * W (∑ p, slot L x y p) =
        W (∑ z, signVal (x z) • signVec (probes L y z)) := by
    rw [← slot_scale, hw.smul, abs_of_pos (by positivity)]
  simp_rw [scale]
  refine le_trans ?_ q
  have e : √F * √n ≤ 2 * √(Fintype.card (P × Fin n)) := by
    rw [Fintype.card_prod, Fintype.card_fin, count, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [← sqrt_mul (by positivity), mul_assoc, sqrt_mul (by positivity : (0:ℝ) ≤ 2)]
    gcongr
    exact sqrt_le_iff.mpr (by norm_num)
  have wa := hw.nonneg (signVec a)
  linarith [mul_le_mul_of_nonneg_right e wa,
    mul_nonneg wa (sqrt_nonneg (Fintype.card (P × Fin n) : ℝ))]

theorem width_slot (hw : Discrete.Width W) (a : Fin D → ZMod 2) :
    W (signVec a) / 10^10 ≤ 𝔼 y, 𝔼 x, W (∑ p, slot L x y p) := by
  let c := W (signVec a) / 10^10
  have cp : 0 ≤ c := div_nonneg (hw.nonneg _) (by positivity)
  have rp : 0 < R := by exact_mod_cast Fintype.card_pos
  have h (y) : R * (2*c) ≤
      R * (𝔼 x, W (∑ p, slot L x y p)) + (∑ p, debt L y p) * (16*c) := by
    by_cases good : ∑ p, debt L y p ≤ R/8
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (width_slot_single L y hw a good) rp.le)
        (mul_nonneg (sum_nonneg fun _ _ => debt_nonneg ..) (by positivity))
    · apply le_add_of_nonneg_of_le (mul_nonneg rp.le (expect_nonneg fun _ _ => hw.nonneg _))
      linarith [mul_le_mul_of_nonneg_right (not_le.mp good).le cp]
  have q := expect_le_expect (s := univ) fun y _ => h y
  rw [expect_const univ_nonempty, expect_add_distrib, ← mul_expect,
      ← expect_mul, expect_sum_comm] at q
  have d := sum_le_sum (s := univ) fun p _ => debt_expect L p
  rw [sum_const, card_univ, nsmul_eq_mul] at d
  apply le_of_mul_le_mul_left _ rp
  change R * c ≤ _
  linarith [mul_le_mul_of_nonneg_right d cp]


omit [NeZero n] [NeZero g] [NeZero h]

def fullCharge (s : Select g h) (z : Fin n → Signs I) (i : Fin D) : ℝ :=
  pooled (L.finalPerm s i) z / √n

def restrict (z : Fin n → Signs I) : Board n g h × Board n g h :=
  (fun p => (z p.2).1 (sides (.inl p.1)), fun p => (z p.2).2 (sides (.inr p.1)))

/-- Elementary averaging for surjective affine maps. -/
theorem expect_uniform {J K : Type} [Fintype J] [Fintype K] [Nonempty J] [AddGroup K]
    (f : J → K) (h : ∀ d : K, ∃ e : J ≃ J, ∀ x, f (e x) = f x + d) (r : K → ℝ) :
    (𝔼 x, r (f x)) = 𝔼 k, r k := by
  calc
    _ = 𝔼 d, 𝔼 x, r (f x + d) := by
      have step (d) : (𝔼 x, r (f x + d)) = 𝔼 x, r (f x) := by
        obtain ⟨e,he⟩ := h d
        exact Fintype.expect_equiv e _ _ fun x => congrArg r (he x).symm
      simp_rw [step]
      rw [expect_const univ_nonempty]
    _ = _ := by
      rw [expect_comm]
      have step (x) : (𝔼 d, r (f x + d)) = 𝔼 k, r k :=
        Fintype.expect_equiv (Equiv.addLeft (f x)) _ _ fun _ => rfl
      simp_rw [step]
      rw [expect_const univ_nonempty]

theorem expect_restrict (r : Board n g h → Board n g h → ℝ) :
    (𝔼 z, r (restrict z).1 (restrict z).2) = 𝔼 y, 𝔼 x, r x y := by
  conv_rhs => rw [expect_comm, ← expect_product', univ_product_univ]
  refine expect_uniform restrict ?_ (fun d => r d.1 d.2)
  intro d
  let v : Fin n → Signs I := fun t =>
    (fun i => Sum.elim (fun p => d.1 (p,t)) 0 (sides.symm i),
     fun i => Sum.elim 0 (fun p => d.2 (p,t)) (sides.symm i))
  exact ⟨Equiv.addRight v, fun z => by ext <;> simp [restrict,v]⟩

def term (s : Select g h) (z : Fin n → Signs I) (i : Fin D) (k : I) : ℝ :=
  (∑ t, signVal ((z t).1 k) * signVal ((z t).2 (L.finalPerm s i k))) / (√F * √n)

theorem fullCharge_eq (s z i) :
    fullCharge L s z i = ∑ k, term L s z i k := by
  unfold fullCharge pooled single slope term
  simp only [Positions, Fintype.card_fin, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_assoc, mul_inv]

def toggle (s : Select g h) : Fin n → Signs I :=
  fun _ => (fun k => Sum.elim (fun p => if p ∈ selected s then 0 else 1)
    (fun _ => 1) (sides.symm k), 0)

theorem term_toggle (s z i k) :
    term L s (z + toggle s) i (sides k) =
      signVal (Sum.elim (fun p => if p ∈ selected s then 0 else 1) (fun _ => 1) k)
        * term L s z i (sides k) := by
  unfold term
  rw [← mul_div_assoc, mul_sum]
  refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
  simp [toggle, signVal_add]
  ring

theorem charge_toggle (s) (z : Fin n → Signs I) :
    fullCharge L s z + fullCharge L s (z + toggle s) =
      (2:ℝ) • ∑ p ∈ selected s, slot L (restrict z).1 (restrict z).2 p := by
  ext i
  rw [Pi.add_apply, fullCharge_eq, fullCharge_eq, ← sum_add_distrib,
      ← Equiv.sum_comp sides, Fintype.sum_sum_type]
  simp_rw [term_toggle]
  simp only [Sum.elim_inl, Sum.elim_inr, signVal_one, neg_one_mul, add_neg_cancel, sum_const_zero,
    add_zero, Pi.smul_apply, smul_eq_mul, sum_apply]
  rw [mul_sum]
  conv_rhs =>
    rw [show selected s = univ.filter (· ∈ selected s) by ext; simp, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ selected s
  · rw [ite_eq_left hp, ite_eq_left hp, signVal_zero, one_mul, ← two_mul]
    simp [term,slot,rawSlot,restrict,L.finalPerm_sides,flipSelected,hp]
  · simp [hp]

/-- Width on selected slots is retained by final permutations, by flipping
the x signs outside those slots. -/
theorem width_full (hw : Discrete.Width W) (s) :
    (𝔼 y, 𝔼 x, W (∑ p ∈ selected s, slot L x y p)) ≤
      𝔼 z, W (fullCharge L s z) := by
  rw [← expect_restrict (fun x y => W (∑ p ∈ selected s, slot L x y p))]
  conv_rhs => rw [expect_pair (Equiv.addRight (toggle s))]
  apply expect_le_expect
  intro z _
  have h := hw.add (fullCharge L s z) (fullCharge L s (z + toggle s))
  rw [charge_toggle, hw.smul, abs_of_pos (by norm_num)] at h
  exact (le_div_iff₀' (by norm_num)).mpr h

end OAI.NumberTheory.BSD.RADCOM.Permutations
