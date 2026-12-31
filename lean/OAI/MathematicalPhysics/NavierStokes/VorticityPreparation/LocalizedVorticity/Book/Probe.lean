module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.MatrixPacketOperations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Probing address bits

The CRT step in dyadic routing (Paper I "Applying matrices stored
in arrays of packets"). We can permute lanes controlled by the residue
of a fine-lattice coordinate modulo any small positive integer. We want
a permutation controlled by a rectangular address mask, even if
extracting a high address bit.

As in the paper we branch reversibly using lane labels. Here we use a
shortcut with more scratch lanes (polynomial in address width):

* Approximate x / 2^(j+1) mod one to **constant** precision from small
  residues on x, by *adding* their contributions mod a small modulus.
  We do this with a simple version of CRT, representing a very small
  fraction as an integer combination of small-denominator fractions.
* This estimate determines the bit at j given the bit at j-1. That means
  extracting a bit uses a short composition of maps on Bool, each available
  cheaply.
* Boolean maps compose particularly easily by a constant-depth formula:
  the final bit is an XOR of ANDs.
* These XOR and AND gates (and conjunctions of extracted-bit tests)
  just require counts on small moduli. Implement by reversible computation
  of counts in registers stored in the lane labels.
-/

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Book.Probe

open Equiv

/-- w: cube width in bits; m: shift from sites to the fine lattice. -/
structure Param where
  w : ℕ
  m : ℕ

variable {X Y S T : Type} {n t : ℕ}

def Param.k (p : Param) := p.w + p.m + 10
def Param.limit (p : Param) := 2 * p.k + 1

def fine (p : Param) (x : ℤ) := 2 ^ p.m * x

/-- Depends on one residue. -/
def Local (p : Param) (f : Site → T) : Prop :=
  ∃ i : Axis, ∃ r : ℕ, 0 < r ∧ r ≤ p.limit ∧
    ∀ x y, fine p (x i) % r = fine p (y i) % r → f x = f y

variable {p : Param}

theorem Local.comp (g : T → S) {f : Site → T} (h : Local p f) :
    Local p (g ∘ f) :=
  let ⟨i, r, h₁, h₂, h₃⟩ := h
  ⟨i, r, h₁, h₂, fun x y h => congrArg g (h₃ x y h)⟩

/-- Implementable by a short word of elementary permutations. -/
inductive Word (p : Param) : ℕ → (Site → Perm X) → Prop
  | nil : Word p 0 1
  | one {f} : Local p f → Word p 1 f
  | seq {n f t g} : Word p n f → Word p t g → Word p (n + t) (g * f)
  | le {n t f} : Word p n f → n ≤ t → Word p t f

namespace Word

theorem const (e : Perm X) : Word p 1 (fun _ => e) :=
  .one ⟨0, 1, by decide, by unfold Param.limit; omega, fun _ _ _ => rfl⟩

theorem inv {f : Site → Perm X} (h : Word p n f) : Word p n f⁻¹ := by
  induction h with
  | nil => rw [inv_one]; exact .nil
  | one h => exact .one (h.comp Inv.inv)
  | seq _ _ ih ig => rw [add_comm, mul_inv_rev]; exact ig.seq ih
  | le _ h ih => exact ih.le h

theorem left {f : Site → Perm X} (h : Word p n f) :
    Word p n (fun x => (f x).prodCongr (Equiv.refl Y)) := by
  induction h with
  | nil => exact .nil
  | one h => exact .one (h.comp (fun e : Perm X => e.prodCongr (Equiv.refl Y)))
  | seq _ _ ih ig => exact ih.seq ig
  | le _ h ih => exact ih.le h

end Word

/-- Computable from a register initially zero. -/
def Reads (p : Param) (S : Type) [Zero S] (n : ℕ) (f : Site → X) : Prop :=
  ∃ g : Site → Perm S, Word p n g ∧
    ∃ out : S → X, ∀ x, Cube p.w x → out (g x 0) = f x

namespace Reads

variable [Zero S] {f : Site → X}

theorem le (h : Reads p S n f) (hlt : n ≤ t) : Reads p S t f :=
  let ⟨g, w, o⟩ := h
  ⟨g, w.le hlt, o⟩

theorem via (h : Reads p S n f) (a : X → Y) {b : Site → Y}
    (ha : ∀ x, Cube p.w x → a (f x) = b x) : Reads p S n b :=
  let ⟨g, w, o, e⟩ := h
  ⟨g, w, a ∘ o, fun x hx => (congrArg a (e x hx)).trans (ha x hx)⟩

theorem map (h : Reads p S n f) (a : X → Y) : Reads p S n (fun x => a (f x)) :=
  h.via a (fun _ _ => rfl)

/-- Compute, act by a permutation on a second register, uncompute. -/
theorem control (h : Reads p S n f) (e : X → Perm Y) :
    ∃ g : Site → Perm (S × Y), Word p (2 * n + 1) g ∧
      ∀ x, Cube p.w x → ∀ y, g x (0, y) = (0, e (f x) y) := by
  obtain ⟨r, w, o, ho⟩ := h
  let a : Perm (S × Y) :=
    { toFun := fun (s, y) => (s, e (o s) y)
      invFun := fun (s, y) => (s, (e (o s)).symm y)
      left_inv := by rintro ⟨s, y⟩; simp
      right_inv := by rintro ⟨s, y⟩; simp }
  rw [show 2 * n + 1 = n + 1 + n by omega]
  refine ⟨_, (w.left.seq (.const a)).seq w.inv.left, fun x hx y => ?_⟩
  change ((r x).symm (r x 0), e (o (r x 0)) y) = _
  rw [symm_apply_apply, ho x hx]

end Reads

section
variable [AddCommGroup Y] {I : Type} [Fintype I]

/-- Reversible sum onto an accumulator (at a fixed label). -/
theorem Word.sums (a : X → Y → S) (b : I → Site → X → Y)
    (h : ∀ i, ∃ r : Site → Perm S, Word p n r ∧
      ∀ x, Cube p.w x → ∀ l y, r x (a l y) = a l (y + b i x l)) :
    ∃ r : Site → Perm S, Word p (n * Fintype.card I) r ∧
      ∀ x, Cube p.w x → ∀ l, r x (a l 0) = a l (∑ i, b i x l) := by
  classical
  have go (t : Finset I) :
      ∃ r : Site → Perm S, Word p (n * t.card) r ∧
        ∀ x, Cube p.w x → ∀ l, r x (a l 0) = a l (∑ i ∈ t, b i x l) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, mul_zero]
      exact ⟨1, .nil, fun _ _ _ => by rw [Finset.sum_empty]; rfl⟩
    | @insert i t hi ih =>
      obtain ⟨r, w, e⟩ := ih
      obtain ⟨s, v, d⟩ := h i
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one]
      refine ⟨_, w.seq v, fun x hx l => ?_⟩
      change s x (r x (a l 0)) = _
      rw [e x hx, d x hx, Finset.sum_insert hi, add_comm]
  exact go Finset.univ

namespace Reads

variable [Zero S]

theorem of_local {b : I → Site → Y} (h : ∀ i, Local p (b i)) :
    Reads p Y (Fintype.card I) (fun x => ∑ i, b i x) := by
  obtain ⟨r, w, e⟩ := Word.sums (fun _ : Unit => id) (fun i x _ => b i x)
    (fun i => ⟨_, .one ((h i).comp Equiv.addRight), fun _ _ _ _ => rfl⟩)
  rw [one_mul] at w
  exact ⟨r, w, id, fun x hx => e x hx ()⟩

theorem sum {b : I → Site → Y} (h : ∀ i, Reads p S n (b i)) :
    Reads p (S × Y) ((2 * n + 1) * Fintype.card I) (fun x => ∑ i, b i x) := by
  obtain ⟨r, w, e⟩ := Word.sums (fun (_ : Unit) y => ((0 : S), y)) (fun i x _ => b i x)
    (fun i => let ⟨r, w, e⟩ := (h i).control Equiv.addRight; ⟨r, w, fun x hx _ => e x hx⟩)
  exact ⟨r, w, Prod.snd, fun x hx => congrArg Prod.snd (e x hx ())⟩

end Reads

open Classical in
def miss (P : Prop) : ℕ := if P then 0 else 1

theorem counted {q : ℕ} (hq : Fintype.card I < q) (b : I → Prop) :
    (∑ i, (miss (b i) : ZMod q)) = 0 ↔ ∀ i, b i := by
  classical
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff]
  have hs : (∑ i, miss (b i)) ≤ Fintype.card I := by
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => ?_)).trans ?_
    · unfold miss; split <;> decide
    · simp
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (hs.trans_lt hq), Finset.sum_eq_zero_iff]
  simp [miss]

/-- Count violations; no modular wrap. -/
theorem Reads.conjunction [Zero S] {q : ℕ} (hq : Fintype.card I < q)
    {b : I → Site → Prop} (h : ∀ i, Reads p S n (b i)) :
    Reads p (S × ZMod q) ((2 * n + 1) * Fintype.card I) (fun x => ∀ i, b i x) := by
  exact (Reads.sum fun i => (h i).map (fun P => (miss P : ZMod q))).via (· = 0)
    (fun _ _ => propext (counted hq _))

end

/-! ## Composing Boolean maps

Each map is affine mod 2. Compose: the term from the constant
coefficient of map i vanishes if any later map is constant.
-/

namespace Chain

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem step (f : Bool → Bool) (b : Bool) :
    bit (f b) = bit (f false) + if f false ≠ f true then bit b else 0 := by
  cases b <;> cases f false <;> cases f true <;> decide

def term (g : ℕ → Bool → Bool) (n i : ℕ) : Prop :=
  g i false ∧ ∀ k < n, i < k → g k false ≠ g k true

open Classical in
theorem eval (g : ℕ → Bool → Bool) (b : ℕ → Bool) (h₀ : b 0 = false)
    (hg : ∀ i, g i (b i) = b (i + 1)) (n : ℕ) :
    (∑ i ∈ Finset.range n, if term g n i then 1 else 0) = bit (b n) := by
  induction n with
  | zero => simp [h₀, bit]
  | succ n ih =>
    have last : term g (n + 1) n ↔ g n false :=
      ⟨And.left, fun h => ⟨h, fun k h₁ h₂ => by omega⟩⟩
    rw [Finset.sum_range_succ, ← hg, step, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp [last, bit]
    · split
      next h =>
        rw [← ih]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : term g (n + 1) i ↔ term g n i := by
          unfold term
          rw [Nat.forall_lt_succ_right]
          simp [h]
        simp only [hi]
      next h =>
        refine Finset.sum_eq_zero fun i hi => ite_eq_right fun ht =>
          h (ht.2 n (Nat.lt_succ_self _) (Finset.mem_range.mp hi))

end Chain

def gateTime (t n : ℕ) := (2 * t + 1) * n

def chainTime (t n : ℕ) := gateTime (gateTime t n) n

theorem Reads.chain [Zero S] (g : Site → ℕ → Bool → Bool)
    (hg : ∀ i, Reads p S t (fun x => g x i))
    (b : Site → ℕ → Bool) (hb : ∀ x, b x 0 = false)
    (h : ∀ x, Cube p.w x → ∀ i, g x i (b x i) = b x (i + 1))
    {q : ℕ} (hq : n < q) :
    Reads p ((S × ZMod q) × ZMod 2) (chainTime t n) (fun x => b x n) := by
  classical
  have htt (i : Fin n) :
      Reads p (S × ZMod q) (gateTime t n) (fun x => Chain.term (g x) n i.val) := by
    let P (k : Fin n) (f : Bool → Bool) : Prop :=
      (k = i → f false) ∧ (i < k → f false ≠ f true)
    have r := Reads.conjunction (I := Fin n) (q := q) (by simpa using hq)
      (fun k => (hg k.val).map (P k))
    rw [Fintype.card_fin] at r
    refine r.via id (fun x _ => propext ⟨?_, ?_⟩)
    · exact fun u => ⟨(u i).1 rfl, fun k hk => (u ⟨k, hk⟩).2⟩
    · exact fun u k => ⟨by rintro rfl; exact u.1, u.2 k.val k.isLt⟩
  have r := Reads.sum fun i => (htt i).map (fun P => if P then (1 : ZMod 2) else 0)
  rw [Fintype.card_fin] at r
  refine r.via (fun y => decide (y = 1)) (fun x hx => ?_)
  rw [Fin.sum_univ_eq_sum_range (fun i => if Chain.term (g x) n i then 1 else 0),
    Chain.eval _ (b x) (hb x) (h x hx)]
  cases b x n <;> decide

/-! ## A fraction identity

The n'th (negative) finite difference of 1/(j+1) is
n! / ((j+1)···(j+n+1)); in particular, it's small positive for
j ≥ n, and an integer combination of those reciprocals.
-/

private def frac : ℕ → ℕ → ℝ
  | 0, j => 1 / (j + 1)
  | n + 1, j => frac n j * ((n + 1) / ((j : ℝ) + n + 2))

private theorem frac_next (n j : ℕ) :
    frac n (j + 1) = frac n j * ((j + 1) / ((j : ℝ) + n + 2)) := by
  induction n with
  | zero =>
    rw [frac, frac]
    push_cast
    field_simp
    ring
  | succ n ih =>
    rw [frac, ih, frac]
    push_cast
    ring

private theorem frac_diff (n j : ℕ) :
    frac (n + 1) j = frac n j - frac n (j + 1) := by
  rw [frac, frac_next]
  field_simp
  ring

private theorem frac_size (n j : ℕ) (h : n ≤ j) :
    0 < frac n j ∧ frac n j ≤ 1 / 2 ^ n := by
  induction n with
  | zero =>
    rw [frac, pow_zero]
    exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    rw [frac, pow_succ, ← one_div_mul_one_div]
    have hn : (n : ℝ) ≤ j := by exact_mod_cast (show n ≤ j by omega)
    exact ⟨by positivity, mul_le_mul hu
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [hn]))
      (by positivity) (by positivity)⟩

private theorem frac_sum (N n j : ℕ) (h : j + n < N) :
    ∃ c : Fin N → ℤ, frac n j = ∑ i, c i / ((i.val : ℝ) + 1) := by
  induction n generalizing j with
  | zero =>
    let i : Fin N := ⟨j, by omega⟩
    refine ⟨fun k => if k = i then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single i, frac]
    · simp [i]
    · intro k _ hki; simp [hki]
    · simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih j (by omega)
    obtain ⟨d, hd⟩ := ih (j + 1) (by omega)
    refine ⟨c - d, ?_⟩
    rw [frac_diff, hc, hd, ← Finset.sum_sub_distrib]
    simp only [Pi.sub_apply, Int.cast_sub, sub_div]

/-- Approximate a frequency by a sum of frequencies with small
denominators. -/
private theorem approximate (p : Param) (α : ℝ) :
    ∃ c : Fin p.limit → ℤ,
      |α - ∑ i, c i / ((i.val : ℝ) + 1)| ≤ 1 / 2 ^ p.k := by
  obtain ⟨hf, hg⟩ := frac_size p.k p.k le_rfl
  obtain ⟨c, hc⟩ := frac_sum p.limit p.k p.k (by unfold Param.limit; omega)
  let q := ⌊α / frac p.k p.k⌋
  have hlo : (q : ℝ) * frac p.k p.k ≤ α :=
    (le_div_iff₀ hf).mp (Int.floor_le _)
  have hhi : α < ((q : ℝ) + 1) * frac p.k p.k :=
    (div_lt_iff₀ hf).mp (Int.lt_floor_add_one _)
  refine ⟨fun i => q * c i, ?_⟩
  simp only [Int.cast_mul, mul_div_assoc, ← Finset.mul_sum, ← hc]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  rw [add_mul, one_mul] at hhi
  exact (sub_lt_iff_lt_add'.mpr hhi).le.trans hg

/-! ## Rounded phases -/

def Param.bins (p : Param) := 100 * p.limit

private def tick (p : Param) (i : Fin p.limit) (c z : ℤ) : ℤ :=
  ⌊(p.bins : ℝ) * (fine p z) * c / ((i.val : ℝ) + 1)⌋

private theorem tick_local (i : Fin p.limit) (c : ℤ) (a : Axis) (b : ℤ) :
    Local p (fun x => (tick p i c (x a - b) : ZMod p.bins)) := by
  refine ⟨a, i.val + 1, Nat.succ_pos _, i.isLt, ?_⟩
  intro x y h
  have he : fine p (x a - b) ≡ fine p (y a - b) [ZMOD ↑(i.val + 1)] := by
    unfold fine
    rw [mul_sub, mul_sub]
    exact Int.ModEq.sub_right _ h
  obtain ⟨k, hk⟩ := he.dvd
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
  refine ⟨k * c, sub_eq_iff_eq_add'.mpr ?_⟩
  rw [tick, tick, ← Int.floor_add_intCast, sub_eq_iff_eq_add'.mp hk]
  congr 1
  push_cast
  field_simp

private theorem tick_sum (c : Fin p.limit → ℤ) (z : ℤ) :
    let b := (p.bins : ℝ)
    |fine p z * (∑ i, c i / ((i.val : ℝ) + 1)) -
      (∑ i, tick p i (c i) z : ℤ) / b| ≤ 1 / 100 := by
  intro b
  have hb : 0 < b := by unfold b Param.bins Param.limit; positivity
  apply (mul_le_mul_iff_right₀ hb).mp
  have hx (a : ℝ) : b * |a| = |b * a| := by rw [abs_mul, abs_of_pos hb]
  rw [hx, mul_sub, mul_div_cancel₀ _ hb.ne',
    ← mul_assoc, Finset.mul_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have piece (i : Fin p.limit) :
      |b * fine p z * (c i / ((i.val : ℝ) + 1)) - tick p i (c i) z| ≤ 1 := by
    rw [← mul_div_assoc, tick]
    unfold b
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  refine (Finset.sum_le_sum (fun i _ => piece i)).trans ?_
  simp [b, Param.bins]
  exact (le_of_eq (by ring))

private theorem phase (p : Param) (a : Axis) (b : Site) (hb : Cube p.w b)
    (d : ℝ) :
    ∃ h : Site → ℤ,
      Reads p (ZMod p.bins) p.limit (fun x => (h x : ZMod p.bins)) ∧
      ∀ x, Cube p.w x →
        |(↑(x a - b a) : ℝ) / d - h x / (p.bins : ℝ)| ≤ 1 / 32 := by
  obtain ⟨c, hc⟩ := approximate p ((1 / 2 ^ p.m) / d)
  refine ⟨fun x => ∑ i, tick p i (c i) (x a - b a), ?_, ?_⟩
  · have h := Reads.of_local fun i => tick_local (p := p) i (c i) a (b a)
    simpa using h
  intro x hx
  let z := x a - b a
  have hz : |z| ≤ 2 ^ p.w := by
    obtain ⟨_, _⟩ := hb a
    obtain ⟨_, _⟩ := hx a
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hf : |(fine p z : ℝ)| ≤ 2 ^ (p.w + p.m) := by
    unfold fine
    push_cast
    rw [abs_mul, pow_add, mul_comm, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) p.m)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity)
  have hid : (z : ℝ) / d = (fine p z : ℝ) * ((1 / 2 ^ p.m) / d) := by
    rw [← mul_div_assoc]
    congr 1
    unfold fine
    push_cast
    field_simp
  rw [hid]
  have h₁ := tick_sum c z
  have h₂ := mul_le_mul hf hc (abs_nonneg _) (by positivity)
  rw [← abs_mul, mul_sub] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add h₂ h₁).trans ?_)
  have : (2 : ℝ) ^ (p.w + p.m) * (1 / 2 ^ p.k) = 1 / 2 ^ 10 := by
    rw [Param.k, pow_add _ _ 10]
    field_simp
  rw [this]
  norm_num

private def prev : ℕ → ℤ → Bool
  | 0, _ => false
  | n + 1, z => digit n z

private def bias (b : Bool) : ℤ := if b then -1 else 1

/-- Add or subtract 1/4 before taking the floor, according to one
bit (is the fractional part low or high?). We get a robust floor:
we're now in the middle half of the unit interval. -/
private theorem biased (x : ℤ) (n : ℕ) :
    let z := x / (2 ^ n : ℝ) + bias (prev n x) / (4 : ℝ)
    ∃ k : ℤ, k + (1 / 4 : ℝ) ≤ z ∧ z < k + (3 / 4 : ℝ) ∧ decide (k % 2 = 1) = digit n x := by
  have gap :
      let v := 4 * (x % 2 ^ n) + bias (prev n x) * 2 ^ n
      2 ^ n ≤ v ∧ v < 3 * 2 ^ n := by
    cases n with
    | zero => simp [bias, prev]
    | succ n =>
      rw [digit_formula, pow_succ, prev, bias]
      have := Int.emod_nonneg x (show (2 : ℤ) ^ n ≠ 0 by positivity)
      have := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 ^ n by positivity)
      split <;> simp only [neg_mul, one_mul] <;> omega

  let k := (if digit n x then 1 else 0) + 2 * (x / 2 ^ (n + 1))
  have he : x % 2 ^ n + 2 ^ n * k = x := by
    have eq := Int.emod_add_mul_ediv x (2 ^ (n + 1))
    rw [digit_formula] at eq
    rw [show 2 ^ n * k = (if digit n x then 2 ^ n else 0) + 2 ^ (n + 1) * (x / 2 ^ (n + 1)) from by
      unfold k; rw [pow_succ]; split <;> ring, ← add_assoc, eq]

  obtain ⟨lo, hi⟩ := gap
  replace lo := (Int.cast_le (R := ℝ)).mpr lo
  replace hi := (Int.cast_lt (R := ℝ)).mpr hi
  replace he := congrArg (Int.cast (R := ℝ)) he
  push_cast at lo hi he
  refine ⟨k, ?_, ?_, ?_⟩
  · field_simp; linarith only [lo, he]
  · field_simp; linarith only [hi, he]
  · unfold k; cases digit n x <;> simp

/-- Given the bit below, we can tell the current bit. -/
private theorem link (a : Axis) (b : Site) (hb : Cube p.w b) (n : ℕ) :
    ∃ g : Site → Bool → Bool,
      Reads p (ZMod p.bins) p.limit g ∧
      ∀ x, Cube p.w x → g x (prev n (x a - b a)) = digit n (x a - b a) := by
  obtain ⟨h, r, e⟩ := phase p a b hb (2 ^ n * 2)
  refine ⟨_, r.map (fun i t =>
    decide (⌊2 * ((i.val : ℝ) / p.bins) + bias t / 4⌋ % 2 = 1)), fun x hx => ?_⟩
  have hpos : 0 < p.bins := by unfold Param.bins Param.limit; positivity
  have : NeZero p.bins := ⟨hpos.ne'⟩
  obtain ⟨k, lo, hi, hk⟩ := biased (x a - b a) n
  let u := h x / p.bins
  have t : (((h x : ZMod p.bins).val : ℝ) / p.bins) + u = h x / (p.bins : ℝ) := by
    field_simp
    exact_mod_cast show ↑(h x : ZMod p.bins).val + p.bins * u = h x by
      rw [ZMod.val_intCast]; exact Int.emod_add_mul_ediv ..
  obtain ⟨hs, hs'⟩ := abs_le.mp (e x hx)
  rw [div_mul_eq_div_div] at hs hs'
  have floor : ⌊2 * (((h x : ZMod p.bins).val : ℝ) / p.bins) +
      bias (prev n (x a - b a)) / 4⌋ = k - 2 * u := by
    rw [Int.floor_eq_iff]
    push_cast at *
    constructor
    · linarith only [lo, hs', t]
    · linarith only [hi, hs, t]
  rw [floor, Int.sub_mul_emod_self_left, hk]

def Param.tests (p : Param) := 3 * (p.w + 1)

abbrev Work (p : Param) := (ZMod p.bins × ZMod (p.tests + 1)) × ZMod 2

instance : NeZero p.bins where
  out := by unfold Param.bins Param.limit; positivity

def Param.bitTime (p : Param) := chainTime p.limit (p.w + 1)

theorem read_digit (a : Axis) (b : Site) (hb : Cube p.w b) (jn : n ≤ p.w) :
    Reads p (Work p) p.bitTime (fun x => digit n (x a - b a)) := by
  choose g r e using link a b hb
  have hq : n + 1 < p.tests + 1 := by unfold Param.tests; omega
  refine (Reads.chain (fun x i => g i x) r (fun x i => prev i (x a - b a))
    (fun _ => rfl) (fun x hx i => e i x hx) hq).le ?_
  unfold Param.bitTime chainTime gateTime
  have hn := Nat.succ_le_succ jn
  exact Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)) _) hn

/-! ## End result: a mask test -/

/-- Test any conjunction of literals on coordinate bits, up to
and including the bit at cube width (useful for testing sign),
on signed offsets from a fixed point in the cube. -/
def Mask (p : Param) (F : Site → Prop) : Prop :=
  ∃ b, Cube p.w b ∧ ∃ u : Loc (p.w + 1) → Bool → Prop,
    ∀ x, Cube p.w x → (F x ↔ ∀ l, u l (digit l.2.val (x l.1 - b l.1)))

theorem Mask.bit (a : Axis) (jn : n ≤ p.w) :
    Mask p (fun x => digit n (x a) = true) := by
  let l : Loc (p.w + 1) := (a, ⟨n, Nat.lt_succ_of_le jn⟩)
  refine ⟨0, fun _ => ⟨le_rfl, pow_pos (by decide) _⟩,
    fun k d => k = l → d = true, fun x _ => ?_⟩
  simp [l]

theorem Mask.shape {A : Type} [Addr A] (s : Shape A p.w) {b}
    (hb : Cube p.w b) :
    Mask p (Set.range (fun a => b + s.write a)) := by
  -- Check the bit constraints at one extra bit of width (signed offsets).
  let q : Shape A (p.w + 1) :=
    Shape.narrow s.atBit fun j => Nat.lt_succ_of_lt (s j).2.isLt
  refine ⟨b, hb, fun l d => l ∉ Set.range q → d = false, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩ l hl
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact (q.read a l).trans (q.fill_away a hl)
  · intro h
    let d (l : Loc (p.w + 1)) := digit l.2.val (x l.1 - b l.1)
    let a := bits.symm (d ∘ q)
    refine ⟨a, ?_⟩
    have g (l) : q.fill a l = d l := by
      by_cases hl : l ∈ Set.range q
      · obtain ⟨j, rfl⟩ := hl
        simp [a]
      · exact (q.fill_away a hl).trans (h l hl).symm
    funext i
    have e : s.write a i = (x i - b i) % (2 ^ p.w * 2) := by
      change q.write a i = _
      simp only [Shape.write_coord, g, d, binary_digit, pow_succ]
    have hw := s.cube a i
    have hx' := hx i
    have hb' := hb i
    simp only [Pi.add_apply]
    by_cases hz : 0 ≤ x i - b i
    · rw [e, Int.emod_eq_of_lt hz (by omega)]; omega
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at e
      omega

abbrev WorkReg (p : Param) := Work p × ZMod (p.tests + 1)

def Param.time (p : Param) := gateTime p.bitTime p.tests

theorem Mask.reads {F : Site → Prop} (h : Mask p F) :
    Reads p (WorkReg p) p.time F := by
  obtain ⟨b, hb, u, e⟩ := h
  have hc : Fintype.card (Loc (p.w + 1)) = p.tests := card_loc
  have r := Reads.conjunction (hc.trans_lt (Nat.lt_succ_self p.tests))
    (fun l : Loc (p.w + 1) =>
      (read_digit l.1 b hb (Nat.le_of_lt_succ l.2.isLt)).map (u l))
  rw [hc] at r
  exact r.via id (fun x hx => propext (e x hx).symm)

def Param.area (p : Param) := p.bins * (p.tests + 1) * 2 * (p.tests + 1)

theorem card_workReg : Fintype.card (WorkReg p) = p.area := by
  simp [WorkReg, Work, Param.area, ZMod.card]

end VorticityPreparation.LocalizedVorticity.Book.Probe

end

end OAI.MathematicalPhysics.NavierStokes
