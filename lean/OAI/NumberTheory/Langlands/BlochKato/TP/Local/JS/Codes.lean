module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring

/-!
# Residue projection and interpolation algebra

For TP JS (cf. Synthetic II JS4).
The `rel`s explicitly decompose two finite-field actions in a
commutative ring by relative Frobenius exponent. The `Code`s record
the two interpolation calculations: far Frobenius exponent (detect
everything via residue evaluations), and given exponent (detect a
power of a difference, via evaluations at affine combinations).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

variable {S : Type} [CommRing S] {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Fourier

local notation "q" => Fintype.card F

lemma dual_sum {i j : ℕ} (hi : i < q - 1) (hj : j < q - 1) :
    (∑ x : Fˣ, -((x : F)⁻¹ ^ i) * (x : F) ^ j) = if i = j then 1 else 0 := by
  have inv (x : Fˣ) : (x : F)⁻¹ ^ i = (x : F) ^ (q - 1 - i) := by
    apply mul_right_cancel₀ (pow_ne_zero i x.ne_zero)
    rw [← mul_pow, inv_mul_cancel₀ x.ne_zero, one_pow, ← pow_add,
      Nat.sub_add_cancel hi.le, FiniteField.pow_card_sub_one_eq_one _ x.ne_zero]

  have h : q - 1 ∣ q - 1 - i + j ↔ i = j := by
    constructor
    · rintro ⟨_|_|k, h⟩
      · simp only [Nat.mul_zero] at h; omega
      · omega
      · rw [Nat.mul_succ, Nat.mul_succ] at h; omega
    · rintro rfl
      rw [Nat.sub_add_cancel hi.le]
  simp_rw [inv, neg_mul, ← pow_add, Finset.sum_neg_distrib,
    FiniteField.sum_pow_units, h]
  split_ifs <;> simp

lemma dual_sum_map (y : F →+* S) {i j : ℕ} (hi : i < q - 1) (hj : j < q - 1) :
    (∑ x : Fˣ, -(y ((x : F)⁻¹) ^ i) * y x ^ j) = if i = j then 1 else 0 := by
  simpa only [map_sum, map_mul, map_neg, map_pow, apply_ite y, map_zero, map_one] using
    congrArg y (dual_sum hi hj)

/-- Relative residue projector: exponent is input as a natural, intended
    to be p^i (without subtracting one). -/
def rel (x y : F →+* S) (n : ℕ) : S :=
  ∑ a : Fˣ, -(y ((a : F)⁻¹) ^ n) * x a

lemma mul_rel (x y : F →+* S) {n : ℕ} (hn : n ≠ 0) (c : F) :
    x c * rel x y n = y c ^ n * rel x y n := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero, zero_pow hn]
  unfold rel
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 c hc))
  intro a
  change _ = y c ^ n * (-(y ((c * a)⁻¹) ^ n) * x (c * a))
  rw [← mul_assoc (y c ^ n), mul_neg, ← mul_pow, ← map_mul,
    mul_inv, ← mul_assoc c, mul_inv_cancel₀ hc, one_mul, map_mul x]
  ring

lemma rel_mul_rel (x y : F →+* S) {i j : ℕ}
    (hi : i < q - 1) (hj : j < q - 1) (jp : j ≠ 0) :
    rel x y i * rel x y j = (if i = j then 1 else 0) * rel x y j := by
  rw [← dual_sum_map y hi hj, rel, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_assoc, mul_rel x y jp, ← mul_assoc]

lemma rel_same (x : F →+* S) {i : ℕ} (hi : i < q - 1) (hq : 3 ≤ q) :
    rel x x i = if i = 1 then 1 else 0 := by
  simpa only [rel, pow_one] using dual_sum_map x hi (j := 1) (by omega)

variable {p f : ℕ} [Fact p.Prime] [CharP F p]

omit [DecidableEq F] [CharP F p] [Field F] in
lemma exponent_lt (hq : q = p ^ f) (hq' : 4 ≤ q)
    {i : ℕ} (hi : i < f) : p ^ i < q - 1 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : p ^ i * 2 ≤ q := calc
    _ ≤ p ^ i * p := Nat.mul_le_mul_left _ hp
    _ ≤ q := by
      rw [← pow_succ, hq]; exact Nat.pow_le_pow_right (by omega) hi
  omega

omit [DecidableEq F] in
private lemma prime_trace (hq : q = p ^ f) (a : F) :
    ∃ n : ℤ, n = ∑ i ∈ Finset.range f, a ^ p ^ i := by
  rw [← mem_bot_iff_intCast p, Subfield.mem_bot_iff_pow_eq_self F p,
    ← frobenius_def, map_sum]
  simp_rw [frobenius_def, ← pow_mul, ← pow_succ]
  have h := Finset.sum_range_succ' (fun i => a ^ p ^ i) f
  rw [Finset.sum_range_succ, ← hq, FiniteField.pow_card, pow_zero, pow_one] at h
  exact add_right_cancel h.symm

lemma sum_rel (x y : F →+* S) (hq : q = p ^ f) (hq' : 4 ≤ q) :
    (∑ i ∈ Finset.range f, rel x y (p ^ i)) = 1 := by
  have hf : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hq; omega)
  calc
    _ = ∑ i ∈ Finset.range f, rel x x (p ^ i) := by
      unfold rel
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range f)]
      apply Finset.sum_congr rfl
      intro a _
      obtain ⟨n, hn⟩ := prime_trace hq ((a : F)⁻¹)
      simp_rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← map_pow, ← map_sum,
        ← hn, map_intCast]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hf),
        rel_same x (exponent_lt hq hq' hf) (by omega), pow_zero, ite_eq_left rfl]
      intro i hi di
      rw [rel_same x (exponent_lt hq hq' (Finset.mem_range.mp hi)) (by omega)]
      apply ite_eq_right
      exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt di).ne'

end Fourier

section Codes

variable {I L : Type}

/-- Polynomial bidegree ≤ k, evaluated on list (U, V). -/
def rows (U V : I → S) (k : ℕ) : Submodule S (I → S) :=
  Submodule.span S {f | ∃ m ≤ k, ∃ n ≤ k, f = U ^ m * V ^ n}

lemma rows_mono {U V : I → S} {k l : ℕ} (h : k ≤ l) :
    rows U V k ≤ rows U V l :=
  Submodule.span_mono (by
    rintro _ ⟨m, hm, n, hn, rfl⟩
    exact ⟨m, hm.trans h, n, hn.trans h, rfl⟩)

lemma mono_rows (U V : I → S) {m n k : ℕ} (hm : m ≤ k) (hn : n ≤ k) :
    U ^ m * V ^ n ∈ rows U V k :=
  Submodule.subset_span ⟨_, hm, _, hn, rfl⟩

lemma mul_rows {U V X Y : I → S} {k l : ℕ} (hx : X ∈ rows U V k) (hy : Y ∈ rows U V l) :
    X * Y ∈ rows U V (k + l) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx1 hx2 => rw [add_mul]; exact add_mem hx1 hx2
  | smul _ _ _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hy1 hy2 => rw [mul_add]; exact add_mem hy1 hy2
    | smul _ _ _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
    | mem y hy =>
      obtain ⟨m, hm, n, hn, rfl⟩ := hx
      obtain ⟨p, hp, q, hq, rfl⟩ := hy
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      exact mono_rows _ _ (by omega) (by omega)

lemma pow_rows {U V X : I → S} (hx : X ∈ rows U V 1) (k : ℕ) :
    X ^ k ∈ rows U V k := by
  induction k with
  | zero => simpa using mono_rows U V (le_refl 0) le_rfl
  | succ k ih => rw [pow_succ]; exact mul_rows ih hx

/-- `r`-fold detection of `w` using grid `(U, V)` in degree `k`. -/
def Code [Fintype I] (U V : I → S) (k : ℕ) (w : S)
    (r : ℕ) : Prop :=
  ∃ a b : Fin r → I → S, (∀ j, a j ∈ rows U V k) ∧
    ∀ i j, ∑ t, b i t * a j t = if i = j then w else 0

lemma Code.mk [Fintype I] [Fintype L] [DecidableEq L] {U V : I → S} {k : ℕ} {w : S}
    (a b : L → I → S) (ha : ∀ j, a j ∈ rows U V k)
    (h : ∀ i j, ∑ t, b i t * a j t = if i = j then w else 0) :
    Code U V k w (Fintype.card L) := by
  let e := (Fintype.equivFin L).symm
  refine ⟨fun j => a (e j), fun j => b (e j), fun _ => ha _, ?_⟩
  intros
  rw [h]
  simp

/-- Far relative exponent code. -/
lemma far (y : F →+* S) {k n : ℕ} (hk : k ≤ n)
    (hr : (k - 1) * n + (k - 1) < Fintype.card F - 1) :
    Code (fun c : Fˣ => y c ^ n) (fun c => y c) k 1 (k ^ 2) := by
  let d (i : Fin k × Fin k) := n * i.1.val + i.2.val
  have hd (i : Fin k × Fin k) : d i < Fintype.card F - 1 := by
    dsimp [d]; rw [Nat.mul_comm]
    exact lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)) hr
  have hj : Function.Injective d := by
    rintro ⟨l, r⟩ ⟨l', r'⟩ h
    dsimp only [d] at h
    have u := congrArg (· % n) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le (Fin.isLt _) hk)] at u
    have hl : l.val = l'.val := by
      rw [u] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (Nat.add_right_cancel h)
    exact Prod.ext (Fin.ext hl) (Fin.ext u)
  rw [show k ^ 2 = Fintype.card (Fin k × Fin k) by simp [pow_two]]
  refine Code.mk (fun i c => y c ^ d i) (fun i c => -(y ((c : F)⁻¹) ^ d i)) ?_ ?_
  · intro i
    refine Submodule.subset_span ⟨_, i.1.isLt.le, _, i.2.isLt.le, ?_⟩
    ext
    simp [d, pow_add, pow_mul]
  · intro i j
    simpa only [hj.eq_iff] using dual_sum_map y (hd i) (hd j)

/-- Degree n detection of a power of a scalar difference. -/
lemma near (y : F →+* S) {n : ℕ} (hq : 4 ≤ Fintype.card F) (hn : n ≤ Fintype.card F)
    (A B : S) :
    Code (fun c : Fˣ × Fˣ => A * y c.1 + y c.2)
      (fun c => B * y c.1 + y c.2) n ((A - B) ^ n) ((n / 2 + 1) ^ 2) := by
  let I := Fin (n / 2 + 1)
  let U (c : Fˣ × Fˣ) := A * y c.1 + y c.2
  let V (c : Fˣ × Fˣ) := B * y c.1 + y c.2
  have mu : U ∈ rows U V 1 := by simpa using mono_rows U V (le_refl 1) (Nat.zero_le _)
  have mv : V ∈ rows U V 1 := by simpa using mono_rows U V (Nat.zero_le _) (le_refl 1)
  have fst : (fun c => (A - B) * y c.1) ∈ rows U V 1 := by
    have : (fun c => (A - B) * y c.1) = U - V := by
      ext; simp only [Pi.sub_apply, U, V]; ring
    rw [this]; exact sub_mem mu mv
  have snd : (fun c => (A - B) * y c.2) ∈ rows U V 1 := by
    have : (fun c => (A - B) * y c.2) = A • V - B • U := by
      ext; simp only [Pi.sub_apply, Pi.smul_apply, U, V, smul_eq_mul]; ring
    rw [this]; exact sub_mem (Submodule.smul_mem _ _ mv) (Submodule.smul_mem _ _ mu)
  rw [show (n / 2 + 1) ^ 2 = Fintype.card (I × I) by simp [pow_two, I]]
  let b (i : I) (c : Fˣ) := -(y ((c : F)⁻¹) ^ i.val)
  refine Code.mk (fun i c =>
      (y c.1 ^ i.1.val * y c.2 ^ i.2.val) * (A - B) ^ n)
    (fun i c => b i.1 c.1 * b i.2 c.2) ?_ ?_
  · rintro ⟨i, j⟩
    let d := n - (i.val + j.val)
    have lt : i.val + j.val ≤ n := by omega
    have hc := mul_rows (pow_rows fst i.val) (pow_rows snd j.val)
    have hs := (rows U V n).smul_mem ((A - B) ^ d) (rows_mono lt hc)
    refine Set.mem_of_eq_of_mem ?_ hs
    ext c
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
      mul_pow]
    have hpow : (A - B) ^ n = (A - B) ^ d * ((A - B) ^ i.val * (A - B) ^ j.val) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel lt]
    rw [hpow]; ring
  · have hb (i j : I) :
        (∑ t : Fˣ, b i t * y t ^ j.val) = if i = j then 1 else 0 := by
      simp only [b, dual_sum_map y (show i.val < _ by omega) (show j.val < _ by omega),
        Fin.val_inj]
    rintro ⟨i, j⟩ ⟨i', j'⟩
    calc
      _ = ((∑ t : Fˣ, b i t * y t ^ i'.val) *
            (∑ t : Fˣ, b j t * y t ^ j'.val)) * (A - B) ^ n := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        ring
      _ = _ := by
        rw [hb, hb]
        simp only [Prod.mk.injEq]
        split_ifs <;> simp_all

end Codes

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
