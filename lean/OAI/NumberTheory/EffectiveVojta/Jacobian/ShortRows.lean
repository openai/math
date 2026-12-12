module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.AugmentedDiscrepancy
public import OAI.NumberTheory.EffectiveVojta.Jacobian.GluingSeed
public import OAI.NumberTheory.Transcendence.PolyAction.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.NumberTheory.EffectiveVojta.Jacobian.RowTransference
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

@[expose] public section

/-- Degree cutoff for elimination. -/
def cut (A : ℝ) : ℝ := exp^[3] A

/-- Parameter assumptions for augmenting. -/
structure Setup (A D κ H c B K : ℝ) : Prop extends Scale B K H where
  hA : 10 ^ 10 ≤ A
  hD : cut A ≤ D
  hκ : κ ≤ 1 / exp^[30] K
  sep : exp (exp (cut A)) ≤ B
  hc : 1 ≤ c
  hc' : c ≤ B / 100

abbrev M := Mon S.τ ⌊cut A⌋₊

/-- Augmented variables apart from the digit base. -/
abbrev Vars := S.σ ⊕ M S ⊕ (M S × M S) ⊕ (M S × M S)

abbrev Vars' := Option (Vars S)

def seed (i : S.σ) : Vars' S := some (.inl i)
def u (i : M S) : Vars' S := some (.inr (.inl i))
def v (i j : M S) : Vars' S := some (.inr (.inr (.inl (i, j))))
def w (i j : M S) : Vars' S := some (.inr (.inr (.inr (i, j))))

/-- Vector of scaled monomial values. -/
def atom (x : S.σ → ℤ) : M S → ℤ :=
  x S.b • evalVec _ (x ∘ S.project)

/-- New label predicate imposing the integer row equations. -/
def label (L : ℕ) (z : Vars' S → ℤ) : Prop :=
  S.label (z ∘ seed S) ∧
    ∀ i j, z (v S i j) = z (u S i) * atom S (z ∘ seed S) j +
      z none ^ L * z (seed S S.d) * z (w S i j)

def mat (z : Vars' S → ℤ) : Matrix (M S) (M S) ℤ :=
  Matrix.of (fun i j => z (v S i j))

open scoped Classical in
/-- Target prepared for the discrepancy. -/
structure Target (B K : ℝ) where
  L : ℕ
  hL : L ≤ K * B
  z : Vars' S → ℤ
  good : label S L z
  old : z ∘ seed S = S.z₀
  small : ∀ i, |(z i : ℝ)| ≤ exp (B * H)
  base : (z none : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K))
  T : ℝ
  hT : 1 ≤ T
  hT' : T ≤ B
  value : |(↑(z none ^ L * z (seed S S.d)) : ℝ)| = exp (T * H)
  short : ∀ i j, sizes H z (v S i j) ≤ T - 1 / B
  det : (mat S z).det ≠ 0

end

private def pack (θ : ℤ) (x : S.σ → ℤ) (U : M S → ℤ) (V W : M S → M S → ℤ) :
    Vars' S → ℤ :=
  fun k =>
    k.elim θ (Sum.elim x (Sum.elim U (Sum.elim (Function.uncurry V) (Function.uncurry W))))

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

private lemma cut_ge : A ≤ cut A := tower (Nat.zero_le 3) _

namespace Setup

include g

public lemma Apos : 0 < A := lt_of_lt_of_le (by norm_num) g.hA

public lemma cut_nonneg : 0 ≤ cut A := g.Apos.le.trans cut_ge

public lemma cutB : cut A + 1 ≤ B :=
  (Real.add_one_le_exp _).trans ((le_exp _).trans g.sep)

private lemma gap : (1 + cut A) * A ≤ B / 100 := by
  scl only [g.hA, cut_ge (A := A), g.sep]

private lemma gap' : A ≤ B / 100 :=
  (le_mul_of_one_le_left g.Apos.le (le_add_of_nonneg_right g.cut_nonneg)).trans g.gap

public lemma AB : A ≤ B :=
  cut_ge.trans ((le_add_of_nonneg_right zero_le_one).trans g.cutB)

private lemma card_bound : (card (M S) : ℝ) ≤ (cut A + 1) ^ card S.τ := by
  calc
    _ ≤ ((⌊cut A⌋₊ : ℝ) + 1) ^ card S.τ := by exact_mod_cast Mon.card_le S.τ ⌊cut A⌋₊
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.floor_le g.cut_nonneg) _) _

public lemma card_vars : card (Vars S) ≤ B := by
  unfold Vars
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  scl only [S.cardσ, S.cardτ, g.card_bound S, g.hA, cut_ge (A := A), g.sep]

private lemma card_M : card (M S) ≤ B := by
  have h := g.card_vars S
  unfold Vars at h
  rw [Fintype.card_sum, Fintype.card_sum] at h
  exact (Nat.cast_le.mpr ((Nat.le_add_right ..).trans (Nat.le_add_left ..))).trans h

end Setup

private lemma atom_congr {x y : S.σ → ℤ} {q : ℤ}
    (h : ∀ j, x j ≡ y j [ZMOD q]) (i : M S) :
    atom S x i ≡ atom S y i [ZMOD q] := by
  simp only [atom, Pi.smul_apply, smul_eq_mul, evalVec_prod]
  exact (h _).mul (Finset.prod_hom_rel (by rfl) fun _ _ _ => ((h _).pow _).mul)

include g

private lemma atom_small {x : S.σ → ℤ} {J : ℝ} (hJ : 0 ≤ J)
    (hx : ∀ j, |(x j : ℝ)| ≤ exp (A * J)) (i : M S) :
    |(atom S x i : ℝ)| ≤ exp (B / 100 * J) := by
  have hann := mul_nonneg g.Apos.le hJ
  rw [atom, Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  calc
    _ ≤ exp (A * J) * exp (A * J) ^ ⌊cut A⌋₊ := by
      refine mul_le_mul (hx _) ?_ (abs_nonneg _) (Real.exp_pos _).le
      rw [← Int.norm_eq_abs]
      apply norm_evalVec_le (Real.one_le_exp hann)
      intro
      rw [Int.norm_eq_abs]
      exact hx _
    _ ≤ exp ((1 + cut A) * A * J) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp,
        mul_assoc, add_mul, one_mul]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.floor_le g.cut_nonneg) hann)
    _ ≤ _ := Real.exp_monotone (mul_le_mul_of_nonneg_right g.gap hJ)

private lemma atom_avoid (b : M S → ℤ)
    (hb : ∀ i, |(b i : ℝ)| ≤ exp (H / c)) (h : b ⬝ᵥ atom S S.z₀ = 0) :
    b = 0 := by
  rw [atom, dotProduct_smul, smul_eq_mul, ← eval_fromCoeffs] at h
  have hz := (mul_eq_zero.mp h).resolve_left S.hb
  have deg := totalDegree_fromCoeffs b
  suffices fromCoeffs b = 0 by
    rw [← coeffVec_fromCoeffs b, this, map_zero]
  by_contra hn
  refine S.avoid _ hn ?_ ?_ hz
  · exact (Nat.cast_le.mpr deg).trans ((Nat.floor_le g.cut_nonneg).trans g.hD)
  intro i
  by_cases hi : i ∈ (fromCoeffs b).support
  · let m : M S := ⟨i, (MvPolynomial.le_totalDegree hi).trans deg⟩
    change |(↑(coeffVec _ (fromCoeffs b) m) : ℝ)| ≤ _
    rw [coeffVec_fromCoeffs]
    exact hb m
  · rw [MvPolynomial.notMem_support_iff.mp hi, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

/-! ## Target -/

/-- Pick the digit base and exponent so the modulus is much bigger than all
scaled monomial values. -/
private lemma modulus :
    ∃ (θ : ℤ) (L : ℕ) (T : ℝ), (θ : ℝ) ∈ Set.Icc (exp (H / K)) (2 * exp (H / K)) ∧
      L ≤ K * B ∧ B / 10 ≤ T ∧ T ≤ B ∧
      |(↑(θ ^ L * S.z₀ S.d) : ℝ)| = exp (T * H) := by
  let θ := ⌈exp (H / K)⌉
  let L := ⌈K * B / 10⌉₊
  have lo : exp (H / K) ≤ θ := Int.le_ceil _
  have hi : (θ : ℝ) ≤ 2 * exp (H / K) := by
    rw [two_mul]
    exact (Int.ceil_lt_add_one _).le.trans (add_le_add le_rfl
      (Real.one_le_exp (div_nonneg g.Hpos.le g.Kpos.le)))
  have pos : (0 : ℝ) < θ := (Real.exp_pos _).trans_le lo
  let t : ℝ := ↑(θ ^ L * S.z₀ S.d)
  have ne : t ≠ 0 := by
    unfold t
    exact_mod_cast mul_ne_zero (pow_ne_zero L (show θ ≠ 0 by exact_mod_cast pos.ne')) S.hd
  -- Thus θ^L on its own suffices for the lower bound, while d contributes
  -- at most A ≤ B/100 on the log/H scale.
  refine ⟨θ, L, log t / H, ⟨lo, hi⟩, ?_, ?_, ?_, ?_⟩
  · scl unfold [L] only [g.oneK, g.hB]
  · scl unfold [t, L] only [lo, g.Kpos, g.Hpos, g.hB, S.hd]
  · scl unfold [t, L] only [pos, hi, g.oneK, g.KH, g.hB, S.small S.d, g.gap']
  · rw [div_mul_cancel₀ _ g.Hpos.ne', Real.exp_log_eq_abs ne]

/-- Construct the augmented target by short rows. -/
public theorem target : Nonempty (Target S B K) := by
  classical
  obtain ⟨θ, L, T, hθ, hL, lo, hi, val⟩ := modulus S g
  let t := θ ^ L * S.z₀ S.d
  change |(t : ℝ)| = _ at val
  have ht : t ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, abs_zero] at val
    exact (Real.exp_pos _).ne' val.symm
  -- Apply transference with exclusion radius exp(H/c) and shortness ratio exp(−H/B).
  have n := g.card_M S
  have size : card (M S) * exp (H / c) * exp (B / 100 * H) < |(t : ℝ)| := by
    rw [val]
    scl only [n, g.hB, g.hc, lo, g.BK, g.KH]
  have margin : (card (M S) : ℝ) ^ 3 * |(t : ℝ)| / exp (H / c) <
      exp ((T - 1 / B) * H) / 2 := by
    -- After canceling the modulus, the exclusion radius covers the remaining factors.
    rw [val, sub_mul, Real.exp_sub, div_div,
      div_lt_div_iff₀ (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)),
      mul_comm _ (exp (T * H)), mul_assoc, mul_lt_mul_iff_right₀ (Real.exp_pos _)]
    scl only [n, g.hB, g.hc, g.hc', g.expB.trans g.KH]
  have gap : T - 1 / B ≤ T := sub_le_self _ (one_div_nonneg.mpr g.Bpos.le)
  obtain ⟨V, U, W, det, eqn, hV, hU, hW⟩ := exists_short_rows ht
    (atom_small S g g.Hpos.le S.small) (Real.exp_pos _) size (atom_avoid S g)
    ((Real.exp_monotone (mul_le_mul_of_nonneg_right gap g.Hpos.le)).trans val.ge)
    margin
  have one : 1 ≤ T := by linarith only [g.hB, lo]
  refine ⟨{
    L := L
    hL := hL
    z := pack S θ S.z₀ U V W
    good := ⟨S.good, eqn⟩
    old := rfl
    base := hθ
    T := T
    hT := one
    hT' := hi
    value := val
    short := fun i j => sizes_le g.Hpos
      (sub_nonneg.mpr ((div_le_one_of_le₀ g.oneB g.Bpos.le).trans one)) (hV i j)
    det := det
    small := ?_
  }⟩
  have advance {r} (hr : r ≤ B) : exp (r * H) ≤ exp (B * H) :=
    Real.exp_monotone (mul_le_mul_of_nonneg_right hr g.Hpos.le)
  rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
  · change |(θ : ℝ)| ≤ _
    scl only [hθ.1, hθ.2, g.oneK, g.KH, g.hB]
  · exact (S.small i).trans (advance g.AB)
  · exact ((hU i).trans val.le).trans (advance hi)
  · exact (hV i j).trans (advance (gap.trans hi))
  · exact (hW i j).trans (by scl only [g.hB, g.BK, g.KH])

/-! ## Lift -/

omit g in
private lemma lift_bound (h : Scale B K H) {J : ℝ} (hJ : 1 ≤ J)
    {L : ℕ} (hL : L ≤ K * B)
    {θ d u a w : ℤ} (hθ : |(θ : ℝ)| ≤ exp (B * J)) (hd : |(d : ℝ)| ≤ exp (B * J))
    (hu : |(u : ℝ)| ≤ exp (B * J)) (ha : |(a : ℝ)| ≤ exp (B * J))
    (hw : |(w : ℝ)| ≤ exp (B * J)) :
    |(↑(u * a + θ ^ L * d * w) : ℝ)| ≤ exp (K ^ 2 * J) := by
  push_cast
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_pow]
  let R := exp (B * J)
  calc
    _ ≤ R * R + R ^ L * R * R := by
      dsimp [R]
      gcongr
    _ ≤ _ := by scl unfold [R] only [h.hB, h.expB, hJ, hL]

/-- Extend a seed lift by reducing `θ`, `u` and `w` into small ranges and
defining `v` by the row equation. -/
public theorem lift (t : Target S B K) (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ S.e) :
    ∃ z, label S t.L z ∧ (∀ i, z i ≡ t.z i [ZMOD (ℓ : ℤ) ^ S.s]) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (K ^ 2 * liftBound K H ℓ) := by
  obtain ⟨x, hx, dvd, small⟩ := S.lift ℓ hℓ he
  let q := (ℓ : ℤ) ^ S.s
  let r (i) := t.z i % q
  let θ := r none
  let U (i) := r (u S i)
  let W (i j) := r (w S i j)
  let V (i j) := U i * atom S x j + θ ^ t.L * x S.d * W i j
  refine ⟨pack S θ x U V W, ⟨hx, fun _ _ => rfl⟩, ?_, ?_⟩
  · have red (i) : r i ≡ t.z i [ZMOD q] := Int.mod_modEq ..
    have old (i) : x i ≡ (t.z ∘ seed S) i [ZMOD q] := by
      rw [t.old]
      exact (Int.modEq_iff_dvd.mpr (dvd i)).symm
    rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
    · exact red none
    · exact old i
    · exact red (u S i)
    · change V i j ≡ t.z (v S i j) [ZMOD q]
      rw [t.good.2 i j]
      exact ((red _).mul (atom_congr S old j)).add
        ((((red none).pow _).mul (old S.d)).mul (red _))
    · exact red (w S i j)
  · have hJ := g.one_le_liftBound ℓ
    have inc {a b} (h : a ≤ b) : exp (a * liftBound K H ℓ) ≤ exp (b * liftBound K H ℓ) :=
      Real.exp_monotone (mul_le_mul_of_nonneg_right h (zero_le_one.trans hJ))
    have old (i) : |(x i : ℝ)| ≤ exp (A * liftBound K H ℓ) := by
      refine (small i).trans (Real.exp_monotone (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) g.Apos.le))
      rw [mul_comm κ, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left g.hκ g.Hpos.le
    have seed_small (i) := (old i).trans (inc g.AB)
    have red (i) : |(r i : ℝ)| ≤ exp (B * liftBound K H ℓ) :=
      g.abs_residue hℓ.pos (S.hs'.trans g.AB) _
    have step := inc (g.BK.trans (le_self_pow₀ g.oneK (by decide : 2 ≠ 0)))
    rintro (_ | i | i | ⟨i, j⟩ | ⟨i, j⟩)
    · exact (red none).trans step
    · exact (seed_small i).trans step
    · exact (red (u S i)).trans step
    · exact lift_bound g.toScale hJ t.hL (red none) (seed_small S.d) (red (u S i))
        ((atom_small S g (zero_le_one.trans hJ) old j).trans
          (inc (by linarith only [g.hB]))) (red (w S i j))
    · exact (red (w S i j)).trans step

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
