module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap.SampleMoments
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Bit quantization of charge
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open Probability.Langlands

open scoped BigOperators


/-- Bit encoder/decoder for quantizing row samples. -/
structure Quant where
  d : ℕ
  encode : ℝ → Fin d → Bool
  decode : (Fin d → Bool) → ℝ

def Quant.get (C : Quant) (x : ℝ) : ℝ :=
  C.decode (C.encode x)

namespace Quant

private theorem grid (a : ℕ) (ha : 0 < a) (x : ℝ) :
    ∃ k : Fin (2*a^2), ((((k.val : ℝ) - a^2) / a - x) * a)^2 ≤ 1 + x^4 := by
  have pa : 0 < (a : ℝ) := by positivity
  by_cases h : |x| < (a : ℝ)
  · let v := (a : ℝ)^2 + x * a
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    have hv : 0 ≤ v := by dsimp [v]; nlinarith
    have hv' : v < ((2*a^2 : ℕ) : ℝ) := by
      push_cast
      dsimp [v]
      nlinarith
    refine ⟨⟨⌊v⌋₊,(Nat.floor_lt hv).mpr hv'⟩, ?_⟩
    rw [sub_mul, div_mul_cancel₀ _ pa.ne']
    change ((((⌊v⌋₊ : ℝ) - _) - _))^2 ≤ _
    rw [sub_sub]
    change ((⌊v⌋₊ : ℝ) - v)^2 ≤ _
    nlinarith [Nat.floor_le hv, Nat.lt_floor_add_one v, sq_nonneg (x^2)]
  · refine ⟨⟨a^2,by linarith [show 0 < a^2 from by positivity]⟩, ?_⟩
    simp
    have e : (a:ℝ)^2 ≤ x^2 := by
      simpa using pow_le_pow_left₀ pa.le (not_lt.mp h) 2
    nlinarith

/-- Error normalized so RMS ≤`δ` on any sample with fourth moment ≤3. -/
def Valid (C : Quant) (δ : ℝ) : Prop :=
  ∀ x, (C.get x - x)^2 ≤ (1 + x^4)*(δ/2)^2

theorem exists_grid (b : ℕ) : ∃ C : Quant, C.d = 1+b*2 ∧ C.Valid (2 / 2^b) := by
  let d := 1+b*2
  let a := 2^b
  let e : Fin (2*a^2) ≃ (Fin d → Bool) := Fintype.equivOfCardEq (by
    simp [a,d,pow_add,pow_mul])
  have ha : 0 < a := by positivity
  choose k hk using grid a ha
  refine ⟨⟨d,fun x => e (k x),fun y => (((e.symm y).val : ℝ) - a^2) / a⟩, rfl, fun x => ?_⟩
  simp only [get, Equiv.symm_apply_apply]
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ)^2 by positivity)
  rw [← mul_pow, mul_assoc, ← mul_pow]
  refine (hk x).trans ?_
  have e' : (2 / 2^b / 2) * (a:ℝ) = 1 := by
    dsimp [a]
    push_cast
    field_simp
  simp [e']

open Filter Topology in
theorem exists_valid (ε : ℝ) (hε : 0 < ε) :
    ∃ (C : Quant) (δ : ℝ), 0 < δ ∧ C.Valid δ ∧ (1 + C.d)*δ < ε := by
  have h : Tendsto (fun b : ℕ => (1+(1+(b:ℝ)*2))*(2/2^b)) atTop (𝓝 0) := by
    have lim (k : ℕ) := (tendsto_pow_const_div_const_pow_of_one_lt k
      (by norm_num : (1:ℝ)<2)).const_mul 4
    convert (lim 0).add (lim 1) using 1
    · ext b
      ring
    · simp
  obtain ⟨b,hb⟩ := (h.eventually (gt_mem_nhds hε)).exists
  obtain ⟨C,hC,hv⟩ := exists_grid b
  refine ⟨C,_, ?_, hv, ?_⟩
  · positivity
  · rw [hC]
    push_cast
    exact hb

variable {C : Quant} {δ : ℝ}
  {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {q : Fin n → ℝ}

theorem Valid.row_sq (h : C.Valid δ) (u : q ⬝ᵥ q = 1) (i : I) :
    (𝔼 x, (C.get (row x i q) - row x i q)^2) ≤ δ^2 := by
  refine (Finset.expect_le_expect fun _ _ => h _).trans ?_
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const]
  have e := row_four i q
  have eu : ∑ k, (q k)^2 = 1 := by simpa [dotProduct,sq] using u
  rw [eu] at e
  nlinarith

end Quant

variable {I S : Type*} {n : ℕ}

namespace SignedPerm

variable (q : Fin n → ℝ)

theorem pull_dot (σ : SignedPerm n) : σ.pull q ⬝ᵥ σ.pull q = q ⬝ᵥ q :=
  Fintype.sum_equiv σ.2 _ _ fun k => by
    dsimp [pull]
    cases σ.1 k <;> simp

private theorem expect_perm {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → ℝ) (k : J) :
    (𝔼 σ : Equiv.Perm J, f (σ k)) = (∑ i, f i) / Fintype.card J := by
  have e (i : J) : (𝔼 σ : Equiv.Perm J, f (σ k)) = (𝔼 σ : Equiv.Perm J, f (σ i)) :=
    Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i k)) _ _ fun σ => by simp
  have : Nonempty J := ⟨k⟩
  rw [eq_div_iff (by exact_mod_cast (Fintype.card_pos (α := J)).ne')]
  calc
    _ = ∑ _i : J, 𝔼 σ : Equiv.Perm J, f (σ k) := by simp [mul_comm]
    _ = ∑ i : J, 𝔼 σ : Equiv.Perm J, f (σ i) := Finset.sum_congr rfl fun _ _ => e _
    _ = _ := by rw [← Finset.expect_sum_comm]; simp [Equiv.sum_comp]

variable {q}

theorem expect_pull (h : q ⬝ᵥ q = 1) (k l : Fin n) :
    (𝔼 σ : SignedPerm n, σ.pull q k * σ.pull q l) = if k=l then (1:ℝ)/n else 0 := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  simp_rw [pull, mul_mul_mul_comm (bipolar _) (q _), ← Finset.expect_mul,
    expect_bipolar_mul]
  split
  · rename_i he
    subst l
    unfold dotProduct at h
    simpa [h] using expect_perm (fun i => q i * q i) k
  · simp

theorem pull_inner (h : q ⬝ᵥ q = 1) (v w : Fin n → ℝ) :
    (𝔼 σ : SignedPerm n, (v ⬝ᵥ σ.pull q) * (w ⬝ᵥ σ.pull q)) = (v ⬝ᵥ w) / n := by
  simp_rw [dotProduct, Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm,
    mul_mul_mul_comm (v _) _ (w _), ← Finset.mul_expect, expect_pull h]
  simp [div_eq_mul_inv, Finset.sum_mul]

/-- Bessel estimate for pooling signed permutations. -/
theorem pull_bessel (h : q ⬝ᵥ q = 1) (g : SignedPerm n → ℝ) (hn : 0 < n) :
    ∑ k, (𝔼 σ : SignedPerm n, σ.pull q k * g σ)^2 ≤ (𝔼 σ, (g σ)^2) / n := by
  let v k := 𝔼 σ : SignedPerm n, σ.pull q k * g σ
  have hv : (𝔼 σ : SignedPerm n, (v ⬝ᵥ σ.pull q) * g σ) = (v ⬝ᵥ v) := by
    simp_rw [dotProduct,Finset.sum_mul,Finset.expect_sum_comm,mul_assoc, ← Finset.mul_expect]
    rfl
  have h0 : 0 ≤ 𝔼 σ : SignedPerm n, ((n:ℝ) * (v ⬝ᵥ σ.pull q) - g σ)^2 :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  simp_rw [sub_sq,mul_pow,mul_assoc (2:ℝ),mul_assoc (n:ℝ),Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, hv, sq, pull_inner h] at h0
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity)] at h0
  simp_rw [sq]
  change (v ⬝ᵥ v) ≤ _
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

end SignedPerm

namespace Match

variable (M : Match I S)

/-- Same as `charge`, but quantize right rows with `d` bits each. -/
def approx (C : Quant) (ω : Sample I n) (q : Fin n → ℝ) (s : S) : ℝ :=
  (∑ i ∈ M.A, row ω.1 i q * C.get (row ω.2 (M.p s i) q)) / √M.r

variable {M} {q : Fin n → ℝ} {C : Quant} {δ : ℝ}

theorem expect_charge_move (h : q ⬝ᵥ q = 1) (M : Match I S)
    (ω : Sample I n) (s : S) :
    (𝔼 σ : SignedPerm n, M.charge (σ.move ω) q s) = M.dot ω s / √n := by
  have e (i j : I) :
      (𝔼 σ : SignedPerm n, row (σ.columns ω.1) i q * row (σ.columns ω.2) j q) =
        (∑ k, bipolar (ω.1 (i,k)) * bipolar (ω.2 (j,k))) / n := by
    simp_rw [SignedPerm.row_columns]
    exact SignedPerm.pull_inner h (fun k => bipolar (ω.1 (i,k))) (fun k => bipolar (ω.2 (j,k)))
  change (𝔼 σ : SignedPerm n, (∑ i ∈ M.A, row (σ.columns ω.1) i q *
    row (σ.columns ω.2) (M.p s i) q) / √M.r) = _
  simp_rw [← Finset.expect_div, Finset.expect_sum_comm, e]
  rw [dot, Real.sqrt_mul (by positivity), div_div, mul_assoc, Real.mul_self_sqrt (by positivity)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]; ring

variable [Fintype I] [DecidableEq I]

private theorem row_estimate {b : ℝ} {f : Sample I n → ℝ}
    (ha : M.A.Nonempty) (w : (I × Fin n → Bool) → I → Fin n → ℝ)
    (hf : ∀ x y, f (x,y) = (∑ i ∈ M.A, row x i (w y i)) / √M.r)
    (hb : ∀ i, (𝔼 y, ∑ k, (w y i k)^2) ≤ b) :
    (𝔼 ω, (f ω)^2) ≤ b := by
  rw [expect_sample]
  simp_rw [hf, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.expect_div]
  apply (div_le_iff₀ (by exact_mod_cast ha.card_pos : 0 < (M.r:ℝ))).mpr
  have e y : (𝔼 x, (∑ i ∈ M.A, row x i (w y i))^2) = ∑ i ∈ M.A, ∑ k, (w y i k)^2 := by
    simp_rw [sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm,row_two]
    refine Finset.sum_congr rfl fun _ hi => ?_
    simp [hi,dotProduct]
  simp_rw [e]
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  simp [r,mul_comm]

omit [Fintype I] [DecidableEq I] in
private theorem row_scale (x : I × Fin n → Bool) (i : I) (b : ℝ) :
    row x i (fun k => q k * b) = row x i q * b := by
  simp [row,Finset.sum_mul, mul_assoc]

theorem approx_sq (ha : M.A.Nonempty) (h : q ⬝ᵥ q = 1) (hv : C.Valid δ) (s : S) :
    (𝔼 ω, (M.approx C ω q s - M.charge ω q s)^2) ≤ δ^2 := by
  apply row_estimate ha (fun y i k =>
    q k * (C.get (row y (M.p s i) q) - row y (M.p s i) q))
  · intro x y
    simp_rw [row_scale, approx, charge, mul_sub, Finset.sum_sub_distrib, sub_div]
  · intro i
    have e : ∑ k, (q k)^2 = 1 := by simpa [sq,dotProduct] using h
    simpa only [mul_pow, ← Finset.sum_mul,e,one_mul] using hv.row_sq h (M.p s i)

theorem approx_pool_sq (ha : M.A.Nonempty) (hn : 0 < n)
    (h : q ⬝ᵥ q = 1) (hv : C.Valid δ) (s : S) :
    (𝔼 ω, ((𝔼 σ : SignedPerm n, M.approx C (σ.move ω) q s) - M.dot ω s / √n)^2)
      ≤ δ^2 / n := by
  let g (y : I × Fin n → Bool) (i : I) (σ : SignedPerm n) :=
    C.get (row (σ.columns y) (M.p s i) q) - row (σ.columns y) (M.p s i) q
  apply row_estimate ha (fun y i k => 𝔼 σ : SignedPerm n, σ.pull q k * g y i σ)
  · intro x y
    rw [← expect_charge_move h, ← Finset.expect_sub_distrib]
    have e (σ : SignedPerm n) :
        M.approx C (σ.move (x,y)) q s - M.charge (σ.move (x,y)) q s =
          (∑ i ∈ M.A, row x i (fun k => σ.pull q k * g y i σ)) / √M.r := by
      simp_rw [row_scale, ← SignedPerm.row_columns]
      rw [approx, charge, ← sub_div, ← Finset.sum_sub_distrib]
      simp only [g,mul_sub]
      rfl
    simp_rw [e, ← Finset.expect_div,row,Finset.expect_sum_comm, ← Finset.mul_expect]
  · intro i
    refine (Finset.expect_le_expect fun y _ =>
      SignedPerm.pull_bessel h (g y i) hn).trans ?_
    rw [← Finset.expect_div, Finset.expect_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    suffices e : ∀ σ : SignedPerm n, (𝔼 y, (g y i σ)^2) ≤ δ^2 from
      (Finset.expect_le_expect fun σ _ => e σ).trans (by simp)
    intro σ
    refine le_of_eq_of_le ?_ (hv.row_sq h (M.p s i))
    exact Fintype.expect_equiv σ.columns _ _ fun _ => rfl

end Match

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
