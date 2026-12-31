module

public import OAI.NumberTheory.Langlands.ArchGL.DiscreteDefs
import OAI.NumberTheory.Langlands.ArchGL.Discrete.Rep
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Coherent vectors in the real discrete series

The `discrete` representation (specified by its irreducibility and
standard coefficient) realizes the usual kernel model on the two
half-planes.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Coherent

abbrev P := {x : ℂ // x.im ≠ 0}

theorem p_im (g : G) :
    (I * z g).im = D g / normSq (den g) := by simp [z_re]

def p (g : G) : P :=
  ⟨I * z g, by rw [p_im]; exact div_ne_zero (D_ne _) (normSq_pos.mpr (den_ne g)).ne'⟩

lemma p_surj : Function.Surjective p := by
  rintro ⟨x, hx⟩
  let g := Two.upper x.re * Two.torus (Units.mk0 _ hx)
  refine ⟨g, Subtype.ext ?_⟩
  apply Complex.ext <;>
    simp [p, z, num, den, g, Matrix.mul_apply, Fin.sum_univ_two]

lemma mate (g h : G) :
    ((g 0 0 : ℂ) * (p h).val + g 0 1) * den h = I * num (g * h) ∧
    ((g 1 0 : ℂ) * (p h).val + g 1 1) * den h = den (g * h) := by
  constructor <;>
    simp only [p, z] <;>
    rw [add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ (den_ne h)] <;>
    apply Complex.ext <;>
    simp [num, den, Matrix.mul_apply, Fin.sum_univ_two]

lemma wedge (g h : G) :
    -I * ((p (g*h)).val - conj (p g).val) * (conj (den g) * den (g*h)) =
      (D g : ℂ) * (num h + den h) := by
  simp only [p, z, map_mul, map_div₀]
  have hc : conj (den g) ≠ 0 := by simp [den_ne]
  field_simp [den_ne]
  apply Complex.ext <;>
    simp [num, den, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def W (x y : ℂ) : ℂ := -I * (y - conj x) * (if 0 < x.im then 1 else -1)

lemma W_ne (x y : ℂ) (h : 0 < x.im * y.im) : W x y ≠ 0 := by
  have hn : y ≠ conj x := by
    rintro rfl
    simp only [conj_im] at h
    nlinarith [sq_nonneg x.im]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (sub_ne_zero.mpr hn))
    (by split <;> simp)

lemma W_mul (g h : G) :
    W (p g).val (p (g*h)).val * (conj (den g) * den (g*h)) =
      ((|D g| : ℝ) : ℂ) * (num h + den h) := by
  rw [W, mul_right_comm, wedge]
  have hp : 0 < (p g).val.im ↔ 0 < D g := by
    simp only [p, p_im, div_pos_iff_of_pos_right (normSq_pos.mpr (den_ne g))]
  split
  next hy => rw [abs_of_pos (hp.mp hy), mul_one]
  next hy => rw [abs_of_nonpos (not_lt.mp (hp.not.mp hy)), ofReal_neg]; ring

lemma same (g h : G) :
    0 < (p g).val.im * (p (g*h)).val.im ↔ 0 < D h := by
  simp only [p, p_im]
  rw [div_mul_div_comm, div_pos_iff_of_pos_right
      (mul_pos (normSq_pos.mpr (den_ne _)) (normSq_pos.mpr (den_ne _))),
    D_mul, ← mul_assoc, ← sq, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (D_ne g))]

def J (g : G) : ℂ := (Real.sqrt |D g| : ℂ) / den g

lemma J_ne (g : G) : J g ≠ 0 :=
  div_ne_zero (ofReal_ne_zero.mpr ((Real.sqrt_pos_of_pos (abs_pos.mpr (D_ne g))).ne'))
    (den_ne g)

def K (x y : ℂ) (m : ℕ) : ℂ :=
  if 0 < x.im * y.im then (2 / W x y) ^ m else 0

lemma coeff (g h : G) (m : ℕ) (hm : m ≠ 0) :
    discreteCoeff m h =
      K (p g).val (p (g*h)).val m * (conj ((J g)^m) * (J (g*h))^m) := by
  rw [discreteCoeff_eq, K]
  simp only [same]
  split
  next hh =>
    rw [map_pow, ← mul_pow, ← mul_pow, J, J, map_div₀, conj_ofReal,
      D_mul, abs_mul, abs_of_pos hh, Real.sqrt_mul (abs_nonneg _), div_mul_div_comm,
      div_mul_div_comm, W_mul, ofReal_mul, ← mul_assoc (Real.sqrt |D g| : ℂ),
      ← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), mul_left_comm 2 (↑|D g| : ℂ),
      mul_div_mul_left _ _ (ofReal_ne_zero.mpr (abs_ne_zero.mpr (D_ne g)))]
  next hh =>
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hh), ofReal_zero, mul_zero, zero_div,
      zero_pow hm, zero_mul]

lemma J_mul (g h : G) :
    J (g*h) = (Real.sqrt |D g| : ℂ) / ((g 1 0 : ℂ) * (p h).val + g 1 1) * J h := by
  rw [J, J, D_mul, abs_mul, Real.sqrt_mul (abs_nonneg _), ofReal_mul,
    div_mul_div_comm, (mate g h).2]

lemma lift {m : ℕ} (hm : m ≠ 0) (π : HilbRep G) (hu : π.Unitary)
    (v : π) (hv : ∀ g, ⟪v, π.ρ g v⟫_ℂ = discreteCoeff m g) :
    ∃ b : P → π,
      (∀ g, (J g ^ m) • b (p g) = π.ρ g v) ∧
      (∀ x y, ⟪b x, b y⟫_ℂ = K x.val y.val m) := by
  let e' (g : G) := (J g ^ m)⁻¹ • π.ρ g v
  have hgram (g g' : G) : ⟪e' g, e' g'⟫_ℂ = K (p g).val (p g').val m := by
    obtain ⟨h, rfl⟩ : ∃ h, g * h = g' := ⟨_, mul_inv_cancel_left _ _⟩
    dsimp only [e']
    rw [inner_smul_left, inner_smul_right, map_inv₀, ← mul_assoc, ← mul_inv,
      map_mul, mul_apply_eq_comp, hu.inner, hv, coeff g h m hm]
    rw [mul_comm (K _ _ _), inv_mul_cancel_left₀ (by simp [J_ne])]
  choose s hs using p_surj
  refine ⟨fun x => e' (s x), ?_, ?_⟩
  · intro g
    have he : e' (s (p g)) = e' g := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      simp only [inner_sub_left, inner_sub_right, hgram, hs, sub_self]
    dsimp only
    rw [he]
    exact smul_inv_smul₀ (pow_ne_zero _ (J_ne g)) _
  · intro x y
    rw [hgram, hs, hs]

end Coherent

open Coherent

/-- Kernel vectors on the two half-planes. For `m ≥ 2` this is discrete series.
Our vectors are normalized so the norm at `i` is one. -/
public theorem coherent (m : ℕ) (hm : 0 < m) :
    ∃ b : {x : ℂ // x.im ≠ 0} → discrete m,
      Dense (Submodule.span ℂ (Set.range b) : Set (discrete m)) ∧
      (∀ x y : {x : ℂ // x.im ≠ 0},
        let d := -I * (y.val - conj x.val) * (if 0 < x.val.im then 1 else -1)
        (0 < x.val.im * y.val.im → d ≠ 0) ∧
        ⟪b x, b y⟫_ℂ = if 0 < x.val.im * y.val.im then (2 / d) ^ m else 0) ∧
      (∀ (g : MGL 2 ℝ) (x : {x : ℂ // x.im ≠ 0}),
        let d := (g 1 0 : ℂ) * x.val + g 1 1
        d ≠ 0 ∧
        ∃ y : {x : ℂ // x.im ≠ 0},
          y.val = ((g 0 0 : ℂ) * x.val + g 0 1) / d ∧
          (discrete m).ρ g (b x) =
            ((Real.sqrt |(MGL.det g : ℝ)| : ℂ) / d)^m • b y) := by
  have hd : IsDiscrete m (discrete m) := by
    cases m with
    | zero => cases hm
    | succ k => exact isDiscrete k
  obtain ⟨hu, hi, v, hv⟩ := hd
  have hn : v ≠ 0 := by
    rintro rfl
    simpa [discreteCoeff_one] using congrFun hv 1
  obtain ⟨b, hb, he⟩ := lift hm.ne' _ hu v (congrFun hv)
  refine ⟨b, (hi.dense_cyclic hn).mono ?_, fun x y => ⟨W_ne _ _, he x y⟩, ?_⟩
  · apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [← hb]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro g x
    obtain ⟨h, rfl⟩ := p_surj x
    dsimp only
    refine ⟨left_ne_zero_of_mul ((mate g h).2 ▸ den_ne (g*h)), p (g*h), ?_, ?_⟩
    · rw [← mul_div_mul_right _ _ (den_ne h), (mate g h).1, (mate g h).2,
        mul_div_assoc]; rfl
    · apply smul_right_injective _ (pow_ne_zero m (J_ne h))
      dsimp only
      rw [← map_smul, hb, ← mul_apply_eq_comp, ← map_mul, ← hb, J_mul, mul_pow,
        smul_smul, mul_comm (J h ^ m)]

end OAI.NumberTheory.Langlands.ArchGL.Discrete
