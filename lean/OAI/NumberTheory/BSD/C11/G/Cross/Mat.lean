module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G.Cross
open Matrix Filter

abbrev Vec := Fin 2 → ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def ortho (p : Vec) : Vec := ![-p 1, p 0]
def area (p q : Vec) : ℤ := p 0 * q 1 - p 1 * q 0
def form (A : Mat) (p : Vec) : ℤ := p ⬝ᵥ A *ᵥ p
/-- Matrix given by square of area against p. -/
def transv (p : Vec) : Mat := vecMulVec (ortho p) (ortho p)

variable {A : Mat} {p q : Vec}

lemma ortho_dot (p q : Vec) : ortho p ⬝ᵥ q = area p q := by
  simp [ortho, area, dotProduct, Fin.sum_univ_two]; ring

lemma area_swap (p q : Vec) : area p q = -area q p := by
  unfold area; ring

@[simp] lemma area_self (p : Vec) : area p p = 0 := by
  unfold area; ring

lemma transv_sym (p : Vec) : (transv p).IsSymm :=
  .ext (fun _ _ => mul_comm ..)

lemma form_add (A B : Mat) (p : Vec) : form (A + B) p = form A p + form B p := by
  simp [form, add_mulVec]

lemma form_nsmul (n : ℕ) (A : Mat) (p : Vec) : form (n • A) p = n * form A p := by
  unfold form; rw [smul_mulVec, dotProduct_smul, nsmul_eq_mul]

lemma form_transv (p q : Vec) : form (transv p) q = area p q ^ 2 := by
  simp [form, transv, mulVec, dotProduct, Fin.sum_univ_two, ortho, area]; ring

lemma det_add_transv (A : Mat) (p : Vec) (n : ℕ) :
    (A + n • transv p).det = A.det + n * form A p := by
  simp [det_fin_two, form, transv, mulVec, dotProduct, Fin.sum_univ_two, ortho]; ring

lemma gram_det (h : A.IsSymm) (p q : Vec) :
    form A p * form A q = (q ⬝ᵥ A *ᵥ p)^2 + A.det * area p q ^ 2 := by
  simp only [det_fin_two, form, area, mulVec, dotProduct, Fin.sum_univ_two, h.apply 0 1]
  ring

lemma signs (h : A.IsSymm) (hp : 0 < form A p) (hq : form A q < 0) :
    A.det < 0 ∧ area p q ≠ 0 := by
  have hz := mul_neg_of_pos_of_neg hp hq
  rw [gram_det h] at hz
  have hD : A.det * area p q ^ 2 < 0 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hz
  constructor
  · exact neg_of_mul_neg_left hD (sq_nonneg _)
  · intro h0; simp [h0] at hD

/-- If q perpendicular to both u and ortho p with p·u ≠ 0 then q = 0. -/
private lemma orthog_zero (u : Vec) (hp : p ⬝ᵥ u ≠ 0) (hq : q ⬝ᵥ u = 0)
    (ha : area p q = 0) : q = 0 := by
  simp only [dotProduct, area, Fin.sum_univ_two] at hp hq ha
  funext i
  change q i = 0
  suffices (p 0 * u 0 + p 1 * u 1) * q i = 0 from (mul_eq_zero.mp this).resolve_left hp
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  · linear_combination p 0 * hq - u 1 * ha
  · linear_combination p 1 * hq + u 0 * ha

lemma pd_of_det (h : A.IsSymm) (hD : 0 < A.det) (hp : 0 < form A p) : A.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr h, ?_⟩
  intro q hq
  rw [star_trivial]
  change 0 < form A q
  refine pos_of_mul_pos_right ?_ hp.le
  rw [gram_det h]
  by_cases ha : area p q = 0
  · apply add_pos_of_pos_of_nonneg _ (mul_nonneg hD.le (sq_nonneg _))
    apply sq_pos_of_ne_zero
    exact fun hh => hq (orthog_zero _ hp.ne' hh ha)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (sq_pos_of_ne_zero ha))

lemma eventual_shear (x y c : ℤ) (hy : 0 < y) :
    ∀ᶠ (m : ℕ) in atTop, c < x + m*y := by
  filter_upwards [eventually_ge_atTop ((c-x).toNat+1)] with m hm
  have := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (Int.natCast_nonneg m)
  omega

lemma eventually_pd (h : A.IsSymm) (hp : 0 < form A p) :
    ∀ᶠ (m : ℕ) in atTop, (A + m • transv p).PosDef := by
  filter_upwards [eventual_shear A.det (form A p) 0 hp] with m hm
  apply pd_of_det (h.add ((transv_sym p).smul m)) ((det_add_transv A p m).symm ▸ hm) (p := p)
  rw [form_add, form_nsmul, form_transv]
  simpa

lemma pd_shear (h : A.PosDef) (p : Vec) (m : ℕ) : (A + m • transv p).PosDef := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm] at h ⊢
  refine ⟨h.1.add ((transv_sym p).smul _), fun q hq => ?_⟩
  have h' := h.2 hq
  rw [star_trivial] at h' ⊢
  change 0 < form (A + m • transv p) q
  rw [form_add, form_nsmul, form_transv]
  exact add_pos_of_pos_of_nonneg h' (mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _))

end OAI.NumberTheory.BSD.C11.G.Cross
